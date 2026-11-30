"""Let coding agents fill disjoint target proof slots and check each file in its real project."""
from __future__ import annotations

import json
import os
import shutil
import tempfile
from pathlib import Path

from itpeval.corpus.storage import digest, project_file
from itpeval.runtime import fleet
from itpeval.runtime.process import run_process

from . import checks, ledger, planning
from .audit import _allowed


def _replace(path, data):
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as tmp:
        temp = Path(tmp.name)
        try:
            tmp.write(data)
            tmp.flush()
            shutil.copymode(path, temp)
            os.replace(temp, path)
        finally:
            temp.unlink(missing_ok=True)


def _interval(data, spec):
    slot = spec.get("slot")
    anchor = spec.get("anchor", slot)
    if not isinstance(slot, str) or not slot or not isinstance(anchor, str) or set(spec) - {"slot", "anchor"}:
        raise ValueError("a proof task needs a nonempty slot and optionally its unique enclosing anchor")
    needle, enclosing = slot.encode(), anchor.encode()
    if data.count(enclosing) != 1 or enclosing.count(needle) != 1:
        raise ValueError("target proof slot is missing or ambiguous")
    return data.index(enclosing) + enclosing.index(needle), len(needle)


def _destination(root, item):
    if not item["target_name"] or not item["target_file"]:
        raise ValueError(f"{item['id']}: record target_name and target_file in the ledger first")
    return project_file(root, item["target_file"])


def _check_committed(root, item):
    proof = item.get("worker_proof")
    if proof and item["status"] == "done" and digest(_destination(root, item).read_bytes()) != proof["sha256"]:
        raise ValueError(f"{item['id']}: checked source changed; review and reopen it before resuming")


def _state(root, path):
    return root / ".itpeval-port" / "workers" / digest(str(path).encode())


def _recover(state, path):
    """After a killed worker, restore only bytes the recorded transaction actually installed."""
    journal = state / "pending.json"
    if not journal.exists():
        return
    txn = json.loads(journal.read_bytes())
    current = digest(path.read_bytes())
    original = (state / "original").read_bytes()
    if digest(original) != txn["original"] or current not in {txn["candidate"], txn["original"]}:
        raise ValueError(f"{path} changed during an interrupted check; reconcile it before retrying")
    record = ledger.load(Path(txn["ledger"]))
    item = next(row for row in record["items"] if row["id"] == txn["id"])
    committed = item.get("worker_proof", {}).get("run") == txn["run"]
    if current == txn["candidate"] and not committed:
        _replace(path, original)
    journal.unlink()


def units(record, ledger_path, tasks, agent, timeout):
    if not isinstance(tasks, dict) or not tasks or not agent or timeout < 1:
        raise ValueError("supply a nonempty task map, agent command and positive timeout")
    root = Path(record["target"]["root"])
    plan = planning.explain(record)
    by_id = {row["id"]: row for row in plan["items"]}
    unknown = tasks.keys() - by_id.keys()
    if unknown:
        raise ValueError(f"tasks outside the main theorems' target plan: {sorted(unknown)}")
    for row in record["items"]:
        if row["id"] in by_id:
            _check_committed(root, row)
    names = {key: digest(key.encode())[:24] for key in tasks if by_id[key]["status"] != "done"}
    if len(set(names.values())) != len(names):
        raise ValueError("colliding task identifiers")
    files = {_destination(root, row) for row in record["items"] if row.get("worker_proof") and row["status"] == "done"}
    result = []
    for key, unit_id in names.items():
        row = by_id[key]
        if row["status"] not in {"todo", "stated", "blocked"} or not isinstance(tasks[key], dict):
            raise ValueError(f"{key}: expected an open declaration and a proof-slot specification")
        if any(by_id[dep]["status"] != "done" and dep not in names for dep in row["depends_on"]):
            raise ValueError(f"{key}: include its unfinished prerequisites or revise depends_on")
        target = _destination(root, row)
        if target in files:
            raise ValueError(f"parallel proof slots must own separate target files: {target}")
        files.add(target)
        state = _state(root, target)
        with ledger.locked(state / "transaction"):
            _recover(state, target)
            source = target.read_bytes()
            start, size = _interval(source, tasks[key])
        needs = [names[dep] for dep in row["depends_on"] if dep in names]
        context = {"source": plan["source"], "declaration": row, "target": plan["target"],
                   "prerequisites": [by_id[dep] for dep in row["depends_on"]]}
        result.append({"id": unit_id, "kind": "port-proof", "needs": needs, "argv": agent,
                       "timeout": timeout, "ledger": str(ledger_path), "context": context,
                       "source_hash": digest(source), "start": start, "size": size})
    return result


def run(args):
    path = Path(args.ledger).resolve()
    shape = fleet.allocation(args)
    jobs = units(ledger.load(path), path, json.loads(args.tasks.read_bytes()), args.agent, args.timeout_s)
    if not jobs:
        print("All selected declarations are already done.")
        return 0
    return fleet.run_plan(args.tasks.resolve(), args.output.resolve(), args.prefix, shape, data={"units": jobs})


def _current(path, request):
    record = ledger.load(path)
    by_id = {item["id"]: item for item in record["items"]}
    row = request["declaration"]
    item = by_id[row["id"]]
    if (record["source"] != request["source"] or record["target"] != request["target"] or
            any(item.get(k) != row.get(k) for k in ("target_name", "target_file", "depends_on", "statement", "status"))
            or any(by_id[d["id"]]["status"] != "done"
                   or any(by_id[d["id"]].get(k) != d.get(k) for k in ("target_file", "target_name", "statement"))
                   for d in request["prerequisites"])):
        raise ValueError(f"{item['id']}: the port plan changed, regenerate the run")
    for dep in item["depends_on"]:
        _check_committed(Path(record["target"]["root"]), by_id[dep])
    return record


def prove(unit, directory, prefix):
    path = Path(unit["ledger"])
    request = unit["context"]
    record = _current(path, request)
    row = request["declaration"]
    key = row["id"]
    target = record["target"]
    root = Path(target["root"])
    dest = _destination(root, row)
    original = dest.read_bytes()
    if digest(original) != unit["source_hash"]:
        raise ValueError(f"{dest} changed after planning")
    start, size = unit["start"], unit["size"]
    request_path, candidate_path = directory / "request.json", directory / "candidate"
    source_text = None
    location = row.get("source_location")
    if location:
        try:
            source = project_file(Path(record["source"]["root"]), row["source_path"]).read_bytes()
        except (FileNotFoundError, ValueError):
            source = None
        if source is not None and digest(source) == location["sha256"]:
            source_text = source[location["start_byte"]:location["end_byte"]].decode("utf-8")
    (directory / "template").write_bytes(original)
    ledger.save({**request, "source_excerpt": source_text, "template": str(directory / "template"), "start_byte": start, "end_byte": start + size,
                 "prerequisites": [next(i for i in record["items"] if i["id"] == d) for d in row["depends_on"]]},
                request_path)
    proc = run_process([*unit["argv"], str(request_path), str(candidate_path)], cwd=directory,
                       timeout_s=unit["timeout"])
    if proc.outcome != "exited" or proc.returncode:
        return {"declaration": key, "status": "error", "returncode": proc.returncode,
                "diagnostic": (proc.outcome + "\n" + proc.stdout + "\n" + proc.stderr)[-3500:]}
    if not candidate_path.is_file():
        raise ValueError(f"{key}: the agent exited without writing {candidate_path}")
    proof = candidate_path.read_bytes()
    if not proof.strip():
        raise ValueError(f"{key}: the agent returned an empty proof")
    revised = original[:start] + proof + original[start + size:]
    forbidden, review = checks.scan_text(target["prover"], revised.decode("utf-8"))
    issues = forbidden + [f for f in review if not _allowed(target.get("allowances", []), row["target_file"], f["token"])]
    if issues:
        return {"declaration": key, "status": "failed", "findings": issues}
    state = _state(root, dest)
    with ledger.locked(state / "transaction"):
        _current(path, request)
        if dest.read_bytes() != original:
            raise ValueError(f"{dest} changed while the agent was writing")
        (state / "original").write_bytes(original)
        receipt = {"run": str(directory), "sha256": digest(revised)}
        ledger.save({"id": key, "ledger": str(path), "run": str(directory), "original": digest(original),
                     "candidate": receipt["sha256"]}, state / "pending.json")
        try:
            _replace(dest, revised)
            check = checks.check_file(target["prover"], dest, project_dir=root, prefix=prefix,
                                      timeout_s=unit["timeout"], template=target.get("check"),
                                      success=target.get("check_success"))
            if not check["complete"]:
                return {"declaration": key, "status": "failed", "check": check}
            with ledger.locked(path):
                fresh = _current(path, request)
                if dest.read_bytes() != revised:
                    raise ValueError(f"{dest} changed during native checking")
                updated, = ledger.update(fresh, [{"id": key, "status": "done"}])
                updated["worker_proof"] = receipt
                ledger.save(fresh, path)
            return {"declaration": key, "status": "passed", "check": check}
        finally:
            _recover(state, dest)
