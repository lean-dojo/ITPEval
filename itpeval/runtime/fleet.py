"""Run a dependency graph inside one existing Slurm allocation."""
from __future__ import annotations

import json
import os
import re
import shutil
import socket
import subprocess
import sys
import time
import tempfile
from contextlib import contextmanager
from collections import deque
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from pathlib import Path

from itpeval.environments.cache import sha256, write_json
from itpeval.runtime.fleet_metamath import check_shard, proof_labels
from itpeval.runtime.process import run_process, task_environment


_FIELDS = {
    "extract": {"lock", "entrypoint", "timeout", "infoview"},
    "rollout": {"lock", "manifest", "candidates", "model"},
    "verify": {"lock", "candidate", "candidate_file", "manifest"},
    "build": {"cwd", "argv", "timeout"},
    "port-proof": {"ledger", "context", "argv", "source_hash", "start", "size", "timeout"},
    "metamath": {"database", "shards", "timeout"},
    "mizar": {"project", "entrypoint", "timeout"},
    "pvs": {"project", "entrypoint", "timeout", "obligations"},
}


def _positive(value, name):
    if type(value) is not int or value < 1:
        raise ValueError(f"{name} must be a positive integer")
    return value


def _strings(value, name):
    if not isinstance(value, list) or not all(isinstance(x, str) and x for x in value):
        raise ValueError(f"{name} must be a list of nonempty strings")
    return value


def plan(path: Path, run: Path, *, data=None, default_timeout=600):
    if data is None:
        data = json.loads(path.read_bytes())
    if not isinstance(data, dict) or set(data) != {"units"} or not isinstance(data["units"], list) or not data["units"]:
        raise ValueError("expected a manifest with a nonempty units list")
    graph, expanded, units = {}, {}, {}
    for entry in data["units"]:
        if not isinstance(entry, dict):
            raise ValueError("expected a unit object")
        item = dict(entry)
        key, kind = item.get("id"), item.get("kind")
        if not isinstance(key, str) or not re.fullmatch(r"[A-Za-z0-9_-][A-Za-z0-9_.-]*", key) or key in graph:
            raise ValueError(f"invalid or duplicate unit id {key!r}")
        if not isinstance(kind, str) or kind not in _FIELDS or item.keys() - (_FIELDS[kind] | {"id", "kind", "needs"}):
            raise ValueError(f"{key}: unknown kind or fields")
        graph[key] = _strings(item.pop("needs", []), "needs")
        for name in {"lock", "cwd", "database", "project", "candidate_file"} & _FIELDS[kind]:
            if name == "candidate_file" and name not in item:
                continue
            if not isinstance(item.get(name), str) or not item[name]:
                raise ValueError(f"{key}: missing {name}")
            item[name] = str((path.parent / item[name]).resolve(strict=True))
        if kind == "verify":
            if "candidate_file" in item and "candidate" in item:
                raise ValueError(f"{key}: choose candidate or candidate_file")
            if not isinstance(item.get("manifest", "completion.json"), str) or not isinstance(item.get("candidate", ""), str):
                raise ValueError(f"{key}: expected a manifest path and a text candidate")
        elif kind != "rollout":
            item["timeout"] = _positive(item["timeout"], "timeout") if "timeout" in item else default_timeout
        if kind in {"extract", "rollout"}:
            from itpeval.runtime.fleet_collect import validate_unit
            validate_unit(item)
        if kind == "build" and not _strings(item.get("argv"), "argv"):
            raise ValueError(f"{key}: empty argv")
        if kind in {"mizar", "pvs"}:
            root = Path(item["project"])
            file = item.get("entrypoint")
            if not isinstance(file, str) or Path(file).is_absolute():
                raise ValueError(f"{key}: expected a relative entrypoint")
            source = (root / file).resolve(strict=True)
            if not source.is_relative_to(root) or not source.is_file() or source.suffix != {"mizar": ".miz", "pvs": ".pvs"}[kind]:
                raise ValueError(f"{key}: invalid {kind} entrypoint")
            if kind == "mizar":
                _check_mizar_source(source)
            if kind == "pvs" and item.get("obligations") != "all" and not _strings(item.get("obligations"), "obligations"):
                raise ValueError(f"{key}: name the expected PVS obligations")
        if kind == "metamath":
            count = _positive(item.get("shards", 1), "shards")
            snapshot = run / "databases" / key / "database.mm"
            snapshot.parent.mkdir(parents=True)
            shutil.copyfile(item["database"], snapshot)
            snapshot.chmod(0o400)
            labels = proof_labels(snapshot)
            checksum = sha256(snapshot)
            count = min(count, len(labels))
            expanded[key] = [f"{key}@{i + 1}" for i in range(count)]
            size, extra = divmod(len(labels), count)
            start = 0
            for i, name in enumerate(expanded[key]):
                end = start + size + (i < extra)
                units[name] = dict(item, id=name, database=str(snapshot), sha256=checksum,
                                   labels=labels[start:end], total=len(labels))
                start = end
        else:
            expanded[key] = [key]
            units[key] = item
    unknown = {dep for deps in graph.values() for dep in deps} - graph.keys()
    if unknown:
        raise ValueError(f"unknown prerequisites {sorted(unknown)}")
    deps = {name: [n for dep in graph[key] for n in expanded[dep]]
            for key, names in expanded.items() for name in names}
    sorter = TopologicalSorter(deps)
    sorter.prepare()
    return units, deps, sorter


def _check_mizar_source(source):
    raw = source.read_bytes()
    code = re.sub(rb"::[^\n]*", b"", raw)
    if re.search(rb"::\s*\$[A-Za-z]-", raw) or re.search(rb"@\s*(?:proof|now|by)\b", code, re.I):
        raise ValueError("article contains a Mizar verification-suppression directive")


@contextmanager
def _worker_cache():
    # SQLite WAL indexes can be shared by processes on one host only. Use the
    # site's job scratch when provided, otherwise dispose of a local cache per task.
    scratch = os.environ.get("SLURM_TMPDIR")
    if scratch and Path(scratch).is_dir() and Path(scratch).stat().st_uid == os.getuid():
        cache = Path(scratch) / f"itpeval-{os.environ['SLURM_JOB_ID']}-{socket.gethostname()}"
        cache.mkdir(mode=0o700, exist_ok=True)
        yield cache
    else:
        with tempfile.TemporaryDirectory(prefix="itpeval-fleet-", dir="/tmp") as name:
            yield Path(name)


def execute(unit, directory, prefix):
    kind = unit["kind"]
    if kind in {"extract", "rollout"}:
        from itpeval.runtime.fleet_collect import collect_unit
        with _worker_cache() as cache:
            return collect_unit(unit, directory, cache)
    if kind == "port-proof":
        from itpeval.port.workers import prove
        return prove(unit, directory, prefix)
    if kind == "verify":
        from itpeval.backends.projects import build_task
        from itpeval.environments import load_project
        from itpeval.verification import candidate_from_bytes, verify
        with _worker_cache() as cache:
            prepared = load_project(Path(unit["lock"]), cache=cache)
            task = build_task(prepared, unit.get("manifest", "completion.json"))
            candidate = unit.get("candidate")
            if "candidate_file" in unit:
                raw = Path(unit["candidate_file"]).read_bytes()
                candidate = candidate_from_bytes(task, raw) if task.is_detached_certificate else raw.decode("utf-8")
            evidence = verify(task, candidate, prepared=prepared)
            return {"status": {True: "passed", False: "failed", None: "error"}[evidence.task_success],
                    "prover": task.prover, "evidence": evidence.to_dict()}
    if kind == "metamath":
        return check_shard(unit, directory, prefix)
    if kind == "build":
        proc = run_process(unit["argv"], cwd=Path(unit["cwd"]), timeout_s=unit["timeout"])
    else:
        from itpeval.adapter_paths import adapter_root
        if kind == "mizar":
            _check_mizar_source(Path(unit["project"]) / unit["entrypoint"])
        env = task_environment()
        env.update(ITPEVAL_PREFIX=str(prefix), ITPEVAL_TASK_DIR=unit["project"],
                   ITPEVAL_TASK_FILE=unit["entrypoint"], ITPEVAL_OPERATION="proof_completion")
        proc = run_process(["bash", str(adapter_root(kind) / "check.sh")], env=env, timeout_s=unit["timeout"])
    info = {"returncode": proc.returncode, "duration_ms": proc.duration_ms}
    diagnostic = (proc.outcome + "\n" + proc.stdout + "\n" + proc.stderr)[-3500:]
    if proc.outcome != "exited" or proc.returncode in (126, 127) or proc.returncode < 0:
        return dict(info, status="error", diagnostic=diagnostic)
    if kind == "pvs":
        from itpeval.backends.pvs.summary import proof_summary
        summary = proof_summary(proc.stdout, () if unit["obligations"] == "all" else unit["obligations"])
        if proc.truncated or summary is None:
            return dict(info, status="error", diagnostic="missing complete PVS summary\n" + diagnostic)
        if not summary:
            return dict(info, status="failed", diagnostic="incomplete PVS summary or missing named obligations\n" + diagnostic)
    if proc.returncode:
        is_rejection = kind == "build" or (kind == "mizar" and "Mizar reported verification errors" in proc.stderr)
        return dict(info, status="failed" if is_rejection else "error", diagnostic=diagnostic)
    return dict(info, status="passed")


def worker(spec, output):
    unit = json.loads(spec.read_bytes())
    start = time.monotonic()
    try:
        result = execute(unit, output.parent, Path(unit["prefix"]))
    except Exception as exc:
        result = {"status": "error", "diagnostic": f"{type(exc).__name__}: {exc}"}
    write_json(output, dict(result, id=unit["id"], kind=unit["kind"], host=socket.gethostname(),
                            elapsed_s=round(time.monotonic() - start, 3)))


def dispatch(unit, host, run, cpus):
    directory = run / ("worker-" + unit["id"])
    directory.mkdir()
    spec, receipt = directory / "unit.json", directory / "result.json"
    write_json(spec, unit)
    command = ["srun", "--exact", "--exclusive", "--mem=0", "--nodes=1", "--ntasks=1", "--ntasks-per-node=1", f"--cpus-per-task={cpus}",
               "--nodelist", host, sys.executable, "-m", "itpeval.runtime.fleet", str(spec), str(receipt)]
    # A mask inherited from the coordinator's step contains CPU ids for that host.
    # Let Slurm bind each new step within the CPUs it actually received.
    env = os.environ.copy()
    if any(token in env.get("SLURM_CPU_BIND", "") + env.get("SLURM_CPU_BIND_TYPE", "")
           for token in ("mask_cpu", "map_cpu", "mask_ldom", "map_ldom")):
        for key in ("SLURM_CPU_BIND", "SLURM_CPU_BIND_TYPE", "SLURM_CPU_BIND_LIST", "SLURM_CPU_BIND_VERBOSE"):
            env.pop(key, None)
    with (directory / "slurm.log").open("w") as log:
        result = subprocess.run(command, stdout=log, stderr=subprocess.STDOUT, env=env)
    if result.returncode or not receipt.is_file():
        return {"status": "error", "id": unit["id"], "kind": unit["kind"], "host": host,
                "diagnostic": f"srun exited {result.returncode}; see {directory / 'slurm.log'}"}
    return json.loads(receipt.read_bytes())


def schedule(units, deps, sorter, slots, launch):
    ready, busy, results = deque(), {}, {}
    with ThreadPoolExecutor(max_workers=len(slots)) as pool:
        while sorter.is_active():
            ready.extend(sorter.get_ready())
            while ready and slots:
                key = ready.popleft()
                bad = [d for d in deps[key] if results[d]["status"] != "passed"]
                if bad:
                    results[key] = {"id": key, "kind": units[key]["kind"], "status": "blocked", "prerequisites": bad}
                    sorter.done(key)
                    ready.extend(sorter.get_ready())
                    continue
                host = slots.popleft()
                busy[pool.submit(launch, units[key], host)] = key, host
            if busy:
                completed, _ = wait(busy, return_when=FIRST_COMPLETED)
                for future in completed:
                    key, host = busy.pop(future)
                    try:
                        results[key] = future.result()
                    except Exception as exc:
                        results[key] = {"id": key, "kind": units[key]["kind"], "status": "error", "host": host,
                                        "diagnostic": str(exc)}
                    slots.append(host)
                    sorter.done(key)
    return [results[key] for key in units]


def allocation(args):
    job = os.environ.get("SLURM_JOB_ID")
    nodelist = os.environ.get("SLURM_JOB_NODELIST")
    if not job or not nodelist:
        raise ValueError("run fleet inside a Slurm batch allocation on a compute node")
    try:
        hosts = subprocess.check_output(["scontrol", "show", "hostnames", nodelist], text=True).splitlines()
    except subprocess.CalledProcessError as exc:
        raise ValueError(f"Slurm could not expand allocation node list {nodelist!r}") from exc
    nodes = _positive(args.nodes if args.nodes is not None else len(hosts), "nodes")
    cpus = _positive(args.cpus_per_job, "cpus-per-task")
    if nodes > len(hosts):
        raise ValueError(f"requested {nodes} nodes from an allocation with {len(hosts)}")
    layout = os.environ.get("SLURM_JOB_CPUS_PER_NODE", "")
    capacity = []
    for segment in layout.split(","):
        match = re.fullmatch(r"(\d+)(?:\(x(\d+)\))?", segment)
        if not match:
            raise ValueError(f"cannot resolve allocated CPUs per node ({layout!r})")
        capacity.extend([int(match[1])] * int(match[2] or 1))
    if len(capacity) != len(hosts):
        raise ValueError(f"cannot resolve allocated CPUs per node ({layout!r})")
    available = min(capacity[:nodes])
    slots = available // cpus if args.jobs_per_node is None else _positive(args.jobs_per_node, "ntasks-per-node")
    if slots < 1 or slots * cpus > available:
        raise ValueError(f"worker shape exceeds allocated CPUs per node ({layout!r})")
    return job, hosts[:nodes], slots, cpus


def run_fleet(args):
    return run_plan(args.plan.resolve(), args.output.resolve(), args.prefix, allocation(args))


def run_plan(path, run, prefix, shape, *, data=None, trace=False, default_timeout=600, report_stream=None):
    job, hosts, slots, cpus = shape
    run.mkdir(mode=0o700, parents=True, exist_ok=False)
    units, deps, sorter = plan(path, run, data=data, default_timeout=default_timeout)
    for unit in units.values():
        unit["prefix"] = str(Path(prefix).resolve())
    def launch(unit, host):
        if trace:
            print(f"{unit['id']} [{host}]", file=sys.stderr, flush=True)
        return dispatch(unit, host, run, cpus)
    rows = schedule(units, deps, sorter, deque(hosts * slots), launch)
    for row in rows:
        unit = units[row["id"]]
        if unit["kind"] == "port-proof":
            row["declaration"] = unit["context"]["declaration"]["id"]
    write_json(run / "report.json", {"job_id": job, "nodes": hosts, "jobs_per_node": slots,
                                     "cpus_per_job": cpus, "units": rows})
    print(run / "report.json", file=report_stream)
    if any(row["status"] == "error" for row in rows):
        return 2
    return int(any(row["status"] != "passed" for row in rows))


if __name__ == "__main__":
    worker(Path(sys.argv[1]), Path(sys.argv[2]))
