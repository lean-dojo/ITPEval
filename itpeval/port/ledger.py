"""A resumable record of one library port from a source prover to a target prover.

The ledger lists every source declaration that has to exist in the target, in
dependency order, with its status and the evidence an agent recorded for it.
Agents read it to choose the next declaration and update it after each step,
so a port can stop and resume across sessions.
"""
from __future__ import annotations

import copy
import fcntl
import json
import os
import tempfile
from collections import defaultdict
from contextlib import contextmanager
from datetime import datetime, timezone
from heapq import heapify, heappop, heappush
from pathlib import Path, PurePosixPath

from itpeval.corpus.storage import read_jsonl
from itpeval.languages import PROVERS

SCHEMA_VERSION = 1
STATUSES = ("todo", "stated", "done", "blocked", "skipped")
# A dependency counts as available once its target statement or definition exists.
AVAILABLE = frozenset({"stated", "done", "skipped"})
REVIEWS = (None, "approved", "rejected")
TEXT_FIELDS = ("name", "kind", "source_path", "statement", "target_name", "target_file", "note", "review_note")
REVIEW_EVIDENCE = ("reviewed_text", "reviewed_definitions")
EDITABLE = frozenset({"status", "review", "depends_on", *REVIEW_EVIDENCE, *TEXT_FIELDS})
ITEM_KEYS = EDITABLE | {"id", "external", "updated", "source_uses", "source_location", "worker_proof"}
# Changing any of these changes what was reviewed.
REVIEWED_FIELDS = ("source_path", "target_name", "target_file", "statement", *REVIEW_EVIDENCE)
_STATEMENT_CHARS = 4000
_EXTERNAL_NAMES = 200
_LOCAL_HYPOTHESES = frozenset({"hypothesis", "$e", "$f"})


def _now() -> str:
    return datetime.now(timezone.utc).replace(microsecond=0).isoformat()


def _prover(name: str) -> str:
    if name not in PROVERS:
        raise ValueError(f"unknown prover {name!r}; expected one of {', '.join(PROVERS)}")
    return name


def _item(item_id: str, name: str, **fields) -> dict:
    item = {"id": item_id, "name": name, "kind": None, "source_path": None, "statement": None,
            "depends_on": [], "external": [], "status": "todo", "target_name": None, "target_file": None,
            "note": None, "review": None, "review_note": None, "reviewed_text": [], "updated": None}
    item.update(fields)
    return item


def new_ledger(*, source_prover: str, source_root: Path, target_prover: str, target_root: Path,
               main: list[str], build: list[str] | None = None, bundles: tuple[Path, ...] = ()) -> dict:
    """Create a ledger, seeded from extraction bundles of the source project when given."""
    if not main or not all(isinstance(m, str) and m for m in main):
        raise ValueError("name at least one main theorem to port")
    if source_prover == target_prover:
        raise ValueError("source and target provers must differ")
    if build is not None and (not build or not all(isinstance(arg, str) and arg for arg in build)):
        raise ValueError("build must be a non-empty argument list")
    ledger = {
        "schema_version": SCHEMA_VERSION,
        "created": _now(),
        "source": {"prover": _prover(source_prover), "root": str(Path(source_root).resolve()), "bundles": []},
        "target": {"prover": _prover(target_prover), "root": str(Path(target_root).resolve()),
                   "build": build, "allowances": [], "allowed_axioms": []},
        "main": list(dict.fromkeys(main)),
        "items": [],
    }
    if bundles:
        _seed(ledger, [Path(b) for b in bundles])
    names = defaultdict(int)
    for item in ledger["items"]:
        names[item["name"]] += 1
    for name in ledger["main"]:
        if not any(item["id"] == name for item in ledger["items"]) and names[name] == 0:
            ledger["items"].append(_item(name, name, kind="theorem"))
    main_ids(ledger)  # every main theorem must name exactly one item
    ledger["items"] = _ordered(ledger["items"])
    return ledger


def _seed(ledger: dict, bundles: list[Path]) -> None:
    """Add all bundles' declarations with in-project dependencies and outside references.

    Identity comes from the declaration occurrence across every bundle, so two
    entrypoints that extract the same file agree and two different declarations
    with one name stay apart.
    """
    declarations, edges = {}, []
    for bundle in bundles:
        rows = list(read_jsonl(bundle / "declarations.jsonl"))
        bundle_edges = list(read_jsonl(bundle / "dependencies.jsonl")) if (bundle / "dependencies.jsonl").exists() else []
        uses = sum(1 for e in bundle_edges if e["relation"] not in {"import", "imports"})
        ledger["source"]["bundles"].append({"path": str(bundle.resolve()), "declarations": len(rows),
                                            "dependency_edges": uses})
        report = bundle / "report.json"
        if report.is_file():
            fields = json.loads(report.read_bytes()).get("fields", {})
            ledger["source"]["bundles"][-1]["coverage"] = {
                key: value for key, value in fields.items()
                if key.endswith(("references", "premises", "rules", "obligations"))
            }
        for d in rows:
            declarations.setdefault(d["declaration_id"], d)
        edges.extend(bundle_edges)
    counts = defaultdict(int)
    for d in declarations.values():
        counts[d["name"]] += 1

    def item_id(d):
        return d["name"] if counts[d["name"]] == 1 else f"{d['name']}@{d['source_path']}:{d['start_byte']}"

    owners = {}
    for d in declarations.values():
        other = owners.setdefault(item_id(d), d["declaration_id"])
        if other != d["declaration_id"]:
            raise ValueError(f"the bundles hold two versions of {item_id(d)}; extract one version of the source")

    depends, external, uses = defaultdict(set), defaultdict(set), defaultdict(set)
    for edge in edges:
        if edge["relation"] in {"import", "imports"}:
            continue
        origin_id = edge["origin"]
        origin = declarations.get(origin_id)
        if origin is None or origin["kind"] in _LOCAL_HYPOTHESES:
            continue
        target = declarations.get(edge["target_id"]) if edge["target_id"] else None
        if target is not None and target["kind"] not in _LOCAL_HYPOTHESES and target["declaration_id"] != origin_id:
            depends[origin_id].add(item_id(target))
            uses[origin_id].add((edge["relation"], item_id(target), True))
        elif target is None and "._" not in edge["target_name"]:
            # Compiler-generated helpers such as foo._proof_1 are not part of the vocabulary to map.
            external[origin_id].add(edge["target_name"])
            uses[origin_id].add((edge["relation"], edge["target_name"], False))
    for d in sorted(declarations.values(), key=lambda d: (d["source_path"], d["start_byte"])):
        if d["kind"] in _LOCAL_HYPOTHESES:
            continue
        ledger["items"].append(_item(
            item_id(d), d["name"], kind=d["kind"], source_path=d["source_path"],
            statement=(d.get("statement") or "")[:_STATEMENT_CHARS],
            source_location=({"sha256": d["source_hash"], "start_byte": d["start_byte"], "end_byte": d["end_byte"]}
                             if "source_hash" in d and "end_byte" in d else None),
            source_uses=[{"relation": relation, "target": name, "in_project": local}
                         for relation, name, local in sorted(uses[d["declaration_id"]])],
            depends_on=sorted(depends[d["declaration_id"]]),
            external=sorted(external[d["declaration_id"]])[:_EXTERNAL_NAMES]))


def bundle_warnings(ledger: dict) -> list[str]:
    return [f"{b['path']} records no declaration-level uses; dependency order and the set of declarations the "
            "main theorems need are incomplete, so record depends_on yourself"
            for b in ledger["source"].get("bundles", []) if b["declarations"] and not b["dependency_edges"]]


def _ordered(items: list[dict]) -> list[dict]:
    """Order items so dependencies come first; keep source order otherwise and for cycles."""
    position = {item["id"]: index for index, item in enumerate(items)}
    pending = {item["id"]: {d for d in item["depends_on"] if d in position and d != item["id"]} for item in items}
    users = defaultdict(list)
    for item_id, deps in pending.items():
        for dep in deps:
            users[dep].append(item_id)
    ready = [(position[i], i) for i, deps in pending.items() if not deps]
    heapify(ready)
    order, seen = [], set()
    while ready:
        _, current = heappop(ready)
        order.append(current)
        seen.add(current)
        for user in users[current]:
            pending[user].discard(current)
            if not pending[user]:
                heappush(ready, (position[user], user))
    # Mutually recursive declarations stay together in source order.
    order.extend(sorted((i for i in pending if i not in seen), key=position.get))
    by_id = {item["id"]: item for item in items}
    return [by_id[i] for i in order]


@contextmanager
def locked(path: Path):
    """Serialize read-modify-write cycles on one ledger across processes."""
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    with open(path.with_name(path.name + ".lock"), "a") as handle:
        fcntl.flock(handle, fcntl.LOCK_EX)
        try:
            yield
        finally:
            fcntl.flock(handle, fcntl.LOCK_UN)


def load(path: Path) -> dict:
    ledger = json.loads(Path(path).read_text(encoding="utf-8"))
    if ledger.get("schema_version") != SCHEMA_VERSION:
        raise ValueError(f"{path}: unsupported ledger schema {ledger.get('schema_version')!r}")
    for item in ledger["items"]:
        if set(item) - ITEM_KEYS or item["status"] not in STATUSES:
            raise ValueError(f"{path}: malformed item {item.get('id')!r}")
        item.setdefault("reviewed_text", [])
        if "reviewed_definitions" in item:
            _validate_reviewed_definitions(item)
    ledger["target"].setdefault("allowed_axioms", [])
    ledger["source"]["bundles"] = [b if isinstance(b, dict) else {"path": b, "declarations": None,
                                                                   "dependency_edges": None}
                                   for b in ledger["source"].get("bundles", [])]
    return ledger


def save(ledger: dict, path: Path) -> None:
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile("w", encoding="utf-8", dir=path.parent, delete=False,
                                     prefix=f".{path.name}.") as tmp:
        json.dump(ledger, tmp, indent=1, ensure_ascii=False)
        tmp.write("\n")
    os.replace(tmp.name, path)


def _validate_reviewed_definitions(item: dict) -> None:
    entries = item["reviewed_definitions"]
    if not isinstance(entries, list):
        raise ValueError(f"{item['id']}: reviewed_definitions must be a list")
    for entry in entries:
        if (not isinstance(entry, dict) or set(entry) != {"file", "text"}
                or not all(isinstance(value, str) and value.strip() for value in entry.values())):
            raise ValueError(f"{item['id']}: each reviewed definition needs a file and non-empty text")
        path = PurePosixPath(entry["file"])
        if path.is_absolute() or ".." in path.parts or path.as_posix() != entry["file"] or not path.parts:
            raise ValueError(f"{item['id']}: a reviewed definition file must be a relative path inside the target root")


def _validate(item: dict) -> None:
    for field in TEXT_FIELDS:
        if item[field] is not None and not isinstance(item[field], str):
            raise ValueError(f"{item['id']}: {field} must be a string")
    if item["status"] not in STATUSES:
        raise ValueError(f"{item['id']}: status must be one of {', '.join(STATUSES)}")
    if item["status"] in {"blocked", "skipped"} and not item["note"]:
        raise ValueError(f"{item['id']}: a {item['status']} item needs a note saying why")
    if item["review"] not in REVIEWS:
        raise ValueError(f"{item['id']}: review must be approved, rejected or null")
    if not isinstance(item["depends_on"], list) or not all(isinstance(d, str) for d in item["depends_on"]):
        raise ValueError(f"{item['id']}: depends_on must be a list of ids")
    if not isinstance(item["reviewed_text"], list) or not all(isinstance(t, str) and t.strip()
                                                              for t in item["reviewed_text"]):
        raise ValueError(f"{item['id']}: reviewed_text must be a list of non-empty strings")
    if item["review"] == "approved" and not item["reviewed_text"]:
        raise ValueError(f"{item['id']}: an approval records the exact target statement in reviewed_text")
    if "reviewed_definitions" in item:
        _validate_reviewed_definitions(item)
    if item["target_file"] is not None:
        path = PurePosixPath(item["target_file"])
        if path.is_absolute() or ".." in path.parts or not path.parts:
            raise ValueError(f"{item['id']}: target_file must be a path inside the target root")


def update(ledger: dict, changes: list[dict]) -> list[dict]:
    """Apply status and evidence changes; an unknown id adds a new item, e.g. a helper lemma.

    The whole batch is validated before anything changes, so a rejected update leaves the ledger as it was.
    """
    if not isinstance(changes, list):
        raise ValueError("changes must be a list")
    draft = copy.deepcopy(ledger)
    by_id = {item["id"]: item for item in draft["items"]}
    touched, seen = [], set()
    for change in changes:
        if not isinstance(change, dict) or not isinstance(change.get("id"), str) or not change["id"]:
            raise ValueError("each change needs a string id")
        unknown = set(change) - EDITABLE - {"id"}
        if unknown:
            raise ValueError(f"{change['id']}: cannot set {', '.join(sorted(unknown))}")
        item = by_id.get(change["id"])
        if item is None:
            item = _item(change["id"], change.get("name") or change["id"])
            draft["items"].append(item)
            by_id[item["id"]] = item
        merged = {**item, **{k: v for k, v in change.items() if k != "id"}}
        if any(merged.get(k) != item.get(k) for k in ("depends_on", "target_file", "target_name", "status", "statement")):
            item.pop("worker_proof", None)
            merged.pop("worker_proof", None)
        # A changed statement or target needs a fresh review, unless this change records one.
        if any(merged.get(f) != item.get(f) for f in REVIEWED_FIELDS):
            if "review" not in change:
                merged["review"], merged["review_note"], merged["reviewed_text"] = None, None, []
                if "reviewed_definitions" in merged:
                    merged["reviewed_definitions"] = []
            elif merged["review"] == "approved" and "reviewed_text" not in change:
                raise ValueError(f"{item['id']}: approving a changed target or statement requires new reviewed_text")
            elif "reviewed_definitions" in item and "reviewed_definitions" not in change:
                merged["reviewed_definitions"] = []
        merged["updated"] = _now()
        item.update(merged)
        if item["id"] not in seen:
            seen.add(item["id"])
            touched.append(item)
    for item in touched:
        _validate(item)
        missing = [d for d in item["depends_on"] if d not in by_id]
        if missing:
            raise ValueError(f"{item['id']}: unknown dependencies {', '.join(missing)}; add them as items first")
    main_ids(draft)
    needed = _needed_by_main(draft)
    for item in touched:
        if item["status"] == "skipped" and item["id"] in needed:
            raise ValueError(f"{item['id']}: a main theorem depends on it, so it cannot be skipped")
    draft["items"] = _ordered(draft["items"])
    if touched:
        draft.pop("last_audit", None)
    ledger.clear()
    ledger.update(draft)
    by_id = {item["id"]: item for item in ledger["items"]}
    return [by_id[item["id"]] for item in touched]


def main_ids(ledger: dict) -> list[str]:
    """Resolve each main theorem to one item: an exact id, otherwise the only item with that name."""
    ids = {item["id"] for item in ledger["items"]}
    names = defaultdict(list)
    for item in ledger["items"]:
        names[item["name"]].append(item["id"])
    resolved = []
    for main in ledger["main"]:
        if main in ids:
            resolved.append(main)
        elif len(names[main]) == 1:
            resolved.append(names[main][0])
        else:
            raise ValueError(f"main theorem {main!r} matches {len(names[main])} items; name it by item id")
    return resolved


def _needed_by_main(ledger: dict) -> set[str]:
    by_id = {item["id"]: item for item in ledger["items"]}
    stack, needed = main_ids(ledger), set()
    while stack:
        current = stack.pop()
        if current in needed or current not in by_id:
            continue
        needed.add(current)
        stack.extend(by_id[current]["depends_on"])
    return needed


def main_items(ledger: dict) -> list[dict]:
    by_id = {item["id"]: item for item in ledger["items"]}
    return [by_id[i] for i in main_ids(ledger)]


def summary(ledger: dict, *, limit: int = 20) -> dict:
    """Counts, the next declarations whose dependencies exist in the target, and open problems."""
    items = ledger["items"]
    status = {item["id"]: item["status"] for item in items}
    counts = {s: 0 for s in STATUSES}
    for item in items:
        counts[item["status"]] += 1
    needed = _needed_by_main(ledger)
    todo = [item for item in items if item["status"] == "todo"]
    ready = [item for item in todo if all(status.get(dep) in AVAILABLE for dep in item["depends_on"])]
    if not ready:
        # Offer the first item on a cycle of declarations that are all still to do, e.g. mutual recursion.
        deps = {item["id"]: [d for d in item["depends_on"] if status.get(d) == "todo"] for item in todo}

        def on_cycle(start):
            stack, seen = list(deps[start]), set()
            while stack:
                current = stack.pop()
                if current == start:
                    return True
                if current not in seen:
                    seen.add(current)
                    stack.extend(deps.get(current, ()))
            return False

        ready = [item for item in todo if on_cycle(item["id"])
                 and all(status.get(d) in AVAILABLE | {"todo"} for d in item["depends_on"])][:1]
    ready.sort(key=lambda item: item["id"] not in needed)

    def brief(item):
        return {k: item[k] for k in ("id", "name", "kind", "source_path", "depends_on", "external",
                                     "target_name", "target_file", "note") if item[k] not in (None, [])}

    mains = main_items(ledger)
    return {
        "source": ledger["source"], "target": ledger["target"],
        "counts": counts, "total": len(items), "needed_by_main": len(needed),
        "main": [{"id": m["id"], "status": m["status"], "review": m["review"],
                  "target_name": m["target_name"], "target_file": m["target_file"]} for m in mains],
        "next": [brief(item) for item in ready[:limit]],
        "to_prove": [brief(item) for item in sorted((i for i in items if i["status"] == "stated"),
                                                    key=lambda i: i["id"] not in needed)][:limit],
        "blocked": [brief(item) for item in items if item["status"] == "blocked"][:limit],
        "awaiting_review": [item["id"] for item in mains
                            if item["status"] in {"stated", "done"} and item["review"] != "approved"],
        "warnings": bundle_warnings(ledger),
    }
