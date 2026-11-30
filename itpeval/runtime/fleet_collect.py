"""Collect native extraction bundles and proof episodes for the training exporter."""
from __future__ import annotations

import json
import sys
from glob import has_magic
from pathlib import Path

from itpeval.core.records import digest
from itpeval.core.types import logical_path
from itpeval.corpus.storage import project_file
from itpeval.environments import load_project, prepare_project
from itpeval.environments.cache import write_json


def validate_unit(unit):
    field = "entrypoint" if unit["kind"] == "extract" else "manifest"
    name = unit.get(field)
    if not isinstance(name, str):
        raise ValueError(f"expected a project-relative {field}")
    logical_path(name)
    if "infoview" in unit and type(unit["infoview"]) is not bool:
        raise ValueError("infoview must be a boolean")
    if unit["kind"] == "rollout":
        from itpeval.learning.rollouts import recorded_config
        recorded_config(unit.get("candidates"), unit.get("model"))


def entrypoints_in(project, selections):
    for selection in selections:
        name = logical_path(Path(selection).as_posix())
        if not has_magic(name) or (project / name).is_file():
            yield name
            continue
        matches = sorted(path.relative_to(project) for path in project.glob(name) if path.is_file())
        if not matches:
            raise ValueError(f"no entrypoints match {selection!r} in {project}")
        yield from (path.as_posix() for path in matches)


def collection_units(entrypoints, attempts, *, infoview=False):
    """One worker per distinct entrypoint or ordered sequence of attempts."""
    units = []
    seen = set()

    def add(unit):
        field = "entrypoint" if unit["kind"] == "extract" else "manifest"
        if isinstance(unit[field], str):
            unit[field] = Path(unit[field]).as_posix()
        validate_unit(unit)
        key = digest(unit)
        if key not in seen:
            seen.add(key)
            units.append(dict(unit, id=f"{unit['kind']}-{len(units) + 1:06d}"))

    for name in entrypoints:
        unit = {"kind": "extract", "entrypoint": name}
        if infoview:
            unit["infoview"] = True
        add(unit)
    if attempts is not None:
        with attempts.open(encoding="utf-8") as lines:
            for number, line in enumerate(lines, 1):
                try:
                    row = json.loads(line)
                    if not isinstance(row, dict) or row.keys() - {"manifest", "candidates", "model"}:
                        raise ValueError("expected candidates and optionally a task manifest and model")
                    if row.get("model") is None:
                        row.pop("model", None)
                    add({"kind": "rollout", "manifest": "completion.json", **row})
                except ValueError as exc:
                    raise ValueError(f"{attempts}:{number}: {exc}") from exc
    if not units:
        raise ValueError("supply at least one --entrypoint or an --attempts file with proof candidates")
    return units


def bind_units(units, prepared, timeout):
    from itpeval.backends.projects import build_task
    tasks, seen = {}, set()
    for unit in units:
        if unit["kind"] == "extract":
            yield dict(unit, lock=str(prepared.lock_path), timeout=timeout)
            continue
        name = unit["manifest"]
        if name not in tasks:
            tasks[name] = build_task(prepared, name).task_id
        # Two manifest paths can describe the same locked theorem and model run.
        run = digest([tasks[name], unit["candidates"], unit.get("model")])
        if run not in seen:
            seen.add(run)
            yield dict(unit, lock=str(prepared.lock_path))


def collect_unit(unit, directory, cache):
    prepared = load_project(Path(unit["lock"]), cache=cache)
    if unit["kind"] == "extract":
        from itpeval.extraction import extract_project
        storage = "compact" if prepared.spec.prover == "metamath" else "expanded"
        result = extract_project(prepared, unit["entrypoint"], directory / "bundles",
                                 timeout_s=unit["timeout"], context_storage=storage, infoview=unit.get("infoview", False))
        return {"status": "passed", "entrypoint": unit["entrypoint"], "prover": prepared.spec.prover,
                "bundle": str(result.path.relative_to(directory.parent)), "declarations": result.report["declarations"]}

    from itpeval.backends.projects import build_task
    from itpeval.learning.episodes import export_jsonl
    from itpeval.learning.rollouts import recorded_manifest, rollout_recorded
    task = build_task(prepared, unit["manifest"])
    manifest = recorded_manifest(task, digest([task.task_id]), unit["candidates"], model=unit.get("model"))
    episode = rollout_recorded(task, prepared, manifest)
    path = directory / "episodes.jsonl"
    export_jsonl([episode], path, view="episodes")
    # A rejected proof is a valid observation. An unavailable checker cannot label it.
    verdict = episode.final_evidence["task_success"]
    result = {"status": "error" if verdict is None else "passed", "task_success": verdict,
              "task_id": task.task_id, "prover": task.prover, "manifest": unit["manifest"],
              "episodes": str(path.relative_to(directory.parent))}
    if verdict is None:
        evidence = episode.final_evidence
        result["diagnostic"] = f"{evidence['execution_outcome']}: {evidence['stderr'][-2000:]}".rstrip(": ")
    return result


def training_inputs(directory):
    """Recover the original training inputs from a completed Fleet collection."""
    from itpeval.corpus.library_collection import load_catalog
    directory = directory.resolve(strict=True)
    work = directory / "fleet"
    rows = json.loads((work / "report.json").read_bytes())["units"]
    if not rows or any(row.get("status") != "passed" or row.get("kind") not in {"extract", "rollout"} for row in rows):
        raise ValueError(f"collection has incomplete workers: {work / 'report.json'}")
    plan = json.loads((directory / "plan.json").read_bytes())
    units = {unit["id"]: unit for unit in plan["units"]}
    if {row["id"] for row in rows} != units.keys() or len(rows) != len(units):
        raise ValueError(f"collection receipts do not cover the plan in {directory}")
    bundles, bindings = set(), {}
    for row in rows:
        unit = units[row["id"]]
        if row["kind"] != unit["kind"]:
            raise ValueError(f"worker kind differs from the plan for {row['id']}")
        if row["kind"] == "extract":
            bundles.add((work / logical_path(row["bundle"])).resolve(strict=True))
        else:
            episode = project_file(work, row["episodes"])
            if episode in bindings:
                raise ValueError(f"shared episode file in worker receipts: {episode}")
            bindings[episode] = (row["task_id"], row["prover"], unit["lock"], unit["manifest"])
    libraries = load_catalog(directory / "catalog.json") if bundles else ()
    if bundles != {path for library in libraries for path in library.bundles}:
        raise ValueError(f"library catalog differs from worker receipts in {directory}")
    return libraries, bindings


def collect(args):
    from itpeval.learning.training_data import export_options, export_training_data, validate_export_options
    from itpeval.runtime.fleet import allocation, run_plan
    shape = allocation(args)
    options = export_options(args)
    validate_export_options(**options)
    if args.timeout_s < 1:
        raise ValueError("--timeout-s must be positive")
    output = args.output.resolve()
    if args.lock:
        prepared = load_project(args.lock)
        if args.prover is not None and args.prover != prepared.spec.prover:
            raise ValueError(f"the lock selects {prepared.spec.prover}, got {args.prover}")
        project = prepared.project
    else:
        if not args.prover:
            raise ValueError("select a prover or use --lock")
        project = (args.project or Path.cwd()).resolve(strict=True)
    if output.is_relative_to(project):
        raise ValueError("place --output outside the source project, on shared storage")
    units = collection_units(entrypoints_in(project, args.entrypoint), args.attempts, infoview=args.infoview)
    prover = prepared.spec.prover if args.lock else args.prover
    if args.infoview and (prover != "lean4" or not args.entrypoint):
        raise ValueError("--infoview requires Lean library entrypoints")
    for unit in units:
        project_file(project, unit.get("entrypoint") or unit["manifest"])
    output.mkdir(mode=0o700, parents=True, exist_ok=False)
    if not args.lock:
        prepared = prepare_project(args.prover, project, prefix=Path(args.prefix), cache=output / "prepared")
    plan = output / "plan.json"
    workload = {"units": list(bind_units(units, prepared, args.timeout_s))}
    write_json(plan, workload)
    work = output / "fleet"
    code = run_plan(plan, work, prepared.prefix, shape, data=workload, trace=args.trace, report_stream=sys.stderr)
    if code:
        return code

    rows = json.loads((work / "report.json").read_bytes())["units"]
    bundles = [str((work / row["bundle"]).relative_to(output)) for row in rows if "bundle" in row]
    if bundles:
        write_json(output / "catalog.json", {"schema_version": 1, "libraries": [
            {"name": prepared.spec.project_name, "revision": prepared.spec.project_revision, "bundles": bundles}
        ]})
    result = export_training_data(output / "data", collections=[output], **options)
    print(json.dumps({"dataset": str(output / "data"), "report": str(work / "report.json"),
                      "views": result["views"]}, sort_keys=True))
    return 0
