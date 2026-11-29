"""Map a named project's native build units onto an existing Slurm allocation."""
from __future__ import annotations

import json
import os
from pathlib import Path
import shutil
import uuid

from itpeval.adapter_paths import adapter_root
from itpeval.runtime.fleet import allocation, run_plan


def _inputs(project, targets, patterns):
    if targets:
        files = []
        for target in targets:
            path = (project / target).resolve(strict=True)
            if not path.is_relative_to(project) or not path.is_file() or not any(path.match(p) for p in patterns):
                raise ValueError(f"invalid project target {target!r}")
            files.append(path)
    else:
        files = sorted({path for pattern in patterns for path in project.glob(pattern) if path.is_file()})
    if not files:
        raise ValueError(f"no project inputs matching {', '.join(patterns)} in {project}; supply itpeval-fleet.json for a custom layout")
    return list(dict.fromkeys(files))


def native_units(prover, project, prefix, targets, width, cpus):
    def build(argv):
        return {"kind": "build", "cwd": str(project), "argv": list(map(str, argv))}

    def binary(name):
        installed = prefix / prover / "bin" / name
        return str(installed) if os.access(installed, os.X_OK) else name

    if prover == "isabelle":
        if not any((project / name).is_file() for name in ("ROOT", "ROOTS")):
            raise ValueError("an Isabelle project needs ROOT or ROOTS")
        return [build([binary("isabelle"), "build", "-o", f"threads={cpus}", "-d" if targets else "-D", ".", *targets])]
    if prover == "hol4":
        if not (project / "Holmakefile").is_file() and not list(project.glob("*Script.sml")):
            raise ValueError("a HOL4 project needs a Holmakefile or a theory script")
        return [build([binary("Holmake"), "-j", cpus, *targets])]
    if prover == "acl2":
        books = [t for t in targets if t.endswith(".lisp")] if targets else list(project.glob("*.lisp"))
        if books:
            # cert.pl owns the dependency graph and its shared certificates.
            files = _inputs(project, targets, ("*.lisp",))
            cert = shutil.which("cert.pl") or next(iter(sorted((prefix / "acl2").glob("src/acl2-*/books/build/cert.pl"))), None)
            if not cert:
                raise ValueError("ACL2 book certification needs cert.pl in PATH or in the installed ACL2 books")
            return [build(["env", f"ACL2={binary('acl2')}", cert, "-j", cpus, *[f.relative_to(project) for f in files]])]

    patterns = {"pvs": ("*.pvs",), "mizar": ("*.miz", "text/*.miz"), "metamath": ("*.mm",),
                "agda": ("*.agda", "*.lagda.md"), "acl2": ("*.lsp",), "hol-light": ("*.ml",)}
    search = patterns[prover]
    if prover == "agda" and not targets:
        if not any(p.is_file() for pattern in search for p in project.glob(pattern)):
            search = tuple(f"src/**/{pattern}" for pattern in search)
    files = _inputs(project, targets, search)
    if prover == "hol-light" and not targets and len(files) > 1:
        if (project / "load.ml") in files:
            files = [project / "load.ml"]
        else:
            raise ValueError("select the HOL Light driver script or declare project units in itpeval-fleet.json")
    units = []
    for path in files:
        entry = str(path.relative_to(project))
        if prover == "metamath":
            unit = {"kind": prover, "database": str(path), "shards": width}
        elif prover in {"mizar", "pvs"}:
            unit = {"kind": prover, "project": str(project), "entrypoint": entry}
            if prover == "pvs":
                unit["obligations"] = "all"
        elif prover == "agda":
            includes = ["-i", "."]
            if path.is_relative_to(project / "src") and not any(project.glob("*.agda-lib")):
                includes.extend(["-i", "src"])
            unit = build([binary("agda"), "--no-write-interfaces", *includes, entry])
        elif prover == "hol-light":
            unit = build([binary("hollight-run"), path])
        else:
            unit = build(["env", f"ITPEVAL_PREFIX={prefix}", f"ITPEVAL_TASK_DIR={project}",
                          f"ITPEVAL_TASK_FILE={entry}", "ITPEVAL_OPERATION=project_build",
                          "bash", adapter_root("acl2") / "check.sh"])
        units.append(unit)
    return units


def build_project(args):
    project = args.project.resolve(strict=True)
    path = project / "itpeval-fleet.json"
    if not path.is_file():
        if args.prover == "lean4":
            from itpeval.backends.lean4.slurm import lean_build
            return lean_build(args)
        if args.prover == "rocq":
            from itpeval.backends.rocq.slurm import rocq_build
            return rocq_build(args)
    shape = allocation(args)
    job, hosts, slots, cpus = shape
    if path.is_file():
        data = json.loads(path.read_bytes())
        if not isinstance(data, dict) or data.pop("prover", None) != args.prover:
            raise ValueError(f"{path} must declare prover {args.prover!r}")
        if args.targets or any(getattr(args, key, None) for key in ("makefile", "toolchain", "pipeline_imports")):
            raise ValueError("the project plan defines the targets and native build commands")
        allowed = {"build"} | ({args.prover} & {"metamath", "mizar", "pvs"})
        if not isinstance(data.get("units"), list) or not all(isinstance(u, dict) and u.get("kind") in allowed for u in data["units"]):
            raise ValueError(f"expected native {args.prover} or build units in {path}")
    else:
        units = native_units(args.prover, project, Path(args.prefix).resolve(), args.targets, len(hosts) * slots, cpus)
        data = {"units": [dict(unit, id=f"{args.prover}-{i}") for i, unit in enumerate(units, 1)]}
    cache = Path(os.environ.get("XDG_CACHE_HOME", Path.home() / ".cache"))
    run = cache / "itpeval/fleet" / f"{args.prover}-{job}-{uuid.uuid4().hex}"
    return run_plan(path, run.resolve(), args.prefix, shape, data=data, trace=args.trace, default_timeout=None)
