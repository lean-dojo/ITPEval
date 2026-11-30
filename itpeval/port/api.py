"""Operations shared by the `itpeval port` command and the agent tool server."""
from __future__ import annotations

import re
from pathlib import Path, PurePosixPath

from . import audit as _audit
from . import checks, ledger as _ledger, planning

DEFAULT_LEDGER = "port.json"


def _path(ledger_path: str | None) -> Path:
    return Path(ledger_path or DEFAULT_LEDGER).expanduser().resolve()


def _argv(value, what: str) -> list[str]:
    if not isinstance(value, list) or not value or not all(isinstance(a, str) and a for a in value):
        raise ValueError(f"{what} must be a non-empty argument list")
    return value


def init(*, source_prover: str, source_root: str, target_prover: str, target_root: str, main: list[str],
         build: list[str] | None = None, bundles: list[str] | None = None, ledger: str | None = None,
         resume: bool = False) -> dict:
    """Start a port. Bundles come from `itpeval dataset` runs on the source project."""
    path = _path(ledger or str(Path(target_root) / DEFAULT_LEDGER))
    with _ledger.locked(path):
        if path.exists():
            if not resume:
                raise ValueError(f"{path} already exists; continue with port_status instead of starting over")
            try:
                record = _ledger.load(path)
                source = record["source"]
                target = record["target"]
                identity = (source["prover"], source["root"], target["prover"], target["root"], record["main"])
                existing_bundles = [bundle["path"] for bundle in source["bundles"]]
            except (AttributeError, KeyError, TypeError) as exc:
                raise ValueError(f"{path} is not a valid port ledger") from exc
            requested_bundles = [str(Path(b).resolve()) for b in bundles or ()]
            requested = (source_prover, str(Path(source_root).resolve()), target_prover, str(Path(target_root).resolve()),
                         list(dict.fromkeys(main)))
            if (identity != requested or (build is not None and target.get("build") != build)
                    or (bundles is not None and existing_bundles != requested_bundles)):
                raise ValueError(f"{path} already belongs to a different port")
        else:
            record = _ledger.new_ledger(source_prover=source_prover, source_root=Path(source_root),
                                        target_prover=target_prover, target_root=Path(target_root), main=main,
                                        build=build, bundles=tuple(Path(b) for b in bundles or ()))
            Path(target_root).mkdir(parents=True, exist_ok=True)
            _ledger.save(record, path)
    return {"ledger": str(path), **_ledger.summary(record)}


def status(*, ledger: str | None = None, limit: int = 20) -> dict:
    path = _path(ledger)
    return {"ledger": str(path), **_ledger.summary(_ledger.load(path), limit=limit)}


def plan(*, ledger: str | None = None, item: str | None = None) -> dict:
    """Explain the target prerequisites and native source relations for one theorem or all mains."""
    return planning.explain(_ledger.load(_path(ledger)), item)


def update(*, changes: list[dict], ledger: str | None = None) -> dict:
    path = _path(ledger)
    with _ledger.locked(path):
        record = _ledger.load(path)
        touched = _ledger.update(record, changes)
        _ledger.save(record, path)
    return {"updated": [{"id": i["id"], "status": i["status"], "review": i["review"]} for i in touched],
            "counts": _ledger.summary(record, limit=0)["counts"]}


def configure(*, ledger: str | None = None, build: list[str] | None = None, check: list[str] | None = None,
              check_success: str | None = None, build_success: str | None = None,
              allowances: list[dict] | None = None, allowed_axioms: list[dict] | None = None,
              module_root: str | None = None) -> dict:
    """Set target commands, the output their success requires, written allowances, or the Lean module root."""
    path = _path(ledger)
    with _ledger.locked(path):
        record = _ledger.load(path)
        target = record["target"]
        previous_target = target.copy()
        if build is not None:
            target["build"] = _argv(build, "build")
        if check is not None:
            if not any("{file}" in a or "{rel}" in a for a in _argv(check, "check")):
                raise ValueError("check must mention {file} or {rel}")
            target["check"] = check
        for key, pattern in (("check_success", check_success), ("build_success", build_success)):
            if pattern is not None:
                re.compile(pattern)
                target[key] = pattern or None
        if allowances is not None:
            for entry in allowances:
                if not isinstance(entry, dict) or not {"file", "token", "reason"} <= set(entry) \
                        or not str(entry["reason"]).strip():
                    raise ValueError("each allowance needs file (or *), token and a reason")
            target["allowances"] = [{k: entry[k] for k in ("file", "token", "reason")} for entry in allowances]
        if allowed_axioms is not None:
            for entry in allowed_axioms:
                if not isinstance(entry, dict) or not isinstance(entry.get("name"), str) or not entry["name"] \
                        or not isinstance(entry.get("reason"), str) or not entry["reason"].strip():
                    raise ValueError("each allowed axiom needs a name and a reason")
            target["allowed_axioms"] = [{"name": e["name"], "reason": e["reason"]} for e in allowed_axioms]
        if module_root is not None:
            if not isinstance(module_root, str) or PurePosixPath(module_root).is_absolute() \
                    or ".." in PurePosixPath(module_root).parts:
                raise ValueError("module_root must be a directory inside the target root")
            target["module_root"] = module_root
        if target != previous_target:
            record.pop("last_audit", None)
        _ledger.save(record, path)
    return {"target": target}


def check(*, file: str, prover: str | None = None, project_dir: str | None = None, timeout_s: int = 600,
          ledger: str | None = None, cancel=None) -> dict:
    """Check one file natively. With a ledger, use the port's target prover, root and check command."""
    template = success = None
    if ledger is not None or prover is None:
        target = _ledger.load(_path(ledger))["target"]
        prover, project_dir = target["prover"], project_dir or target["root"]
        template, success = target.get("check"), target.get("check_success")
    return checks.check_file(prover, Path(file), project_dir=Path(project_dir) if project_dir else None,
                             timeout_s=timeout_s, template=template, success=success, cancel=cancel)


def build(*, ledger: str | None = None, timeout_s: int = 3600, cancel=None) -> dict:
    return checks.run_build(_ledger.load(_path(ledger)), timeout_s=timeout_s, cancel=cancel)


def audit(*, ledger: str | None = None, timeout_s: int = 7200, cancel=None) -> dict:
    path = _path(ledger)
    return _audit.audit(_ledger.load(path), path, timeout_s=timeout_s, cancel=cancel)


def toolchain(*, prover: str) -> dict:
    return checks.toolchain(prover)
