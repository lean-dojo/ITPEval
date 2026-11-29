"""The final gate for a port: everything the main theorems need is done, reviewed and checked natively."""
from __future__ import annotations

import hashlib
import json
import re
import secrets
import tempfile
from datetime import datetime, timezone
from pathlib import Path, PurePosixPath

from . import checks
from .ledger import _needed_by_main, load, locked, main_items, save

LEAN_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
CLOSURE_CHECKS = {"lean4": "#print axioms", "rocq": "Print Assumptions", "hol-light": "axioms () and hyp"}
# Provers whose exit status alone does not show a failed check; each main file needs an explicit check command.
NEEDS_CHECK_COMMAND = frozenset({"acl2", "mizar", "pvs"})


def _allowed(allowances: list[dict], relative: str, token: str) -> bool:
    return any(a.get("file") in (relative, "*") and a.get("token") == token and a.get("reason")
               for a in allowances)


def _probe(ledger: dict, argv: list[str], *, timeout_s: int, prefix: Path | None, cancel) -> dict:
    return checks.run_build({**ledger, "target": {**ledger["target"], "build": argv, "build_success": None}},
                            timeout_s=timeout_s, prefix=prefix, cancel=cancel, max_chars=400000)


def parse_lean_axioms(log: str, nonce: str, mains: list[dict], allowed: set[str]) -> tuple[dict, list[str]]:
    """Read one `#print axioms` report per main theorem, each between this run's markers."""
    found, problems = {}, []
    for i, m in enumerate(mains):
        start, end = f"ITPEVAL-{nonce}-{i}\n", f"ITPEVAL-{nonce}-{i + 1 if i + 1 < len(mains) else 'end'}\n"
        if log.count(start) != 1 or log.count(end) != 1 or log.index(start) > log.index(end):
            problems.append(f"{m['id']}: the axiom report for {m['target_name']} is missing its markers")
            continue
        segment = log[log.index(start) + len(start):log.index(end)]
        name = re.escape(m["target_name"])
        clean = re.findall(rf"^'{name}' does not depend on any axioms$", segment, re.M)
        reports = re.findall(rf"^'{name}' depends on axioms: \[([^\]]*)\]$", segment, re.M)
        if len(clean) + len(reports) != 1:
            problems.append(f"{m['id']}: no single axiom report for {m['target_name']}")
            continue
        axioms = [a.strip() for a in reports[0].split(",") if a.strip()] if reports else []
        found[m["id"]] = axioms
        extra = sorted(set(axioms) - LEAN_AXIOMS - allowed)
        if extra:
            problems.append(f"{m['id']}: {m['target_name']} depends on {', '.join(extra)}")
    return found, problems


def _lean_axioms(ledger, mains, *, timeout_s, prefix, cancel):
    """Rebuild the main modules, then print each main theorem's axioms between unforgeable markers."""
    root = Path(ledger["target"]["root"])
    if not any((root / name).is_file() for name in ("lakefile.lean", "lakefile.toml")):
        return {}, ["the Lean target has no lakefile, so the axioms of the main theorems were not checked"]
    source_dir = PurePosixPath(ledger["target"].get("module_root") or ".")
    modules = sorted({".".join(PurePosixPath(m["target_file"]).relative_to(source_dir).with_suffix("").parts)
                      for m in mains})
    built = _probe(ledger, ["lake", "build", *modules], timeout_s=timeout_s, prefix=prefix, cancel=cancel)
    if not built["accepted"]:
        return {}, ["building the main modules for the axiom check failed:\n" + built["log"][-4000:]]
    nonce = secrets.token_hex(12)
    with tempfile.TemporaryDirectory(prefix="itpeval-port-") as tmp:
        probe = Path(tmp) / "Axioms.lean"
        probe.write_text("".join(f"import {m}\n" for m in modules) + "".join(
            f'#eval IO.println "ITPEVAL-{nonce}-{i}"\n#print axioms {m["target_name"]}\n'
            for i, m in enumerate(mains)) + f'#eval IO.println "ITPEVAL-{nonce}-end"\n', encoding="utf-8")
        result = _probe(ledger, ["lake", "env", "lean", str(probe)], timeout_s=timeout_s, prefix=prefix,
                        cancel=cancel)
    if not result["accepted"]:
        return {}, ["printing the axioms of the main theorems failed:\n" + result["log"][-4000:]]
    allowed = {a["name"] for a in ledger["target"].get("allowed_axioms", [])}
    return parse_lean_axioms(result["log"], nonce, mains, allowed)


_ROCQ_CONDITIONS = re.compile(r"is assumed to be|relies on|unsafe|Section Variables:|Constants:|"
                              r"Opaque constants|Transparent constants", re.I)


def parse_rocq_assumptions(log: str, allowed: set[str]) -> tuple[list[str] | None, list[str]]:
    """Accept either Rocq's closed report or an axiom list; anything else is not evidence."""
    conditions = sorted({line.strip() for line in log.splitlines() if _ROCQ_CONDITIONS.search(line)})
    closed = log.count("Closed under the global context")
    if closed:
        if closed != 1 or "Axioms:" in log or conditions:
            return None, ["Print Assumptions gave conflicting reports"]
        return [], []
    if log.count("Axioms:") != 1:
        return None, ["Print Assumptions gave no recognizable report"]
    body = log.split("Axioms:", 1)[1]
    axioms = re.findall(r"^([\w.']+) :", body, re.M)
    problems = [f"Print Assumptions reports: {c}" for c in conditions]
    if not axioms:
        problems.append("Print Assumptions listed no axiom names under Axioms:")
    extra = sorted(set(axioms) - allowed)
    if extra:
        problems.append(f"rests on {', '.join(extra)}")
    return axioms, problems


def _rocq_logical(root: Path, target_file: str) -> str | None:
    flags, path = checks.coq_flags(root), (root / target_file).resolve().with_suffix("")
    for i in range(0, len(flags) - 2):
        if flags[i] in {"-Q", "-R"}:
            directory, logical = Path(flags[i + 1]), flags[i + 2]
            directory = (directory if directory.is_absolute() else root / directory).resolve()
            if path.is_relative_to(directory):
                parts = path.relative_to(directory).parts
                return ".".join(([logical] if logical else []) + list(parts))
    return None


def _rocq_axioms(ledger, mains, *, timeout_s, prefix, cancel):
    """Ask Rocq which assumptions each main theorem rests on."""
    root = Path(ledger["target"]["root"])
    allowed = {a["name"] for a in ledger["target"].get("allowed_axioms", [])}
    found, problems = {}, []
    for m in mains:
        module = _rocq_logical(root, m["target_file"])
        if module is None:
            problems.append(f"{m['id']}: {m['target_file']} is not under a -Q or -R path in _CoqProject")
            continue
        name = m["target_name"] if m["target_name"].startswith(module + ".") else f"{module}.{m['target_name']}"
        with tempfile.TemporaryDirectory(prefix="itpeval-port-") as tmp:
            probe = Path(tmp) / "PortAxioms.v"
            probe.write_text(f"Require {module}.\nPrint Assumptions {name}.\n", encoding="utf-8")
            result = _probe(ledger, ["rocq", "compile", *checks.coq_flags(root), str(probe)],
                            timeout_s=timeout_s, prefix=prefix, cancel=cancel)
        if not result["accepted"]:
            problems.append(f"{m['id']}: Print Assumptions failed:\n" + result["log"][-3000:])
            continue
        axioms, issues = parse_rocq_assumptions(result["log"], allowed)
        found[m["id"]] = axioms
        problems.extend(f"{m['id']}: {issue}" for issue in issues)
    return found, problems


def _hol_light_axioms(ledger, mains, *, timeout_s, prefix, cancel):
    """Load the main files, then require HOL Light's three axioms and no hypotheses on each main theorem.

    The inspection functions are bound under fresh names before any target file loads,
    so the target cannot replace them.
    """
    root = Path(ledger["target"]["root"])
    names = [m["target_name"] for m in mains]
    if not all(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*", n) for n in names):
        return {}, ["HOL Light main theorem names must be OCaml identifiers"]
    nonce = secrets.token_hex(12)
    v = f"itpeval_{nonce}_"
    before = (f"let {v}axioms = axioms and {v}hyp = hyp and {v}concl = concl and {v}term = string_of_term "
              f"and {v}len = Stdlib.List.length and {v}iter = Stdlib.List.iter and {v}out = Stdlib.print_string "
              f"and {v}int = Stdlib.string_of_int and {v}flush = Stdlib.flush and {v}stdout = Stdlib.stdout "
              f"and {v}cat = Stdlib.(^);;\n")
    after = (f'{v}iter (fun th -> {v}out ({v}cat "ITPEVAL-{nonce} axiom " ({v}cat ({v}term ({v}concl th)) "\\n"))) '
             f'({v}axioms ());;\n'
             + "".join(f'{v}out ({v}cat "ITPEVAL-{nonce} hyps {n} " ({v}cat ({v}int ({v}len ({v}hyp {n}))) "\\n"));;\n'
                       for n in names)
             + f'{v}out "ITPEVAL-{nonce} done\\n";; {v}flush {v}stdout;;\n')
    loader = checks.hol_light_loader(root, sorted({(root / m["target_file"]).resolve() for m in mains}), after,
                                     before=before)
    result = _probe(ledger, ["hollight-run", str(loader)], timeout_s=timeout_s, prefix=prefix, cancel=cancel)
    log = result["log"]
    if not result["accepted"] or log.count(f"ITPEVAL-{nonce} done") != 1:
        return {}, ["loading the main files to list HOL Light's axioms failed:\n" + log[-4000:]]
    axioms = re.findall(rf"^ITPEVAL-{nonce} axiom (.*)$", log, re.M)
    problems = []
    if len(axioms) != 3:
        problems.append(f"HOL Light has {len(axioms)} axioms after loading the main files, expected its 3: "
                        + "; ".join(axioms))
    for n in names:
        counts = re.findall(rf"^ITPEVAL-{nonce} hyps {re.escape(n)} (\d+)$", log, re.M)
        if counts != ["0"]:
            problems.append(f"{n} has hypotheses or was not defined by the main files")
    return {m["id"]: axioms for m in mains}, problems


PROBES = {"lean4": _lean_axioms, "rocq": _rocq_axioms, "hol-light": _hol_light_axioms}


def _snapshot(prover: str, root: Path) -> dict[str, str]:
    resolved_root = root.resolve()
    return {path.relative_to(root).as_posix(): path.read_text(encoding="utf-8", errors="replace")
            for path in checks.source_files(prover, root) if path.resolve().is_relative_to(resolved_root)}


def _digest(ledger: dict) -> str:
    return hashlib.sha256(json.dumps({k: ledger[k] for k in ("target", "main", "items")}, sort_keys=True)
                          .encode()).hexdigest()


def audit(ledger: dict, ledger_path: Path, *, timeout_s: int = 7200, prefix: Path | None = None,
          cancel=None) -> dict:
    target = ledger["target"]
    prover, root = target["prover"], Path(target["root"])
    problems: list[str] = []
    audited = _digest(ledger)
    by_id = {item["id"]: item for item in ledger["items"]}
    try:
        mains = main_items(ledger)
    except ValueError as exc:
        return {"passed": False, "problems": [str(exc)]}
    needed = _needed_by_main(ledger)

    dangling = sorted({d for item in ledger["items"] for d in item["depends_on"] if d not in by_id})
    if dangling:
        problems.append("dependencies name items that are not in the ledger: " + ", ".join(dangling[:25]))
    unfinished = [i for i in sorted(needed) if by_id[i]["status"] != "done"]
    if unfinished:
        problems.append(f"{len(unfinished)} declarations the main theorems need are not done: "
                        + ", ".join(unfinished[:25]) + (" ..." if len(unfinished) > 25 else ""))
    for m in mains:
        if not m["target_name"] or not m["target_file"]:
            problems.append(f"{m['id']}: record target_name and target_file for this main theorem")
        elif not (root / m["target_file"]).is_file():
            problems.append(f"{m['id']}: target file {m['target_file']} does not exist")
        if m["review"] != "approved":
            problems.append(f"{m['id']}: the target statement has not been approved by an independent review")
        elif not m.get("reviewed_text"):
            problems.append(f"{m['id']}: the approval records no reviewed_text")

    sources = _snapshot(prover, root)
    if not sources:
        problems.append(f"no {prover} source files under {root}")
    for relative, text in sources.items():
        forbidden, review = checks.scan_text(prover, text)
        for f in forbidden:
            problems.append(f"{relative}:{f['line']}: {f['token']} is not allowed in a finished port")
        for f in review:
            if not _allowed(target.get("allowances", []), relative, f["token"]):
                problems.append(f"{relative}:{f['line']}: {f['token']} needs a written allowance in the ledger")

    # Every snippet must still be live code in the file the reviewer approved.
    reviewed_sources = {}
    for m in mains:
        evidence = [(m["target_file"], snippet) for snippet in m.get("reviewed_text") or []]
        evidence.extend((entry["file"], entry["text"]) for entry in m.get("reviewed_definitions", []))
        for relative, snippet in evidence:
            if relative not in reviewed_sources:
                reviewed_sources[relative] = checks.strip_comments(prover, sources.get(relative, ""))
            reviewed = checks.strip_comments(prover, snippet.replace("\r\n", "\n")).strip()
            if not reviewed or reviewed not in reviewed_sources[relative]:
                problems.append(f"{m['id']}: the reviewed text is not in {relative}: {snippet[:120]!r}")

    build = None
    if target.get("build"):
        build = checks.run_build(ledger, timeout_s=timeout_s, prefix=prefix, cancel=cancel)
        if not build["accepted"]:
            problems.append(f"the target build failed ({build['execution_outcome']}, exit {build['returncode']})")

    files = sorted({m["target_file"] for m in mains if m["target_file"] and (root / m["target_file"]).is_file()})
    axioms = {}
    if prover in PROBES and len(files) == len({m["target_file"] for m in mains}) and all(m["target_name"] for m in mains):
        axioms, axiom_problems = PROBES[prover](ledger, mains, timeout_s=timeout_s, prefix=prefix, cancel=cancel)
        problems.extend(axiom_problems)

    if prover in NEEDS_CHECK_COMMAND and not target.get("check"):
        problems.append(f"set a check command for {prover} with port_configure, so each main file is checked itself")
    else:
        for relative in files:
            result = checks.check_file(prover, root / relative, project_dir=root, timeout_s=timeout_s, prefix=prefix,
                                       template=target.get("check"), success=target.get("check_success"),
                                       cancel=cancel)
            if not result["accepted"]:
                problems.append(f"{relative} does not check ({result['execution_outcome']}, "
                                f"exit {result['returncode']})")

    if _snapshot(prover, root) != sources:
        problems.append("target source files changed while the audit ran; run it again")

    report = {
        "passed": not problems,
        "checked": datetime.now(timezone.utc).replace(microsecond=0).isoformat(),
        "target": {"prover": prover, "root": str(root), "build": target.get("build")},
        "closure_check": CLOSURE_CHECKS.get(prover),
        "main": [{"id": m["id"], "target_name": m["target_name"], "target_file": m["target_file"],
                  "review": m["review"], "axioms": axioms.get(m["id"])} for m in mains],
        "needed": len(needed), "files_scanned": len(sources), "problems": problems,
        "build": None if build is None else {k: build[k] for k in ("accepted", "execution_outcome", "duration_ms")},
    }
    path = Path(ledger_path)
    with locked(path):
        current = load(path)
        fresh = _digest(current) == audited
        stale_note = "the ledger changed during the audit; run it again"
        if not fresh:
            report["problems"].append(stale_note)
            report["passed"] = False
            # A concurrent audit may already describe the current ledger.
            if "last_audit" in current:
                return report
        save(report, path.with_name("audit.json"))
        current["last_audit"] = {"passed": report["passed"], "checked": report["checked"],
                                 **({} if fresh else {"note": stale_note})}
        save(current, path)
    return report
