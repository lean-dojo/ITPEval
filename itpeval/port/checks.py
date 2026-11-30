"""Native checks for ported files: the prover's own tools plus a scan for escape hatches.

A file can compile and still prove nothing (`sorry` under quick_and_dirty, a new
axiom, a skipped proof). The scan lists such constructs with their lines so a port
counts a declaration as done only when the prover accepts it and nothing was waived.
"""
from __future__ import annotations

import hashlib
import json
import os
import re
import shlex
import shutil
import tempfile
from pathlib import Path

from itpeval.languages import SOURCE_SUFFIXES
from itpeval.adapter_paths import default_prefix
from itpeval.runtime.process import run_process, task_environment

# Build outputs and dependencies; HOL4 writes generated theories under .hol.
SKIP_DIRS = frozenset({".git", ".lake", "lake-packages", "_build", "_opam", "node_modules", ".hol",
                       ".itpeval-port", "__pycache__"})

# How each language writes comments and strings: (line comment, block open, block close, nested, strings).
_LEXICON = {
    "lean4": ("--", "/-", "-/", True, True), "agda": ("--", "{-", "-}", True, True),
    "rocq": (None, "(*", "*)", True, True), "isabelle": (None, "(*", "*)", True, True),
    "hol-light": (None, "(*", "*)", True, True), "hol4": (None, "(*", "*)", True, True),
    "acl2": (";", "#|", "|#", False, True), "metamath": (None, "$(", "$)", False, False),
    "mizar": ("::", None, None, False, False), "pvs": ("%", None, None, False, True),
}


def strip_comments(prover: str, text: str) -> str:
    """Blank out comments, keeping line breaks and every string literal, so strings cannot hide code."""
    line, opener, closer, nested, strings = _LEXICON[prover]
    out, i, depth, n = [], 0, 0, len(text)
    while i < n:
        if depth == 0 and strings and text[i] == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            out.append(text[i:j + 1])
            i = j + 1
            continue
        quoted = re.match(r"\{([a-z_]*)\|", text[i:i + 40]) if prover == "hol-light" and depth == 0 else None
        if quoted:  # OCaml quoted string {id|...|id}
            j = text.find("|" + quoted.group(1) + "}", i + len(quoted.group(0)))
            j = n if j < 0 else j + len(quoted.group(1)) + 2
            out.append(text[i:j])
            i = j
            continue
        if depth == 0 and strings and text.startswith(("'\"'", "'\\\"'"), i):  # a quote character literal
            k = 3 if text[i + 1] == '"' else 4
            out.append(text[i:i + k])
            i += k
            continue
        if prover == "agda" and depth == 0 and text.startswith("{-#", i):  # pragmas are code
            j = text.find("#-}", i)
            j = n if j < 0 else j + 3
            out.append(text[i:j])
            i = j
            continue
        if opener and text.startswith(opener, i) and (depth == 0 or nested):
            depth += 1
            out.append(" " * len(opener))
            i += len(opener)
            continue
        if depth and text.startswith(closer, i):
            depth -= 1
            out.append(" " * len(closer))
            i += len(closer)
            continue
        if depth == 0 and line and text.startswith(line, i):
            j = text.find("\n", i)
            j = n if j < 0 else j
            out.append(" " * (j - i))
            i = j
            continue
        out.append(text[i] if depth == 0 or text[i] == "\n" else " ")
        i += 1
    return "".join(out)


_ADMISSION = r"\b(?:sorry|admit|admitted|oops|cheat)\b"
_BOUNDED = r"(?<![\w'.])"
# Constructs that prove nothing or enlarge the trusted logic. Any of them fails a port.
# Each rule is (pattern, flags, raw): raw rules read comments too, for pragmas that live there.
FORBIDDEN: dict[str, list[tuple[str, int, bool]]] = {
    "lean4": [(_ADMISSION, re.I, False), (_BOUNDED + r"(?:axiom|constant)\b", 0, False),
              (r"\bsorryAx\b|\bdebug\.skipKernelTC\b", 0, False)],
    "rocq": [(_ADMISSION, re.I, False), (_BOUNDED + r"(?:Axiom|Axioms|Conjecture)\b", 0, False),
             (_BOUNDED + r"Abort\b", 0, False), (r"\bUnset\s+(?:Guard|Positivity|Universe)\s+Checking\b", 0, False),
             (r"#\[\s*bypass_check", 0, False), (r"\bAdmit\s+Obligations\b", 0, False)],
    "isabelle": [(_ADMISSION, re.I, False), (_BOUNDED + r"(?:axiomatization|axioms|oracle)\b", 0, False),
                 (r"\bquick_and_dirty\b|\bSkip_Proof\b", 0, False)],
    "hol-light": [(_ADMISSION, re.I, False), (r"\b(?:new_axiom|mk_thm|CHEAT_TAC)\b", 0, False)],
    "hol4": [(_ADMISSION, re.I, False), (r"\b(?:new_axiom|mk_thm|mk_oracle_thm)\b", 0, False)],
    "agda": [(_ADMISSION, re.I, False), (_BOUNDED + r"postulate\b|\{!.*?!\}|(?<![\w'-])\?(?![\w'-])", 0, False),
             (r"\{-#\s*(?:TERMINATING|NON_TERMINATING|NO_POSITIVITY_CHECK|NO_UNIVERSE_CHECK|NO_COVERAGE_CHECK|"
              r"POLARITY|NON_COVERING)\b", re.I, True),
             (r"--(?:allow-unsolved-metas|allow-incomplete-matches|type-in-type|omega-in-omega|no-termination-check|"
              r"no-positivity-check|no-universe-check|no-coverage-check|no-confluence-check|allow-exec)\b", re.I, True)],
    "acl2": [(r"(?i)\(\s*(?:acl2::)?(?:defaxiom|skip-proofs|defttag|set-ld-skip-proofsp|include-raw|progn!|"
              r"set-raw-mode)\b", 0, False)],
    "metamath": [(r"\$=[^$]*?(?<!\S)\?(?!\S)[^$]*?\$\.", 0, False)],
    "mizar": [(r"(?m)^\s*::\$P-", 0, True), (r"@proof\b", 0, False)],
    "pvs": [(_ADMISSION, re.I, False), (r"(?i):\s*(?:AXIOM|POSTULATE|CONJECTURE)\b", 0, False)],
}
# Constructs that are sometimes legitimate. Each use needs a written allowance in the ledger.
REVIEW: dict[str, list[tuple[str, int, bool]]] = {
    "lean4": [(r"\bnative_decide\b|\bimplemented_by\b|@\[\s*extern\b|\bunsafe\b", 0, False)],
    "rocq": [(r"\bvm_compute\b|\bnative_compute\b|\bUnset\s+\w+\s+Checking\b", 0, False),
             (_BOUNDED + r"Parameters?\b", 0, False)],  # module-type fields; a top-level one is an axiom
    "isabelle": [(r"(?m)^\s*(?:ML|ML_file|ML_val|setup|local_setup|method_setup|declaration)\b", 0, False)],
    "hol-light": [(r"\bObj\.magic\b", 0, False)],
    "hol4": [(r"\bObj\.magic\b", 0, False)],
    "acl2": [(r"(?i)\(\s*(?:acl2::)?(?:make-event|defattach|ld|trust-tag)\b", 0, False)],
    "metamath": [(r"(?:^|\s)[\w.-]+\s+\$a\s+\|-", 0, False)],
    "agda": [(r"\{-#\s*(?:BUILTIN|COMPILE|FOREIGN|REWRITE)\b", re.I, True)],
    "mizar": [],
    "pvs": [],
}


def scan_text(prover: str, text: str) -> tuple[list[dict], list[dict]]:
    """Return (forbidden, needs_review) findings with 1-based line numbers."""
    code = strip_comments(prover, text)
    findings = []
    for table in (FORBIDDEN, REVIEW):
        found = []
        for pattern, flags, raw in table.get(prover, ()):
            haystack = text if raw else code
            for match in re.finditer(pattern, haystack, flags):
                # Patterns may start with ^\s*; count lines from the token itself.
                start = match.start() + len(match.group(0)) - len(match.group(0).lstrip())
                found.append({"line": haystack.count("\n", 0, start) + 1, "token": match.group(0).strip()[:80]})
        found.sort(key=lambda f: f["line"])
        findings.append(found)
    return findings[0], findings[1]


def source_files(prover: str, root: Path):
    suffixes = SOURCE_SUFFIXES[prover]
    for directory, dirs, files in os.walk(root):
        dirs[:] = sorted(d for d in dirs if d not in SKIP_DIRS)
        for name in sorted(files):
            if name.endswith(suffixes):
                yield Path(directory) / name


def toolchain(prover: str, prefix: Path | None = None) -> dict:
    """Where the prover's native tools live, for writing build commands."""
    prefix = Path(prefix or default_prefix()).expanduser().resolve()
    bin_dir = prefix / prover / "bin"
    tools = sorted(p.name for p in bin_dir.iterdir()) if bin_dir.is_dir() else []
    return {"prover": prover, "prefix": str(prefix), "bin": str(bin_dir), "tools": tools, "installed": bool(tools),
            "install": f"itpeval install {prover}"}


def _tail(text: str, limit: int) -> str:
    return text if len(text) <= limit else "...\n" + text[-limit:]


def _rocq_project_arguments(root: Path) -> list[str]:
    """Use the same native load paths as the project's Rocq build."""
    for name in ("RocqMakefile", "CoqMakefile"):
        config = root / (name + ".conf")
        if (root / name).is_file() and config.is_file():
            # rocq makefile records the effective flags here, including an implicit -R . Top.
            for line in config.read_text(encoding="utf-8").splitlines():
                if line.startswith("COQMF_COQLIBS ="):
                    return shlex.split(line.partition("=")[2])
    for name in ("_RocqProject", "_CoqProject"):
        if (root / name).is_file():
            return shlex.split((root / name).read_text(encoding="utf-8"), comments=True)
    return []


def coq_flags(root: Path) -> list[str]:
    words = _rocq_project_arguments(root)
    flags, i = [], 0
    while i < len(words):
        if words[i] in {"-Q", "-R"} and i + 2 < len(words):
            flags += words[i:i + 3]
            i += 3
        elif words[i] == "-I" and i + 1 < len(words):
            flags += words[i:i + 2]
            i += 2
        else:
            i += 1
    return flags


def hol_light_loader(root: Path, files: list[Path], body: str = "", *, before: str = "") -> Path:
    """hollight-run starts inside the HOL Light installation; move back to the project before loading."""
    lines = [f"Sys.chdir {json.dumps(str(root))};;", before.rstrip("\n")] + [f"loadt {json.dumps(str(f))};;"
                                                                          for f in files]
    text = "\n".join(line for line in lines if line) + "\n" + body
    loader = root / ".itpeval-port" / f"load-{hashlib.sha256(text.encode()).hexdigest()[:16]}.ml"
    loader.parent.mkdir(exist_ok=True)
    loader.write_text(text, encoding="utf-8")
    return loader


def _isabelle_logic(root: Path) -> str:
    root_file = root / "ROOT"
    if root_file.is_file():
        match = re.search(r"\bsession\s+\S+(?:\s+in\s+\S+)?\s*=\s*\"?([\w-]+)\"?\s*\+",
                          strip_comments("isabelle", root_file.read_text(encoding="utf-8")))
        if match:
            return match.group(1)
    return "HOL"


def _isabelle_command(root: Path, file: Path, *, legacy: bool = False) -> list[str]:
    argv = ["isabelle", "process" if legacy else "process_theories",
            "-l", _isabelle_logic(root), "-o", "quick_and_dirty=false"]
    # A ROOT can register this very directory for another session. Draft owns -D
    # while processing a file. A subdirectory or the legacy process can include the root.
    if (legacy or file.parent != root) and ((root / "ROOT").is_file() or (root / "ROOTS").is_file()):
        argv.extend(("-d", str(root)))
    return argv + (["-T", str(file.with_suffix(""))] if legacy else ["-D", str(file.parent), file.stem])


# Native single-file checks. The agent can replace any of them with port_configure(check=[...]).
METAMATH_OK = r"All proofs in the database were verified"


def native_check(prover: str, root: Path, file: Path, template: list[str] | None = None) -> tuple[list[str], Path, str | None]:
    """Return (argv, cwd, required output pattern) for checking one file in its project."""
    values = {"file": str(file), "rel": file.relative_to(root).as_posix() if file.is_relative_to(root) else str(file),
              "dir": str(file.parent), "root": str(root), "stem": file.name.split(".")[0]}
    if template:
        return [part.format(**values) for part in template], root, None
    if prover == "lean4":
        lake = any((root / n).is_file() for n in ("lakefile.lean", "lakefile.toml"))
        return (["lake", "env", "lean", str(file)] if lake else ["lean", str(file)]), root, None
    if prover == "rocq":
        return ["rocq", "compile", *coq_flags(root), str(file)], root, None
    if prover == "hol-light":
        return ["hollight-run", str(hol_light_loader(root, [file]))], root, None
    if prover == "hol4":
        if not file.name.endswith("Script.sml"):
            raise ValueError("HOL4 checks theory scripts named <Name>Script.sml")
        return ["Holmake", file.name.removesuffix("Script.sml") + "Theory.uo"], file.parent, None
    if prover == "agda":
        # --safe rejects postulates and unsafe pragmas in the file and everything it imports.
        return ["agda", "--safe", str(file)], root, None
    if prover == "isabelle":
        return _isabelle_command(root, file), root, None
    if prover == "metamath":
        return ["metamath", f'read "{file}"', "verify proof *", "exit"], root, METAMATH_OK
    raise ValueError(f"set a check command for {prover} with port_configure(check=[..., '{{file}}']); "
                     f"itpeval/provers/{prover}/check.sh shows how ITPEval runs this prover")


def _succeeded(prover: str, result, required: str | None) -> bool:
    ok = result.outcome == "exited" and result.returncode == 0
    if required is not None:
        ok = ok and re.search(required, result.stdout) is not None
    # Failures these provers report in their output even when they exit normally.
    if prover == "metamath":
        ok = ok and "?Error" not in result.stdout
    if prover == "acl2":
        ok = ok and re.search(r"ACL2 Error|\*\*\*\* FAILED \*\*\*\*|ABORTING from raw Lisp", result.stdout) is None
    return ok


def check_file(prover: str, file: Path, *, project_dir: Path | None = None, timeout_s: int = 600,
               prefix: Path | None = None, template: list[str] | None = None, success: str | None = None,
               cancel=None, max_chars: int = 12000) -> dict:
    """Check one file with the prover's own tools in its project and scan it for escape hatches."""
    file = Path(file).expanduser().resolve()
    root = Path(project_dir).expanduser().resolve() if project_dir else file.parent
    if not file.is_file():
        raise FileNotFoundError(f"no such file: {file}")
    forbidden, review = scan_text(prover, file.read_text(encoding="utf-8", errors="replace"))
    argv, cwd, required = native_check(prover, root, file, template)
    result = run_native(prover, argv, cwd, timeout_s=timeout_s, prefix=prefix, cancel=cancel)
    if prover == "isabelle" and template is None and result.returncode != 0 \
            and 'Unknown Isabelle tool: "process_theories"' in result.stdout:
        argv = _isabelle_command(root, file, legacy=True)
        result = run_native(prover, argv, cwd, timeout_s=timeout_s, prefix=prefix, cancel=cancel)
    elif (prover == "isabelle" and template is None and result.returncode != 0 and file.is_relative_to(root)
          and any((root / name).is_file() for name in ("ROOT", "ROOTS"))
          and re.search(r"Duplicate use of directory|[Uu]ndefined session|Bad (?:parent session|session|theory import)"
                        r"|Cannot load theory", result.stdout)):
        # A project-local parent or qualified import needs -d ROOT. Give Draft a
        # separate source tree so its directory and relative imports are both valid.
        with tempfile.TemporaryDirectory(prefix="itpeval-isabelle-") as tmp:
            shadow = Path(tmp) / "project"
            shutil.copytree(root, shadow, symlinks=True, ignore=shutil.ignore_patterns(*SKIP_DIRS))
            draft_file = shadow / file.relative_to(root)
            argv = ["isabelle", "process_theories", "-l", _isabelle_logic(root), "-o", "quick_and_dirty=false",
                    "-d", str(root), "-D", str(draft_file.parent), draft_file.stem]
            result = run_native(prover, argv, cwd, timeout_s=timeout_s, prefix=prefix, cancel=cancel)
    ok = _succeeded(prover, result, success or required)
    return {"prover": prover, "file": str(file), "command": argv, "accepted": ok, "complete": ok and not forbidden,
            "execution_outcome": result.outcome, "returncode": result.returncode, "duration_ms": result.duration_ms,
            "forbidden": forbidden, "needs_review": review, "log": _tail(result.stdout, max_chars)}


def run_native(prover: str, argv: list[str], cwd: Path, *, timeout_s: int, prefix: Path | None, cancel=None):
    tools = toolchain(prover, prefix)
    env = task_environment()
    env["PATH"] = os.pathsep.join([tools["bin"], env.get("PATH", "")])
    env["ITPEVAL_PREFIX"] = tools["prefix"]
    return run_process(argv, cwd=cwd, env=env, timeout_s=timeout_s, merge_stderr=True, cancel=cancel)


def run_build(ledger: dict, *, timeout_s: int = 3600, prefix: Path | None = None, cancel=None,
              max_chars: int = 12000) -> dict:
    """Run the target project's native build command under ITPEval's process supervision."""
    target = ledger["target"]
    argv = target.get("build")
    if not argv:
        raise ValueError("the ledger has no target build command; set one with port_init or port_configure")
    result = run_native(target["prover"], argv, Path(target["root"]), timeout_s=timeout_s, prefix=prefix,
                        cancel=cancel)
    return {"command": argv, "cwd": target["root"],
            "accepted": _succeeded(target["prover"], result, target.get("build_success")),
            "execution_outcome": result.outcome, "returncode": result.returncode,
            "duration_ms": result.duration_ms, "log": _tail(result.stdout, max_chars)}
