"""Draft one theorem statement from plain text and check it with its native prover."""
from __future__ import annotations

import os
import re
import shlex
import sys
from pathlib import Path
from tempfile import NamedTemporaryFile, TemporaryDirectory

from eval.pipeline.config import MODELS, PROVER_DISPLAY, PROVER_TIMEOUTS, STATEMENT_TARGET_INSTRUCTIONS
from eval.pipeline.translate import translate
from eval.pipeline.translation.scaffold import extract_statement_response
from itpeval.adapter_paths import adapter_root
from itpeval.environments.toolchains import LAUNCHERS
from itpeval.runtime.checker import execute_checker
from itpeval.runtime.process import task_environment
from itpeval.staging import prepare_task_dir
from itpeval.validation import validate_statement_only, without_prover_comments

# Native file extensions, including the Lisp script expected by the ACL2 adapter.
EXTENSION = {
    "lean4": ".lean", "rocq": ".v", "isabelle": ".thy", "hol-light": ".ml", "hol4": ".sml",
    "acl2": ".lsp", "agda": ".agda", "metamath": ".mm", "mizar": ".miz", "pvs": ".pvs",
}
# Some native compilers accept a file containing just comments or imports.
DECLARATION = {
    "lean4": r"\b(?:theorem|lemma|example)\b|\bdef\s+[^:]+:\s*Prop\s*:=",
    "rocq": r"\b(?:Theorem|Lemma|Proposition|Corollary|Fact|Remark|Example)\b|\bDefinition\s+[^:]+:\s*Prop\s*:=",
    "isabelle": r"\b(?:lemma|theorem|corollary|proposition)\b",
    "hol-light": r"`[^`]+`",
    "agda": r"(?m)^\s*[^\s:]+\s*:\s*[^\s]",
    "mizar": r"(?i)\btheorem\b",
}


def add_commands(subparsers):
    command = subparsers.add_parser(
        "formalize", help="turn one English claim into a checked native statement",
        description="Choose a prover, then supply an English file, --text 'claim', or --check FILE.",
        epilog="Example: itpeval formalize metamath --text 'Every object is equal to itself.'",
    )
    targets = command.add_subparsers(dest="prover", required=True)
    for prover in sorted(EXTENSION):
        parser = targets.add_parser(prover, help=f"write or check a {PROVER_DISPLAY[prover]} statement")
        inputs = parser.add_mutually_exclusive_group(required=True)
        inputs.add_argument("file", nargs="?", type=Path, help="English text file")
        inputs.add_argument("--text", help="English claim to formalize")
        inputs.add_argument("--check", metavar="FILE", type=Path, help="check an existing statement without a model")
        parser.add_argument("--model", choices=[model["label"] for model in MODELS],
                            help="model for drafting (or set ITPEVAL_MODEL)")
        parser.add_argument("--output", type=Path, help="new native file (defaults to the input stem or 'statement')")
        parser.set_defaults(func=formalize)


def _draft(prover: str, claim: str, destination: Path, label: str) -> str:
    config = next((m for m in MODELS if m["label"] == label), None)
    if config is None:
        raise ValueError(f"unknown model {label!r}. See itpeval formalize {prover} --help")
    instructions = STATEMENT_TARGET_INSTRUCTIONS[prover]
    if prover == "pvs":
        instructions += " Use legal identifiers such as Reflexivity and reflexive_prop. CLAIM is a reserved word."
    system = (f"Formalize one mathematical claim from English in {PROVER_DISPLAY[prover]}. "
              "Use the mathematical definitions in the claim. Preserve its quantifiers, domains and assumptions. "
              f"Avoid replacing the conclusion with an undefined predicate bearing its name. {instructions} "
              f"Return just the native source for {destination.name}. Use a matching module or theory name "
              "where required. Include necessary imports and declarations.")
    try:
        response = translate(system_prompt=system, user_prompt=claim, model_cfg=config, max_tokens=8192,
                             temperature=None)
    except ImportError as exc:
        raise ValueError("install ITPEval with its evaluation extra to generate a draft") from exc
    except KeyError as exc:
        raise ValueError(f"set {exc.args[0]} for {label}, or choose --model") from exc
    except Exception as exc:
        raise ValueError(f"{label} could not generate a draft: {exc}") from exc
    source = extract_statement_response(prover, response).replace("\r\n", "\n").replace("\r", "\n")
    if not source.strip():
        raise ValueError(f"{label} returned an empty statement")
    return source if source.endswith("\n") else source + "\n"


def _check(prover: str, source: str, path: Path, prefix: Path) -> int:
    try:
        validate_statement_only(prover, source)
        pattern = DECLARATION.get(prover)
        if pattern and not re.search(pattern, without_prover_comments(source, prover)):
            raise ValueError(f"missing a {PROVER_DISPLAY[prover]} statement declaration")
    except ValueError as exc:
        print(f"Statement rejected: {exc}", file=sys.stderr)
        return 1
    with TemporaryDirectory(prefix="itpeval-statement-") as temporary:
        work = Path(temporary)
        if prover == "metamath":
            # The Metamath adapter only reads the database. Keep relative $[ ... $] includes usable.
            work, entry = path.parent, path.name
        elif prover == "pvs":
            entry = Path(path.name)
            (work / entry).write_text(source, encoding="utf-8")
        else:
            entry = prepare_task_dir(prover=prover, code=source, mode="raw", task_dir=work)
            if prover == "isabelle":
                entry = next(work.glob("*.thy")).relative_to(work)
                # Historical benchmark staging normalizes placeholders. Here the saved text is under review.
                (work / entry).write_text(source, encoding="utf-8")
            if prover in {"agda", "isabelle"} and path.parts[-len(entry.parts):] != entry.parts:
                print(f"The declaration requires the source path to end in {entry}. "
                      "Rename the file or edit the declaration.", file=sys.stderr)
                return 1
        env = task_environment()
        for key in ("ANTHROPIC_API_KEY", "OPENAI_API_KEY", "OPENROUTER_API_KEY", "GEMINI_API_KEY", "GROQ_API_KEY"):
            env.pop(key, None)
        env.update(ITPEVAL_OPERATION="statement", ITPEVAL_PREFIX=str(prefix), ITPEVAL_TASK_DIR=str(work),
                   ITPEVAL_PYTHON=sys.executable)
        if entry is not None:
            env["ITPEVAL_TASK_FILE"] = str(entry)
        result = execute_checker(adapter_root(prover) / "check.sh", work, env, timeout_s=PROVER_TIMEOUTS[prover])
    if result.outcome != "exited" or result.returncode:
        print(f"Native statement check failed ({result.outcome}, exit {result.returncode}).", file=sys.stderr)
        print((result.stdout + "\n" + result.stderr).strip()[-4000:], file=sys.stderr)
        if not (prefix / prover / "bin" / LAUNCHERS[prover]).is_file():
            print(f"Install the toolchain with: itpeval toolchains install {prover}", file=sys.stderr)
        return 1
    if prover == "acl2" and ":ITPEVAL-STATEMENT-CHECKED" not in result.stdout:
        print("ACL2 did not reach the end of the statement script.", file=sys.stderr)
        return 1
    if path.read_text(encoding="utf-8") != source:
        print(f"{path} changed during the check. Recheck the edited file.", file=sys.stderr)
        return 1
    print(f"Native statement check passed: {path}\nProof and correspondence to the English remain unverified.")
    return 0


def formalize(args):
    prover = args.prover
    if args.check and (args.output or args.model):
        raise ValueError("use --check with just the existing native file")
    input_path = args.check or args.file
    if input_path is not None:
        input_path = input_path.expanduser()
    source = input_path.read_text(encoding="utf-8") if input_path else args.text
    if args.check:
        path = input_path
    else:
        if not source.strip():
            raise ValueError("empty English input")
        base = input_path or Path("statement")
        path = args.output.expanduser() if args.output else base.with_suffix(EXTENSION[prover])
        if path.suffix != EXTENSION[prover]:
            raise ValueError(f"use a {EXTENSION[prover]} output file for {prover}")
        if path.exists() or path.is_symlink():
            recheck = shlex.join(["itpeval", "formalize", prover, "--check", str(path)])
            raise ValueError(f"{path} already exists. Recheck with {recheck} or choose a new --output")
        label = args.model or os.environ.get("ITPEVAL_MODEL") or "claude-sonnet-4-6"
        path.parent.mkdir(parents=True, exist_ok=True)
        source = _draft(prover, source, path, label)
        # Publish a complete file without replacing an editor's work or a concurrent generation.
        with NamedTemporaryFile(mode="w", encoding="utf-8", dir=path.parent) as staged:
            staged.write(source)
            staged.flush()
            os.link(staged.name, path)
        print(f"Draft saved: {path}", flush=True)
    status = _check(prover, source, path.resolve(), Path(args.prefix).expanduser().resolve())
    if status and not args.check:
        print(f"Edit the draft, then run {shlex.join(['itpeval', 'formalize', prover, '--check', str(path)])}",
              file=sys.stderr)
    return status
