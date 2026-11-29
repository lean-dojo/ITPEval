"""Generate and check a standalone statement in the target prover's native format."""
from __future__ import annotations

import os
import re
import sys
from pathlib import Path
from tempfile import NamedTemporaryFile, TemporaryDirectory

from eval.pipeline.config import PROVER_DISPLAY, PROVER_TIMEOUTS, STATEMENT_TARGET_INSTRUCTIONS
from eval.pipeline.translate import translate
from eval.pipeline.translation.prompt import build_prompt
from eval.pipeline.translation.scaffold import extract_statement_response
from itpeval.adapter_paths import adapter_root
from itpeval.environments.toolchains import LAUNCHERS
from itpeval.runtime.checker import execute_checker
from itpeval.runtime.process import task_environment
from itpeval.staging import prepare_task_dir
from itpeval.validation import validate_statement_only, without_prover_comments


def write_draft(prover: str, claim: str, destination: Path, config: dict, *,
                source_prover: str | None = None, theorem: str | None = None,
                max_tokens: int | None = None) -> None:
    if max_tokens is None:
        max_tokens = 1024 if config["provider"] == "local" else 8192
    if max_tokens < 1:
        raise ValueError("--max-tokens must be positive")
    if not claim.strip():
        raise ValueError("empty source statement")
    if destination.exists() or destination.is_symlink():
        raise FileExistsError(f"{destination} already exists. Use --check or choose a fresh output")
    label = config["label"]
    if source_prover:
        if source_prover == prover:
            raise ValueError("source and target provers must differ")
        system, claim = build_prompt(title=theorem or destination.stem, src_prover=source_prover,
                                     tgt_prover=prover, source_content=claim, mode="stmts")
    else:
        system = (f"Formalize one mathematical claim from English in {PROVER_DISPLAY[prover]}. "
                  + STATEMENT_TARGET_INSTRUCTIONS[prover])
    system += (f" Return native source for {destination.name}. Match its module name where required. "
               "Include the necessary imports. Preserve the definitions, domains, quantifiers and assumptions.")
    if prover == "pvs":
        system += " CLAIM is reserved in PVS. Use identifiers such as Reflexivity and reflexive_prop."
    try:
        response = translate(system_prompt=system, user_prompt=claim, model_cfg=config, max_tokens=max_tokens,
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
    destination.parent.mkdir(parents=True, exist_ok=True)
    # Two sessions may finish the same target at once. Publish only a complete, new file.
    with NamedTemporaryFile(mode="w", encoding="utf-8", dir=destination.parent) as staged:
        staged.write(source if source.endswith("\n") else source + "\n")
        staged.flush()
        os.link(staged.name, destination)


# Some native compilers accept a file containing just comments or imports.
DECLARATION = {
    "lean4": r"\b(?:theorem|lemma|example)\b|\bdef\s+[^:]+:\s*Prop\s*:=",
    "rocq": r"\b(?:Theorem|Lemma|Proposition|Corollary|Fact|Remark|Example)\b|\bDefinition\s+[^:]+:\s*Prop\s*:=",
    "isabelle": r"\b(?:lemma|theorem|corollary|proposition)\b",
    "hol-light": r"`[^`]+`",
    "agda": r"(?m)^\s*[^\s:]+\s*:\s*[^\s]",
    "mizar": r"(?i)\btheorem\b",
}


def statement_error(prover: str, path: Path, prefix: Path) -> str | None:
    """Return the native diagnostic for the saved draft, or None when the checker accepts it."""
    path = path.resolve()
    source = path.read_text(encoding="utf-8")
    try:
        validate_statement_only(prover, source)
        pattern = DECLARATION.get(prover)
        if pattern and not re.search(pattern, without_prover_comments(source, prover)):
            raise ValueError(f"missing a {PROVER_DISPLAY[prover]} statement declaration")
    except ValueError as exc:
        return f"Statement rejected: {exc}"
    with TemporaryDirectory(prefix="itpeval-statement-") as temporary:
        work = Path(temporary)
        if prover == "metamath":
            # The Metamath adapter only reads the database. Keep relative $[ ... $] includes usable.
            work, entry = path.parent, path.name
        elif prover == "pvs":
            entry = Path(path.name)
            (work / entry).write_text(source, encoding="utf-8")
        else:
            entry = prepare_task_dir(prover=prover, code=source, mode="raw", task_dir=work,
                                     normalize_placeholders=False)
            if prover in {"agda", "isabelle"} and path.parts[-len(entry.parts):] != entry.parts:
                return f"The declaration requires the filename {entry}. Rename the file or edit the declaration."
        env = task_environment()
        for key in ("ANTHROPIC_API_KEY", "OPENAI_API_KEY", "OPENROUTER_API_KEY", "GEMINI_API_KEY", "GROQ_API_KEY", "ITPEVAL_API_KEY"):
            env.pop(key, None)
        env.update(ITPEVAL_OPERATION="statement", ITPEVAL_PREFIX=str(prefix), ITPEVAL_TASK_DIR=str(work),
                   ITPEVAL_PYTHON=sys.executable)
        if entry is not None:
            env["ITPEVAL_TASK_FILE"] = str(entry)
        result = execute_checker(adapter_root(prover) / "check.sh", work, env, timeout_s=PROVER_TIMEOUTS[prover])
    if result.outcome != "exited" or result.returncode:
        diagnostic = (result.stdout + "\n" + result.stderr).strip()[-4000:]
        if not (prefix / prover / "bin" / LAUNCHERS[prover]).is_file():
            diagnostic += f"\nInstall the toolchain with itpeval toolchains install {prover}"
        return f"Native statement check failed ({result.outcome}, exit {result.returncode}).\n{diagnostic}"
    if path.read_text(encoding="utf-8") != source:
        return f"{path} changed during the check. Recheck the edited file."
    return None
