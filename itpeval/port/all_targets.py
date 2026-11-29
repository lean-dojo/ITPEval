"""Open an independent port for every target and optionally draft the main statement."""
from __future__ import annotations

import hashlib
from pathlib import Path

from itpeval.drafting.models import drafting_model
from itpeval.adapter_paths import default_prefix
from itpeval.languages import EXTENSION, PROVERS, SOURCE_SUFFIXES
from itpeval.statements import statement_error, write_draft

from . import ledger
from .api import init


def _statement(target, path, binding, text, config, prefix, max_tokens):
    destination = path.parent / ("Ported" + EXTENSION[target])
    with ledger.locked(path):
        record = ledger.load(path)
        previous = record.get("draft_source")
        if previous is None:
            if destination.exists() or destination.is_symlink():
                raise ValueError(f"{destination} already exists outside this draft run")
            record["draft_source"] = binding
            ledger.save(record, path)
        elif previous != binding:
            raise ValueError("the draft source changed. Choose a fresh --target for this revision")
        if destination.is_symlink():
            raise ValueError(f"expected a native file inside the target directory: {destination}")
        generated = not destination.exists()
        if generated:
            write_draft(target, text, destination, config, source_prover=record["source"]["prover"],
                        theorem=record["main"][0], max_tokens=max_tokens)
            record["draft_model"] = {"provider": config["provider"], "id": config["id"]}
            ledger.save(record, path)
    # An editor can fix a rejected draft. Always recheck the file and preserve those edits on resume.
    error = statement_error(target, destination, prefix)
    result = {"file": str(destination), "action": "generated" if generated else "rechecked",
              "model": record.get("draft_model"), "statement": "rejected" if error else "accepted"}
    if error:
        result["diagnostic"] = error
    return result


def port_all(*, source_prover: str, source_root: str, main: list[str], target_root: str | None = None,
             bundles: list[str] | None = None, draft: str | None = None, model: str | None = None,
             base_url: str | None = None, prefix: Path | None = None, max_tokens: int | None = None) -> dict:
    """Prepare nine working directories. An optional source file starts a statement draft in each."""
    source = Path(source_root).expanduser().resolve(strict=True)
    if source_prover not in PROVERS or not source.is_dir():
        raise ValueError("choose a bundled source prover and its project directory")
    if not main or any(not isinstance(name, str) or not name.strip() for name in main):
        raise ValueError("name the source theorem with --main")
    output = Path(target_root).expanduser().resolve() if target_root else source.with_name(source.name + "-ports")
    if max_tokens is not None and max_tokens < 1:
        raise ValueError("--max-tokens must be positive")
    if not draft and (base_url or model or max_tokens is not None):
        raise ValueError("supply --draft FILE to run a model")
    if draft:
        if len(main) != 1:
            raise ValueError("draft one named theorem at a time")
        file = (source / draft).resolve(strict=True)
        if not file.is_relative_to(source) or not file.name.endswith(SOURCE_SUFFIXES[source_prover]):
            raise ValueError("the draft input must be a native file inside the source project")
        text = file.read_text(encoding="utf-8")
        if not text.strip():
            raise ValueError("empty source file")
        binding = {"file": file.relative_to(source).as_posix(), "sha256": hashlib.sha256(text.encode()).hexdigest(),
                   "theorem": main[0]}
        config = drafting_model(model, base_url)
        if prefix is None:
            prefix = default_prefix()
    results = {}
    for target in PROVERS:
        if target == source_prover:
            continue
        folder = output / target
        try:
            if folder.resolve() != folder or folder == source or source.is_relative_to(folder):
                raise ValueError(f"target workspace overlaps the source or resolves elsewhere: {folder}")
            path = folder / "port.json"
            if path.is_symlink():
                raise ValueError(f"expected the ledger inside its own workspace: {path}")
            row = init(source_prover=source_prover, source_root=str(source), target_prover=target,
                       target_root=str(folder), main=main, bundles=bundles, resume=True)
            results[target] = {"ledger": row["ledger"], "status": "ready"}
            if draft:
                results[target].update(_statement(target, path, binding, text, config, prefix, max_tokens))
        except (OSError, ValueError) as exc:
            results[target] = {"ledger": str(folder / "port.json"), "status": "failed", "error": str(exc)}
    return {"source_prover": source_prover, "targets": results,
            "ok": all(row["status"] == "ready" and row.get("statement") != "rejected" for row in results.values())}
