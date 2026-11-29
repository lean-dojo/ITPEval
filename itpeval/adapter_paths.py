"""Locate native shell adapters for the CLI and run_itp's file-checking interface."""
from __future__ import annotations

import os
import re
from pathlib import Path

BUILTIN = Path(__file__).resolve().parent / "provers"
PROVER_ID = re.compile(r"[a-z0-9][a-z0-9-]*")


def external_root() -> Path | None:
    directory = os.environ.get("ITPEVAL_ADAPTER_DIR")
    return Path(directory).expanduser().resolve() if directory else None


def adapter_root(prover: str) -> Path:
    """Prefer the bundled adapter, then look for a checker in the configured directory."""
    if not PROVER_ID.fullmatch(prover):
        raise ValueError(f"invalid prover ID: {prover!r}")
    builtin = BUILTIN / prover
    extra = external_root()
    if not builtin.exists() and extra and (extra / prover / "check.sh").is_file():
        return extra / prover
    return builtin


def default_prefix() -> Path:
    root = BUILTIN.parent
    env_prefix = os.environ.get("ITPEVAL_PREFIX")
    if env_prefix:
        return Path(env_prefix).expanduser().resolve()
    if str(root).startswith("/efs/"):
        return Path("/tmp/itpeval-toolchains").resolve()
    installed = Path(os.environ.get("XDG_DATA_HOME", Path.home() / ".local/share")) / "itpeval/toolchains"
    # A versioned deployment can atomically select a qualified toolchain set.
    current = installed / "current"
    if current.is_dir():
        return current.resolve()
    if (root.parent / "pyproject.toml").is_file():
        return (root / "_toolchains").resolve()
    return installed
