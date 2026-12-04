from __future__ import annotations

import os
import platform
import subprocess
from pathlib import Path

from itpeval.core.records import digest

from .cache import inventory

PACKAGE = Path(__file__).resolve().parents[1]
LAUNCHERS = {
    "lean4": "lean", "rocq": "rocq", "agda": "agda", "isabelle": "isabelle",
    "hol4": "Holmake", "hol-light": "hollight-run", "acl2": "acl2",
    "metamath": "metamath", "mizar": "verifier", "pvs": "proveit",
}


def _query(command, prefix: Path, *, timeout_s=45) -> str:
    env = {k: os.environ[k] for k in ("PATH", "HOME", "USER", "LANG") if k in os.environ}
    env.update(ITPEVAL_PREFIX=str(prefix),
               LC_ALL="en_US.UTF-8" if platform.system() == "Darwin" else "C.UTF-8")
    try:
        result = subprocess.run(command, capture_output=True, encoding="utf-8", env=env, check=True,
                                stdin=subprocess.DEVNULL, timeout=timeout_s)
    except (OSError, subprocess.SubprocessError) as exc:
        detail = str(exc)
        if isinstance(exc, subprocess.CalledProcessError):
            detail = (exc.stderr or exc.stdout or detail).strip()
        raise ValueError(f"unable to identify installed toolchain with {command[0]}: {detail}") from exc
    return result.stdout.strip()


def _workflow_problem(prover: str, prefix: Path, *, timeout_s=20) -> str | None:
    """Check prerequisites that a successful compiler version query cannot show."""
    if prover == "rocq":
        ide = (prefix / "rocq/bin/rocq").resolve().with_name("coqidetop")
        if not ide.is_file() or not os.access(ide, os.X_OK):
            return (f"Rocq extraction and interaction require an executable {ide}; "
                    "install coqide-server matching your Rocq version and expose coqidetop beside the compiler")
    elif prover == "agda":
        help_text = _query([prefix / "agda/bin/agda", "--help"], prefix, timeout_s=timeout_s)
        if "--no-write-interfaces" not in help_text:
            return ("Agda strict checking and extraction require --no-write-interfaces; "
                    "install a supporting Agda build (the pinned profiles use 2.9.0)")
    return None


def resolved_inputs(prover: str, prefix: Path, *, external=False) -> dict[str, Path]:
    """Locate payloads behind the launchers produced by the packaged installers."""
    if prover not in LAUNCHERS:
        raise ValueError(f"unknown prover {prover!r}")
    root = prefix / prover
    binary = root / "bin" / LAUNCHERS[prover]
    if not binary.is_file() or not os.access(binary, os.X_OK):
        raise ValueError(f"missing {binary}; install {prover} into {prefix} first")
    roots = {"adapter": PACKAGE / "provers" / prover / "check.sh",
             "adapter_common": PACKAGE / "bin" / "common.sh", "launchers": root / "bin"}

    if prover == "lean4":
        dist = Path(_query([binary, "--print-prefix"], prefix))
        roots.update(compiler=dist / "bin", libraries=dist / "lib" / "lean")
    elif prover == "rocq":
        coqlib = Path(_query([binary, "compile", "-where"], prefix))
        roots.update(compiler=coqlib.parents[1] / "bin", libraries=coqlib)
        for name in ("coq-core", "rocq-runtime", "rocq-core", "coq-stdlib"):
            if (coqlib.parent / name).is_dir():
                roots[name] = coqlib.parent / name
    elif prover == "agda":
        # A release install has a wrapper around the downloaded executable.
        # A standalone upstream binary already participates via launchers.
        if (root / "dist/agda").is_file():
            roots["compiler"] = root / "dist/agda"
        roots["builtins"] = Path(_query([binary, "--print-agda-data-dir"], prefix)) / "lib"
    else:
        packages = {
            "isabelle": ("dist",),
            "hol4": ("src/HOL/bin", "src/HOL/sigobj", "polyml"),
            "hol-light": ("src", "opamroot/hol-light/lib", "opamroot/hol-light/bin"),
            "acl2": ("src/acl2-*/saved_acl2*", "src/acl2-*/books", "lisp", "sbcl"),
            "mizar": ("vendor/bin", "vendor/mizfiles"),
            "pvs": ("lib", "pvs", "proveit", "compat"),
            "metamath": (),
        }
        if (packages[prover] and not external
                and not any(root.glob(packages[prover][0]))):
            raise ValueError(f"cannot resolve {prover} runtime files under {root}; "
                             "supply explicit toolchain_inputs for an external installation")
        for pattern in packages[prover]:
            for path in sorted(root.glob(pattern)):
                roots[str(path.relative_to(root))] = path
    return roots


def build_info(prover: str, prefix: Path, roots: dict[str, Path], db, *, adapter=None) -> dict:
    hashes = {name: digest(inventory(path, db, native=True)) for name, path in sorted(roots.items())}
    version = (_query(["bash", PACKAGE / "provers" / prover / "version.sh"], prefix) if adapter is None
               else f"{adapter.prover} {adapter.version} (Python {platform.python_version()})")
    if not version:
        raise ValueError(f"{prover} returned an empty version")
    # The version labels alone can coincide across locally rebuilt binaries.
    return {"version": version, "runtime_roots": hashes, "platform": platform.system(),
            "architecture": platform.machine(), "libc": list(platform.libc_ver())}
