"""Launch the bundled LakeFleet compiler workers for stable Lean 4.36.

The standalone Lean implementation is maintained at https://github.com/Robertboy18/lev.
"""
from __future__ import annotations

import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

from itpeval.runtime.fleet import allocation

PIN = "leanprover/lean4:v4.36.0"
VENDOR = Path(__file__).with_name("lakefleet")


def toolchain(project, root, prefix):
    pin = project / "lean-toolchain"
    if not pin.is_file() or pin.read_text().strip() != PIN:
        raise ValueError(f"expected {project}/lean-toolchain to pin {PIN}")
    if root is None:
        candidates = [Path(prefix) / "lean4/bin/lean", shutil.which("lean")]
        for launcher in candidates:
            if not launcher or not os.access(launcher, os.X_OK):
                continue
            found = subprocess.run([launcher, "--print-prefix"], capture_output=True, text=True, cwd=project)
            if found.returncode == 0 and found.stdout.strip():
                candidate = Path(found.stdout.strip())
                if _stable(candidate):
                    return candidate.resolve()
        raise ValueError(f"install {PIN} or pass its directory with --toolchain")
    if not _stable(root):
        raise ValueError(f"--toolchain must contain the stable {PIN} distribution")
    return root.resolve()


def _stable(root):
    binary = root / "bin/lean"
    if not os.access(binary, os.X_OK):
        return False
    version = subprocess.run([binary, "--version"], capture_output=True, text=True)
    return version.returncode == 0 and version.stdout.startswith("Lean (version 4.36.0,")


def lean_build(args):
    import fcntl
    _, hosts, jobs, threads = allocation(args)
    project = args.project.resolve(strict=True)
    root = toolchain(project, args.toolchain, args.prefix)
    lake = project / ".lake"
    lake.mkdir(exist_ok=True)
    targets = args.targets[1:] if args.targets[:1] == ["--"] else args.targets
    # Lev uses this same workspace lock. Either launcher can safely own the build.
    with (lake / "lev-lakefleet.lock").open("a") as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError as exc:
            raise ValueError(f"another LakeFleet build is using {project}") from exc
        with tempfile.TemporaryDirectory(prefix="itpeval-fleet-", dir=lake) as name:
            session = Path(name)
            worker = session / "fleet.py"
            shutil.copyfile(VENDOR / "fleet.py", worker)
            worker.chmod(0o700)
            for exe in ("lean", "leanir"):
                (session / exe).symlink_to(worker.name)
            driver = "Pipeline.lean" if args.pipeline_imports else "Build.lean"
            shutil.copyfile(VENDOR / driver, session / "Build.lean")
            env = {k: v for k, v in os.environ.items() if not k.startswith("LEV_FLEET_")}
            env.update(LEV_FLEET_TRACE=str(int(args.trace)), LEV_FLEET_QUIET="0", LEV_FLEET_TIMEOUT="0")
            command = ["srun", "--exact", "--kill-on-bad-exit=1", "--cpu-bind=cores", "--export=ALL",
                       "--ntasks-per-node=1", f"--nodes={len(hosts)}", f"--ntasks={len(hosts)}",
                       "--nodelist", ",".join(hosts), f"--cpus-per-task={jobs * threads}",
                       sys.executable, "-I", str(worker), str(root), str(jobs), str(threads), *targets]
            code = subprocess.run(command, env=env, cwd=project).returncode
            return 128 - code if code < 0 else code
