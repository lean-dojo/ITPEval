"""Run Rocq's generated GNU Make graph with compiler recipes on allocated CPU nodes."""
from __future__ import annotations

import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
import tempfile
import time
from contextlib import contextmanager


@contextmanager
def compiler_slot(session, hosts, jobs):
    """Reserve a local slot until srun returns. A terminated recipe releases its file lock."""
    import fcntl

    capacity = len(hosts) * jobs
    with (session / "cursor").open("r+") as cursor:
        while True:
            fcntl.flock(cursor, fcntl.LOCK_EX)
            try:
                cursor.seek(0)
                start = int(cursor.read() or "0")
                for offset in range(capacity):
                    slot = (start + offset) % capacity
                    lease = (session / str(slot)).open("a")
                    try:
                        fcntl.flock(lease, fcntl.LOCK_EX | fcntl.LOCK_NB)
                    except BlockingIOError:
                        lease.close()
                        continue
                    cursor.seek(0)
                    cursor.truncate()
                    cursor.write(str((slot + 1) % capacity))
                    cursor.flush()
                    break
                else:
                    lease = None
            finally:
                fcntl.flock(cursor, fcntl.LOCK_UN)
            if lease is not None:
                with lease:
                    yield hosts[slot % len(hosts)]
                return
            time.sleep(0.05)


def recipe(session, argv):
    config = json.loads((session / "config.json").read_bytes())
    command = [config["rocq"], *argv]
    if argv[:1] not in (["compile"], ["c"]):
        os.execv(command[0], command)
    with compiler_slot(session, config["hosts"], config["jobs"]) as host:
        if config["trace"]:
            print(f"rocq-build [{host}] {shlex.join(argv)}", file=sys.stderr, flush=True)
        step = ["srun", "--exact", "--exclusive", "--mem=0", "--export=ALL", "--nodes=1",
                "--ntasks=1", "--ntasks-per-node=1", f"--cpus-per-task={config['cpus']}", "--nodelist", host, "--chdir", os.getcwd()]
        code = subprocess.run(step + command).returncode
        return 128 - code if code < 0 else code


def project_makefile(project, requested, rocq, env):
    if requested is not None:
        path = project / requested
        if not path.is_file():
            raise ValueError(f"missing Rocq-generated makefile: {path}")
        return path
    for name in ("RocqMakefile", "CoqMakefile"):
        if (project / name).is_file():
            return project / name
    for name, output in (("_RocqProject", "RocqMakefile"), ("_CoqProject", "CoqMakefile")):
        if (project / name).is_file():
            path = project / output
            result = subprocess.run([rocq, "makefile", "-f", name, "-o", output], cwd=project, env=env)
            if result.returncode:
                path.unlink(missing_ok=True)
                raise ValueError(f"rocq makefile failed for {name} (exit {result.returncode})")
            return path
    raise ValueError("expected _RocqProject or _CoqProject, or pass --makefile with a Rocq-generated makefile")


def rocq_build(args):
    import fcntl
    from itpeval.runtime.fleet import allocation

    _, hosts, slots, cpus = allocation(args)
    project = args.project.resolve(strict=True)
    if any(not target.endswith(".vo") or target.startswith("-") or "=" in target for target in args.targets):
        raise ValueError("build targets must be .vo files relative to the project")
    installed = Path(args.prefix).resolve() / "rocq/bin/rocq"
    rocq = str(installed) if os.access(installed, os.X_OK) else shutil.which("rocq")
    if not rocq:
        raise ValueError("install Rocq or select its ITPEval --prefix")
    env = dict(os.environ, PATH=str(Path(rocq).parent) + os.pathsep + os.environ.get("PATH", ""))
    # The workspace and .vo files are shared. The make process and all of its
    # recipe launchers live on the coordinator, so their slot locks are local.
    with (project / ".itpeval-rocq.lock").open("a") as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError as exc:
            raise ValueError(f"another Rocq fleet build is using {project}") from exc
        makefile = project_makefile(project, args.makefile, rocq, env)
        with tempfile.TemporaryDirectory(prefix="itpeval-rocq-", dir="/tmp") as temporary:
            session = Path(temporary)
            (session / "config.json").write_text(json.dumps(dict(rocq=rocq, hosts=hosts, jobs=slots, cpus=cpus, trace=args.trace)))
            (session / "cursor").touch()
            launcher = session / "rocq"
            launcher.write_text("#!/bin/sh\nexec " + shlex.join([sys.executable, "-I", __file__, temporary]) + ' "$@"\n')
            launcher.chmod(0o700)
            command = ["make", "-f", str(makefile.relative_to(project) if makefile.is_relative_to(project) else makefile),
                       "-j", str(len(hosts) * slots), f"ROCQ={launcher}", f"COQC={launcher} compile",
                       *args.targets]
            code = subprocess.run(command, cwd=project, env=env).returncode
            return 128 - code if code < 0 else code


if __name__ == "__main__":
    sys.exit(recipe(Path(sys.argv[1]), sys.argv[2:]))
