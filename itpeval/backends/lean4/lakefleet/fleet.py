#!/usr/bin/env python3
"""Persistent Slurm compiler workers. One Lake process owns the build graph."""
from contextlib import ExitStack
import hashlib
from functools import lru_cache
import json
from multiprocessing.connection import Client, Listener
import os
from pathlib import Path
import queue
import signal
import uuid
import secrets
import socket
import subprocess
import sys
import tempfile
import threading
import time

SESSION = Path(__file__).resolve().parent
CHUNK = 65536


EVENT_LOCK = threading.Lock()


def emit(kind, action_id=None, **fields):
    path = os.environ.get("LEV_FLEET_EVENTS")
    if not path:
        return
    with EVENT_LOCK:
        event = dict(schema_version=1, event_type=kind, action_id=action_id,
                     attempt_id=SESSION.name, generation_id=os.environ.get("LEV_FLEET_GENERATION"),
                     run_id=os.environ.get("LEV_FLEET_RUN_ID", SESSION.name),
                     clock_domain=socket.gethostname(), monotonic_ns=time.monotonic_ns(),
                     wall_time_ns=time.time_ns(), **fields)
        with open(path, "a") as sink:
            sink.write(json.dumps(event, separators=(",", ":")) + "\n")


def finish_events(path, code):
    # srun has reaped every rank in this step. The launcher can now account for
    # orphan requests without racing live routers, even after SIGKILL.
    os.environ["LEV_FLEET_EVENTS"] = path
    open_actions = set()
    with open(path) as src:
        for line in src:
            event = json.loads(line)
            if event["attempt_id"] != SESSION.name:
                continue
            if event["event_type"] == "enqueue":
                open_actions.add(event["action_id"])
            elif event["event_type"] == "terminal":
                open_actions.remove(event["action_id"])
    for action in sorted(open_actions):
        emit("terminal", action, status_reason="step_interrupted", exit_code=None)
    emit("step_end", exit_code=code, interrupted_actions=len(open_actions))
    if code == 0 and open_actions:
        raise RuntimeError("successful Slurm step has unfinished actions")


def file_digest(path):
    h = hashlib.sha256()
    with open(path, "rb") as src:
        for chunk in iter(lambda: src.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def snapshot(extra):
    root = Path.cwd()
    packages = root / "lake-manifest.json"
    roots = [root]
    if packages.is_file():
        manifest = json.loads(packages.read_bytes())
        base = root / manifest.get("packagesDir", ".lake/packages")
        for dep in manifest.get("packages", []):
            if dep.get("type") == "git":
                roots.append(base / dep["name"])
            elif dep.get("type") == "path":
                roots.append(root / dep["dir"])
            else:
                raise ValueError("unsupported guarded package " + dep["name"])
    paths = {Path(p).absolute() for p in extra}
    for repo in roots:
        top = subprocess.check_output(["git", "rev-parse", "--show-toplevel"], cwd=repo)
        if Path(os.fsdecode(top.rstrip(b"\n"))).resolve() != repo.resolve():
            raise ValueError(f"expected a Git checkout rooted at {repo}")
        listing = subprocess.check_output(["git", "ls-files", "-z", "--cached", "--others",
                                           "--exclude-standard", "--", ".", ":(exclude).lake"],
                                          cwd=repo)
        paths.update(repo / os.fsdecode(p) for p in listing.split(b"\0") if p)
    h = hashlib.sha256()
    for path in sorted(paths):
        # ctime detects an edit followed by reversion even if bytes and mtime match.
        st = path.stat()
        link = os.readlink(path) if path.is_symlink() else None
        entry = [str(path), link, st.st_mode, st.st_ctime_ns, file_digest(path)]
        h.update(json.dumps(entry).encode() + b"\n")
    return h.hexdigest()


def file_version(path):
    st = os.stat(path)
    return (st.st_ino, st.st_size, st.st_mtime_ns)


def input_versions(tool, args, setup):
    paths = set()
    def collect(value):
        if isinstance(value, str):
            paths.add(value)
        elif isinstance(value, list):
            for part in value:
                collect(part)
    for arts in setup.get("importArts", {}).values():
        collect(arts)
    if tool == "leanir":
        # leanir loads its own just-elaborated module via LEAN_PATH. Lake's
        # importArts lists its imports, but omits the target module itself.
        olean = Path(args[1]).with_suffix(".olean")
        for suffix in ("", ".server", ".private"):
            path = str(olean) + suffix
            if os.path.isfile(path):
                paths.add(path)
    return {path: file_version(path) for path in paths}


def refresh_directories(directories):
    # A forced attribute refresh of the parent invalidates cached negative
    # lookups after another NFS client publishes a directory entry.
    ordered = sorted(directories, key=lambda path: len(path.parts))
    for offset in range(0, len(ordered), 64):
        try:
            subprocess.run(["stat", "--cached=never", "--", *ordered[offset:offset + 64]],
                           stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        except FileNotFoundError:
            return  # Normal lookup retries still use the original visibility deadline.


def wait_for_inputs(versions, cwd):
    # Close-to-open consistency alone does not invalidate an earlier failed
    # lookup on all NFS clients. Wait for the coordinator's exact versions.
    remaining = list(versions)
    deadline = time.monotonic() + 90
    delay = 0.05
    while remaining:
        stale = []
        for path in remaining:
            try:
                if file_version(os.path.join(cwd, path)) == tuple(versions[path]):
                    continue
            except FileNotFoundError:
                pass
            stale.append(path)
        if not stale:
            return
        if time.monotonic() >= deadline:
            raise RuntimeError(f"{socket.gethostname()} cannot see current build input {stale[0]}")
        # Ask Linux to refresh directory attributes, including ancestors that
        # the client may have cached before the build directories existed.
        parents = {p for path in stale for p in Path(os.path.join(cwd, path)).parents}
        refresh_directories(parents)
        time.sleep(delay)
        delay = min(delay * 2, 1)
        remaining = stale


def fingerprint(value):
    return hashlib.sha256(os.fsencode(value)).hexdigest()


def source_stamp(path):
    st = os.stat(path)
    return (st.st_ino, st.st_size, st.st_mtime_ns, st.st_ctime_ns, file_digest(path))


def validate_bundle(bundle, stages, required):
    # Validate every staged file before exposing the first destination to Lake.
    outputs_seen, files = set(), []
    directories = list(stages.items())
    for index, name, size, sha in bundle:
        if not (0 <= index < len(directories) and name and Path(name).name == name
                and name not in (".", "..") and (index, name) not in outputs_seen):
            raise ValueError("invalid or duplicate staged output")
        outputs_seen.add((index, name))
        dest, stage = directories[index]
        source = stage / name
        if (source.is_symlink() or not source.is_file() or source.stat().st_size != size
                or file_digest(source) != sha):
            raise ValueError("invalid staged output " + name)
        files.append((source, dest / name))
    if not set(required).issubset(outputs_seen):
        raise ValueError("compiler did not produce all requested outputs")
    allowed = set(required)
    for index, name in required:
        if name.endswith(".olean"):
            allowed.update((index, name + ext) for ext in (".server", ".private"))
            allowed.update((index, Path(name).with_suffix(ext).name) for ext in (".ir", ".ir.sig"))
        elif name.endswith(".ir"):
            allowed.add((index, name + ".sig"))
    if outputs_seen - allowed:
        raise ValueError("unexpected compiler output in private staging")
    return files


def submit(tool, args):
    # Preserve Slurm's node-local environment. Only Lake's per-action changes
    # are forwarded. The baseline holds hashes, never environment values.
    local = Path(os.environ["LEV_FLEET_LOCAL"])
    baseline = json.loads((local / "environment").read_bytes())
    changes = {k: v for k, v in os.environ.items() if baseline.get(k) != fingerprint(v)}
    removed = list(baseline.keys() - os.environ.keys())
    # Lake probes final filenames before spawning the compiler. On NFS that
    # negative lookup can outlive a remote write. Publish by coordinator-side
    # rename before returning success to Lake. Stage on each destination mount.
    if tool == "leanir":
        outputs = [1, 2]
    else:
        outputs = [i + 1 for i, arg in enumerate(args[:-1]) if arg in ("-o", "-i", "-c", "-b")]
    # The old Lake trace refers to the previous materialization. Fence it before
    # the first rename so a crash followed by source reversion forces a rebuild.
    trace = None
    if tool == "leanir":
        trace = Path(args[1] + ".trace")
    elif "-o" in args:
        trace = Path(args[args.index("-o") + 1]).with_suffix(".trace")
    setup = setup_index(tool, args)
    versions = {}
    module = None
    configuration = {}
    setup_bytes = b""
    sources = {arg: source_stamp(arg) for arg in args if tool == "lean" and arg.endswith(".lean") and os.path.isfile(arg)}
    if setup is not None:
        with open(args[setup], "rb") as source:
            setup_bytes = source.read()
            configuration = json.loads(setup_bytes)
            module = configuration.get("name")
            versions = input_versions(tool, args, configuration)
    versions.update({path: file_version(path) for path in sources})

    with ExitStack() as cleanup:
        stages = {}
        required = []
        for i in outputs:
            dest = Path(args[i]).absolute()
            if dest.parent not in stages:
                # A killed compiler proxy cannot run its Python cleanup.
                # Keep same-mount staging inside the step owner's session.
                parent = SESSION if dest.parent.stat().st_dev == SESSION.stat().st_dev else dest.parent
                tmp = cleanup.enter_context(tempfile.TemporaryDirectory(prefix=".fleet-", dir=parent))
                stages[dest.parent] = Path(tmp)
            stage_index = list(stages).index(dest.parent)
            required.append((stage_index, dest.name))
            if tool == "leanir" and i == 1:
                required.append((stage_index, dest.name + ".sig"))
            elif tool == "lean" and args[i - 1] == "-o" and configuration.get("isModule"):
                required.extend((stage_index, dest.name + ext) for ext in (".server", ".private"))
                if "-c" in args:
                    required.extend((stage_index, dest.with_suffix(ext).name) for ext in (".ir", ".ir.sig"))
            args[i] = str(stages[dest.parent] / dest.name)
        request = json.dumps([tool, args, os.getcwd(), changes, removed,
                              [str(stage) for stage in stages.values()], versions,
                              {p: stamp[-1] for p, stamp in sources.items()}, module]).encode()
        client = cleanup.enter_context(Client(str(local / "submit"), family="AF_UNIX"))
        client.send_bytes(request)
        # The coordinator just wrote this file. A remote NFS client can
        # retain a negative lookup for the file or its parent directory.
        for offset in range(0, len(setup_bytes), CHUNK):
            client.send_bytes(setup_bytes[offset:offset + CHUNK])
        client.send_bytes(b"")
        while True:
            frame = client.recv_bytes(CHUNK + 1)
            if frame.startswith(b"x"):
                return int(frame[1:])
            if frame.startswith(b"p"):
                bundle = json.loads(frame[1:])
                try:
                    files = validate_bundle(bundle, stages, required)
                    if any(source_stamp(path) != stamp for path, stamp in sources.items()):
                        raise ValueError("source changed during compilation")
                    if any(file_version(path) != version for path, version in versions.items()):
                        raise ValueError("compiler inputs changed during compilation")
                    if setup is not None and Path(args[setup]).read_bytes() != setup_bytes:
                        raise ValueError("setup changed during compilation")
                    if trace is not None:
                        trace.unlink(missing_ok=True)
                    for source, dest in files:
                        os.replace(source, dest)
                except (ValueError, OSError) as exc:
                    print(f"Lakefleet: publication rejected: {exc}", file=sys.stderr, flush=True)
                    client.send_bytes(b"rejected")
                else:
                    client.send_bytes(b"published")
            else:
                stream = sys.stdout.buffer if frame.startswith(b"o") else sys.stderr.buffer
                stream.write(frame[1:])


def setup_index(tool, args):
    if tool == "leanir":
        return 0
    if "--setup" in args:
        return len(args) - args[::-1].index("--setup")
    return None


def compiler(argv, cwd, env, out, err, timeout):
    # wait4 attributes usage to this action even with concurrent compiler lanes.
    with subprocess.Popen(argv, cwd=cwd, env=env, stdin=subprocess.DEVNULL, stdout=out,
                          stderr=err, start_new_session=True) as child:
        deadline = time.monotonic() + timeout if timeout else None
        timed_out = False
        while True:
            pid, status, usage = os.wait4(child.pid, os.WNOHANG if deadline else 0)
            if pid:
                break
            left = deadline - time.monotonic()
            if left <= 0:
                os.killpg(child.pid, signal.SIGKILL)
                timed_out = True
                deadline = None
            else:
                time.sleep(min(left, 0.05))
        child.returncode = os.waitstatus_to_exitcode(status)
    return (124 if timed_out else child.returncode), timed_out, usage


def compile_action(peer, toolchain, threads, node, request):
    tool, args, cwd, changes, removed, stages, versions, sources, _ = json.loads(request)
    if tool not in ("lean", "leanir"):
        raise ValueError("unknown Lake compiler " + tool)
    env = os.environ.copy()
    env.update(changes)
    for name in removed:
        env.pop(name, None)
    env["LEAN_NUM_THREADS"] = str(threads)
    if os.environ["LEV_FLEET_TRACE"] == "1":
        print("lakefleet [{}] {} {}".format(node, tool, json.dumps(args)), file=sys.stderr, flush=True)
    # Preserve Lake's two byte streams, with bounded memory for large diagnostics.
    with tempfile.TemporaryDirectory() as scratch, tempfile.TemporaryFile() as out, tempfile.TemporaryFile() as err:
        setup = Path(scratch) / "setup.json"
        with setup.open("wb") as destination:
            for chunk in iter(lambda: peer.recv_bytes(CHUNK), b""):
                destination.write(chunk)
        index = setup_index(tool, args)
        if index is not None:
            args[index] = str(setup)
        wait_for_inputs(versions, cwd)
        if any(file_digest(os.path.join(cwd, path)) != sha for path, sha in sources.items()):
            raise ValueError("worker sees incompatible source bytes")
        timeout = int(os.environ["LEV_FLEET_TIMEOUT"]) or None
        peer.send_bytes(b"s")
        code, timed_out, usage = compiler([str(toolchain / "bin" / tool), *args], cwd, env, out, err, timeout)
        if timed_out:
            err.write(f"Lakefleet: {tool} on {node} exceeded {timeout}s\n".encode())
        reason = ("timeout" if timed_out else "signal" if code < 0 else
                  "compiler_failure" if code else "success")
        peer.send_bytes(b"r" + json.dumps(dict(cpu_seconds=usage.ru_utime + usage.ru_stime,
                        peak_rss_bytes=usage.ru_maxrss * 1024, status_reason=reason,
                        exit_code=code)).encode())
        for prefix, stream in [(b"o", out), (b"e", err)]:
            stream.seek(0)
            for chunk in iter(lambda: stream.read(CHUNK), b""):
                peer.send_bytes(prefix + chunk)
    if code == 0:
        bundle = []
        for i, stage in enumerate(stages):
            for name in sorted(os.listdir(stage)):
                path = Path(stage) / name
                bundle.append([i, name, path.stat().st_size, file_digest(path)])
        peer.send_bytes(b"p" + json.dumps(bundle).encode())
    peer.send_bytes(b"x" + str(code if code >= 0 else 128 - code).encode())


def connect_worker(endpoint):
    address, family, key = endpoint
    if family == "AF_INET":
        address = tuple(address)
    return Client(address, family=family, authkey=bytes.fromhex(key))


@lru_cache(maxsize=1)
def placement():
    cpus = sorted(os.sched_getaffinity(0))
    physical = set()
    for cpu in cpus:
        topology = Path(f"/sys/devices/system/cpu/cpu{cpu}/topology")
        try:
            physical.add(((topology / "physical_package_id").read_text().strip(),
                          (topology / "core_id").read_text().strip()))
        except OSError:
            physical = None
            break
    return {"worker_id": socket.gethostname(), "logical_cpu_affinity": cpus,
            "physical_cores_in_affinity": len(physical) if physical is not None else None}


def worker(endpoint, toolchain, threads):
    node = socket.gethostname()
    count = 0
    with connect_worker(endpoint) as peer:
        peer.send_bytes(json.dumps(placement()).encode())
        while True:
            request = peer.recv_bytes()
            if not request:
                return count
            compile_action(peer, toolchain, threads, node, request)
            count += 1


def route(peer, pending):
    with peer:
        host = json.loads(peer.recv_bytes(CHUNK))
        node = host["worker_id"]
        emit("worker_registered", **host)
        while True:
            item = pending.get()
            if item is None:
                peer.send_bytes(b"")
                return
            action, client = item
            with client:
                request = client.recv_bytes()
                data = json.loads(request)
                setup_bytes = diagnostic_bytes = 0
                # This identifies the inputs visible from this checkout, without exposing
                # environment values. It is an observation, never a cross-build cache key.
                observation = None
                if os.environ.get("LEV_FLEET_EVENTS"):
                    observation = hashlib.sha256(json.dumps([data[0], data[-1], data[6], data[7]],
                                                            sort_keys=True).encode())
                emit("dispatch", action, worker_id=node, action_kind=data[0], module=data[-1],
                     cache_decision="execute", cache_reason="compiler requested by Lake")
                peer.send_bytes(request)
                for chunk in iter(lambda: client.recv_bytes(CHUNK), b""):
                    setup_bytes += len(chunk)
                    if observation is not None:
                        observation.update(chunk)
                    peer.send_bytes(chunk)
                peer.send_bytes(b"")
                while True:
                    frame = peer.recv_bytes(CHUNK + 1)
                    if frame == b"s":
                        emit("worker_start", action, worker_id=node,
                             input_observation_sha256=observation.hexdigest() if observation is not None else None)
                    elif frame.startswith(b"r"):
                        result = json.loads(frame[1:])
                        emit("process_exit", action, **result)
                    elif frame.startswith(b"p"):
                        bundle = json.loads(frame[1:])
                        output_digest = hashlib.sha256(frame[1:]).hexdigest()
                        emit("staged", action, bytes_written=sum(x[2] for x in bundle),
                             output_manifest_digest=output_digest)
                        client.send_bytes(frame)
                        ack = client.recv_bytes(32)
                        if ack == b"published":
                            emit("published", action, output_manifest_digest=output_digest)
                        elif ack == b"rejected":
                            result.update(exit_code=74, status_reason="publication_rejected")
                        else:
                            raise ValueError("missing coordinator publication acknowledgement")
                    else:
                        if frame.startswith(b"x") and result["status_reason"] == "publication_rejected":
                            frame = b"x74"
                        if frame[:1] in (b"o", b"e"):
                            diagnostic_bytes += len(frame) - 1
                        client.send_bytes(frame)
                        if frame.startswith(b"x"):
                            emit("terminal", action, request_bytes=len(request), setup_bytes=setup_bytes,
                                 diagnostic_bytes=diagnostic_bytes, **result)
                            break


def start_thread(function, *args):
    # A failed lane invalidates the whole build. Exiting the rank lets Slurm
    # kill the rest of the step, including blocked compiler proxies, immediately.
    def checked():
        try:
            function(*args)
        except Exception:
            import traceback
            traceback.print_exc()
            os._exit(1)
    thread = threading.Thread(target=checked, daemon=True)
    thread.start()
    return thread


def lake_command(toolchain, lake_args, env):
    source = SESSION / "Build.lean"
    shared = toolchain / "lib/lean"
    cache_dir = os.environ.get("LEV_FLEET_NATIVE_CACHE")
    if not cache_dir:
        return [str(toolchain / "bin/lean"), "--load-dynlib=" + str(shared / "libLake_shared.so"),
                "--run", str(source), *lake_args], "source"

    import fcntl
    import shutil
    cache = Path(cache_dir)
    cache.mkdir(mode=0o700, parents=True, exist_ok=True)
    bin_dir = toolchain / "bin"
    tools = [bin_dir / name for name in ("lean", "leanc", "clang")]
    libraries = [shared / name for name in ("libLake_shared.so", "libleanshared.so")]
    files = []
    for path in tools + libraries:
        st = path.stat()
        files.append((str(path.resolve()), st.st_dev, st.st_ino, st.st_size, st.st_mtime_ns, st.st_ctime_ns))
    # Driver source, ABI, architecture and recipe jointly identify this executable.
    key = hashlib.sha256(json.dumps([1, file_digest(source), os.uname().machine, files]).encode()).hexdigest()
    binary = cache / key
    checksum = cache / (key + ".sha256")
    env["LEAN_SYSROOT"] = str(toolchain)
    with (cache / (key + ".lock")).open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if binary.is_file() and os.access(binary, os.X_OK) and checksum.is_file():
            if file_digest(binary) == checksum.read_text():
                return [str(binary), *lake_args], "hit"
        with tempfile.TemporaryDirectory(dir=cache, prefix=".build-") as temp:
            work = Path(temp)
            shutil.copyfile(source, work / "Driver.lean")
            build_env = env.copy()
            # leanc selects its bundled clang and sysroot flags when LEAN_CC is unset.
            build_env.pop("LEAN_CC", None)
            build_env.pop("LEAN_PATH", None)
            subprocess.run([bin_dir / "lean", "-c", "Driver.c", "Driver.lean"], cwd=work, env=build_env, check=True)
            subprocess.run([bin_dir / "leanc", "-O1", "-leanshared", "-o", "driver", "Driver.c",
                            "-lLake_shared", "-lleanshared", "-Xlinker", "-rpath", "-Xlinker", shared],
                           cwd=work, env=build_env, check=True)
            executable = work / "driver"
            executable.chmod(0o700)
            receipt = work / "sha256"
            receipt.write_text(file_digest(executable))
            executable.replace(binary)
            receipt.replace(checksum)
    return [str(binary), *lake_args], "built"


def serve(local, toolchain, jobs, threads, nodes, lake_args, start_lanes):
    total = jobs * nodes
    family = "AF_UNIX" if nodes == 1 else "AF_INET"
    address = str(local / "workers") if nodes == 1 else ("0.0.0.0", 0)
    key = secrets.token_bytes(32)
    pending = queue.Queue(maxsize=2 * total)
    emit("step_start", nodes=nodes, slots=total, slurm_step_id=os.environ.get("SLURM_STEP_ID"))
    routers = []
    ready = threading.Event()
    stopping = threading.Event()
    with ExitStack() as listeners:
        workers = listeners.enter_context(Listener(address, family=family, backlog=total, authkey=key))
        submissions = listeners.enter_context(Listener(str(local / "submit"), family="AF_UNIX", backlog=total))
        listeners.callback(stopping.set)
        advertised = workers.address if nodes == 1 else [socket.gethostname(), workers.address[1]]
        endpoint = [advertised, family, key.hex()]
        (SESSION / "endpoint.tmp").write_text(json.dumps(endpoint))
        (SESSION / "endpoint.tmp").replace(SESSION / "endpoint")
        start_lanes(endpoint)

        def accept_workers():
            for _ in range(total):
                routers.append(start_thread(route, workers.accept(), pending))
            emit("workers_ready")
            ready.set()

        start_thread(accept_workers)

        def accept_actions():
            while not stopping.is_set():
                try:
                    conn = submissions.accept()
                    action = uuid.uuid4().hex
                    emit("enqueue", action)
                    pending.put((action, conn))
                except OSError:
                    if not stopping.is_set():
                        raise
        start_thread(accept_actions)
        env = dict(os.environ, LEV_FLEET_LOCAL=str(local), LEV_FLEET_SESSION=str(SESSION),
                   LEAN_NUM_THREADS=str(total))
        prepare_start = time.monotonic()
        command, driver_cache = lake_command(toolchain, lake_args, env)
        prepare_seconds = time.monotonic() - prepare_start
        (local / "environment").write_text(json.dumps({k: fingerprint(v) for k, v in env.items()}))
        (SESSION / "started").touch()
        emit("lake_start", driver_cache=driver_cache, driver_prepare_seconds=prepare_seconds)
        # Lake can load the workspace while Slurm lanes connect. Its compiler
        # proxies use the bounded queue until an authenticated lane is ready.
        with subprocess.Popen(command, env=env) as lake:
            waiter = start_thread(lambda: emit("lake_exit", exit_code=lake.wait()))
            if not ready.wait(timeout=120):
                lake.kill()
                waiter.join()
                raise RuntimeError("workers could not reach the coordinator within 120 seconds")
            workers.close()
            waiter.join()
            code = lake.returncode
        if code >= 0:
            (SESSION / "finished").touch()
        for _ in routers:
            pending.put(None)
        for thread in routers:
            thread.join()
    return code


def wait_for_endpoint(session):
    deadline = time.monotonic() + 120
    delay = 0.05
    while True:
        try:
            return json.loads((session / "endpoint").read_bytes())
        except FileNotFoundError:
            if time.monotonic() >= deadline:
                raise RuntimeError("coordinator session is not visible from " + socket.gethostname())
            refresh_directories([session])
            time.sleep(delay)
            delay = min(delay * 2, 1)


def rank(toolchain, jobs, threads, lake_args):
    nodes = int(os.environ["SLURM_NTASKS"])
    lanes = []
    counts = []

    def start_lanes(endpoint):
        def run_lane():
            counts.append(worker(endpoint, toolchain, threads))
        for _ in range(jobs):
            lanes.append(start_thread(run_lane))

    for tool in ("lean", "leanir"):
        if not os.access(toolchain / "bin" / tool, os.X_OK):
            raise RuntimeError("{} cannot execute {}/bin/{}".format(socket.gethostname(), toolchain, tool))
    if int(os.environ["SLURM_PROCID"]) == 0:
        # Unix socket paths must fit in sockaddr_un, irrespective of checkout depth.
        with tempfile.TemporaryDirectory(prefix="lev-fleet-", dir="/tmp") as tmp:
            code = serve(Path(tmp), toolchain, jobs, threads, nodes, lake_args, start_lanes)
    else:
        start_lanes(wait_for_endpoint(SESSION))
        code = 0
    for lane in lanes:
        lane.join()
    if os.environ["LEV_FLEET_QUIET"] != "1":
        print("lakefleet [{}] {} compiler actions".format(socket.gethostname(), sum(counts)),
              file=sys.stderr, flush=True)
    return code


if __name__ == "__main__":
    name = Path(sys.argv[0]).name
    if name in ("lean", "leanir"):
        sys.exit(submit(name, sys.argv[1:]))
    if sys.argv[1] == "snapshot":
        print(snapshot(sys.argv[2:]))
        sys.exit(0)
    if sys.argv[1] == "finish-events":
        finish_events(sys.argv[2], int(sys.argv[3]))
        sys.exit(0)
    sys.exit(rank(Path(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4:]))
