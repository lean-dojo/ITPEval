"""`itpeval port`: the port tools as commands, for agents without MCP and for people."""
from __future__ import annotations

import json
import shlex
import sys
from pathlib import Path

from itpeval.cli.fleet import resource_options
from itpeval.cli.formalize import model_options
from itpeval.languages import PROVERS

from . import api
from .all_targets import port_all


def _json(value):
    return json.loads(value)


def add_port_commands(subparsers) -> None:
    port = subparsers.add_parser("port", help="port a library between provers with a resumable ledger")
    actions = port.add_subparsers(dest="port_command", required=True)

    init = actions.add_parser("init", help="start a port and write its ledger")
    init.add_argument("--from", dest="source_prover", required=True, help="source prover")
    init.add_argument("--source", dest="source_root", required=True, help="source project directory")
    init.add_argument("--to", dest="target_prover", required=True, help="target prover")
    init.add_argument("--target", dest="target_root", required=True, help="target project directory")
    init.add_argument("--main", action="append", required=True, help="main source theorem (repeatable)")
    init.add_argument("--bundle", action="append", dest="bundles", help="extraction bundle of the source (repeatable)")
    init.add_argument("--build", type=shlex.split, help='target build command, e.g. "lake build"')
    init.add_argument("--ledger", help="ledger path (default TARGET/port.json)")

    all_targets = actions.add_parser("all", help="port the named theorem to every other bundled prover")
    all_targets.add_argument("--from", dest="source_prover", choices=PROVERS, required=True)
    all_targets.add_argument("--source", dest="source_root", default=".", help="source project (default: current directory)")
    all_targets.add_argument("--target", dest="target_root", help="parent for target projects (default: SOURCE-ports beside source)")
    all_targets.add_argument("--main", action="append", required=True, help="main source theorem")
    all_targets.add_argument("--bundle", action="append", dest="bundles", help="source extraction bundle")
    all_targets.add_argument("--draft", metavar="FILE", help="generate and check statements from this file inside the source project")
    model_options(all_targets)

    status = actions.add_parser("status", help="show counts and the next declarations")
    status.add_argument("--ledger")
    status.add_argument("--limit", type=int, default=20)

    plan = actions.add_parser("plan", help="explain source dependencies and the chosen target proof plan")
    plan.add_argument("--ledger")
    plan.add_argument("--item", help="source declaration id (default: the main theorems)")

    prove = actions.add_parser("prove", help="run coding agents on reviewed target proof tasks inside Slurm")
    prove.add_argument("--ledger", default=api.DEFAULT_LEDGER)
    prove.add_argument("--tasks", required=True, type=Path, help="JSON mapping of source ids to target proof slots and optional anchors")
    prove.add_argument("--agent", required=True, type=shlex.split, help="command receiving a request JSON path and a candidate output path")
    prove.add_argument("--output", required=True, type=Path, help="new run directory on shared storage")
    prove.add_argument("--timeout-s", type=int, default=600, help="agent time per declaration")
    resource_options(prove, default_tasks=1)

    update = actions.add_parser("update", help="record progress from a JSON list of changes")
    update.add_argument("changes", type=_json, help='e.g. \'[{"id": "foo", "status": "done"}]\'')
    update.add_argument("--ledger")

    configure = actions.add_parser("configure", help="set the build command, allowances or Lean module root")
    configure.add_argument("--ledger")
    configure.add_argument("--build", type=shlex.split)
    configure.add_argument("--check", type=shlex.split, help='single-file check, e.g. "mizf {file}"')
    configure.add_argument("--check-success", help="regular expression the check output must match")
    configure.add_argument("--build-success", help="regular expression the build output must match")
    configure.add_argument("--allowances", type=_json, help='JSON list of {"file", "token", "reason"}')
    configure.add_argument("--allowed-axioms", type=_json, help='JSON list of {"name", "reason"}')
    configure.add_argument("--module-root")

    check = actions.add_parser("check", help="check one file natively and scan it for escape hatches")
    check.add_argument("file")
    check.add_argument("--prover", help="default: the ledger's target prover")
    check.add_argument("--ledger")
    check.add_argument("--project-dir")
    check.add_argument("--timeout-s", type=int, default=600)

    build = actions.add_parser("build", help="run the target build command under supervision")
    build.add_argument("--ledger")
    build.add_argument("--timeout-s", type=int, default=3600)

    audit = actions.add_parser("audit", help="run the final gate and write audit.json")
    audit.add_argument("--ledger")
    audit.add_argument("--timeout-s", type=int, default=7200)

    toolchain = actions.add_parser("toolchain", help="show where a prover's native tools are installed")
    toolchain.add_argument("prover")

    port.set_defaults(func=command_port)


def command_port(args) -> int:
    action = args.port_command
    if action == "all":
        result = port_all(source_prover=args.source_prover, source_root=args.source_root, main=args.main,
                          target_root=args.target_root, bundles=args.bundles, draft=args.draft,
                          model=args.model, base_url=args.base_url, max_tokens=args.max_tokens,
                          prefix=Path(args.prefix).expanduser().resolve())
    elif action == "init":
        result = api.init(source_prover=args.source_prover, source_root=args.source_root,
                          target_prover=args.target_prover, target_root=args.target_root, main=args.main,
                          build=args.build, bundles=args.bundles, ledger=args.ledger)
    elif action == "status":
        result = api.status(ledger=args.ledger, limit=args.limit)
    elif action == "plan":
        result = api.plan(ledger=args.ledger, item=args.item)
    elif action == "prove":
        from .workers import run
        return run(args)
    elif action == "update":
        result = api.update(changes=args.changes, ledger=args.ledger)
    elif action == "configure":
        result = api.configure(ledger=args.ledger, build=args.build, check=args.check,
                               check_success=args.check_success, build_success=args.build_success,
                               allowances=args.allowances, allowed_axioms=args.allowed_axioms,
                               module_root=args.module_root)
    elif action == "check":
        result = api.check(file=args.file, prover=args.prover, ledger=args.ledger, project_dir=args.project_dir,
                           timeout_s=args.timeout_s)
    elif action == "build":
        result = api.build(ledger=args.ledger, timeout_s=args.timeout_s)
    elif action == "audit":
        result = api.audit(ledger=args.ledger, timeout_s=args.timeout_s)
    else:
        result = api.toolchain(prover=args.prover)
    json.dump(result, sys.stdout, indent=1, ensure_ascii=False)
    sys.stdout.write("\n")
    if action == "all":
        return 0 if result["ok"] else 1
    if action in {"check", "build"}:
        return 0 if result["accepted"] else 1
    if action == "audit":
        return 0 if result["passed"] else 1
    return 0
