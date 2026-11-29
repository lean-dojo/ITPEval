"""Slurm commands for native proof checks and distributed Lean builds."""
from pathlib import Path

from itpeval.backends.lean4.slurm import lean_build
from itpeval.runtime.fleet import run_fleet


def add_commands(commands):
    fleet = commands.add_parser("fleet", help="run native proof workloads across allocated Slurm nodes")
    actions = fleet.add_subparsers(dest="action", required=True)
    run = actions.add_parser("run", help="check a project graph or batch of locked proof candidates")
    run.add_argument("plan", type=Path, help="JSON manifest of native units and prerequisites")
    run.add_argument("--output", required=True, type=Path, help="new directory on shared storage")
    run.set_defaults(func=run_fleet)
    lean = actions.add_parser("lean-build", help="build one Lake project with distributed compiler workers")
    lean.add_argument("--project", type=Path, default=Path.cwd())
    lean.add_argument("--toolchain", type=Path, help="stable Lean 4.36.0 distribution directory")
    lean.add_argument("--pipeline-imports", action="store_true", help="enable the 4.36 import pipeline")
    lean.add_argument("--trace", action="store_true", help="print the node running each compiler action")
    lean.add_argument("targets", nargs="*", help="Lake targets (use -- before targets)")
    lean.set_defaults(func=lean_build)
    run.add_argument("--jobs-per-node", type=int, default=1)
    lean.add_argument("--jobs-per-node", type=int, help="compiler slots per node (default: use allocated CPUs)")
    lean.add_argument("--cpus-per-job", "--threads-per-job", type=int, default=1)
    run.add_argument("--cpus-per-job", type=int, default=1)
    for action in (run, lean):
        action.add_argument("--nodes", type=int, help="number of allocated nodes to use (default: all)")
