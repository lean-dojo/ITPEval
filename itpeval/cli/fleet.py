"""Slurm commands for native prover builds and proof workloads."""
from pathlib import Path

from itpeval.backends.registry import project_prover_ids, prover_ids
from itpeval.runtime.fleet import run_fleet
from itpeval.runtime.fleet_project import build_project


def resource_options(parser, *, default_tasks=None):
    parser.add_argument("--nodes", type=int, help="number of allocated nodes to use (default: all)")
    parser.add_argument("--ntasks-per-node", "--jobs-per-node", dest="jobs_per_node", type=int,
                        default=default_tasks, help="maximum concurrent tasks on each selected node")
    parser.add_argument("--cpus-per-task", "--cpus-per-job", "--threads-per-job", dest="cpus_per_job",
                        type=int, default=1, help="allocated CPUs per task (default: 1)")


def add_commands(commands):
    fleet = commands.add_parser("fleet", help="run native proof workloads across allocated Slurm nodes")
    actions = fleet.add_subparsers(dest="action", required=True)
    run = actions.add_parser("run", help="check a project graph or batch of locked proof candidates")
    run.add_argument("plan", type=Path, help="JSON manifest of native units and prerequisites")
    run.add_argument("--output", required=True, type=Path, help="new directory on shared storage")
    resource_options(run, default_tasks=1)
    run.set_defaults(func=run_fleet)
    from itpeval.learning.training_data import add_export_options
    from itpeval.runtime.fleet_collect import collect

    gather = actions.add_parser("collect", help="collect native library and proof-attempt data for training")
    gather.add_argument("prover", nargs="?", choices=project_prover_ids(), help="prover for the project (inferred from a lock)")
    source = gather.add_mutually_exclusive_group()
    source.add_argument("--project", type=Path, help="source directory (default: current directory)")
    source.add_argument("--lock", type=Path, help="existing shared environment lock, including its dependencies")
    gather.add_argument("--entrypoint", metavar="FILE", nargs="+", action="extend", default=[],
                        help="project-relative entrypoints or quoted file globs")
    gather.add_argument("--attempts", type=Path, help="JSONL of ordered model candidates for reviewed proof tasks")
    gather.add_argument("--infoview", action="store_true", help="attach Lean tactic goals to complete library proofs")
    gather.add_argument("--output", type=Path, required=True, help="new directory on shared storage outside the source project")
    gather.add_argument("--timeout-s", type=int, default=180, help="native extraction timeout in seconds")
    gather.add_argument("--trace", action="store_true", help="show worker placement")
    resource_options(gather)
    add_export_options(gather)
    gather.set_defaults(func=collect)
    for prover in prover_ids():
        name = "lean" if prover == "lean4" else prover
        build = actions.add_parser(f"{name}-build", help=f"build a {name} project in a Slurm allocation")
        resource_options(build)
        build.add_argument("--project", type=Path, default=Path.cwd(), help="project directory (default: current directory)")
        build.add_argument("--trace", action="store_true", help="show worker placement")
        build.add_argument("targets", nargs="*", help="optional project targets")
        if prover == "lean4":
            build.add_argument("--toolchain", type=Path, help="stable Lean 4.36.0 distribution directory")
            build.add_argument("--pipeline-imports", action="store_true", help="enable the 4.36 import pipeline")
        if prover == "rocq":
            build.add_argument("--makefile", type=Path, help="existing Rocq-generated makefile relative to the project")
        build.set_defaults(func=build_project, prover=prover)
