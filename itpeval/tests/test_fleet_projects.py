"""One Slurm interface for each registered native project builder."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from itpeval.adapter_paths import adapter_root
from itpeval.backends.registry import prover_ids
from itpeval.cli.main import build_parser

FLAGS = ["--nodes=2", "--ntasks-per-node=1", "--cpus-per-task=1", "--trace"]


def command(prover):
    name = "lean" if prover == "lean4" else prover
    return ["fleet", f"{name}-build"]


class FleetCommands(unittest.TestCase):
    def test_all_registered_provers_share_the_same_interface(self):
        parser = build_parser()
        for prover in prover_ids():
            with self.subTest(prover=prover):
                args = parser.parse_args(command(prover) + FLAGS + ["--project", "example", "target"])
                self.assertEqual((args.prover, args.nodes, args.jobs_per_node, args.cpus_per_job),
                                 (prover, 2, 1, 1))
                self.assertEqual((args.project, args.targets, args.trace), (Path("example"), ["target"], True))
                default = parser.parse_args(command(prover))
                self.assertEqual((default.nodes, default.jobs_per_node, default.cpus_per_job), (None, None, 1))

    def test_legacy_lean_and_batch_options(self):
        parser = build_parser()
        for prover in prover_ids():
            for flag in ["--threads-per-job", "--cpus-per-job"]:
                args = parser.parse_args(command(prover) + ["--jobs-per-node=3", flag, "2"])
                self.assertEqual((args.jobs_per_node, args.cpus_per_job), (3, 2))
        args = parser.parse_args(["fleet", "run", "plan.json", "--output", "out", "--jobs-per-node=3", "--cpus-per-job=2"])
        self.assertEqual((args.jobs_per_node, args.cpus_per_job), (3, 2))

    def test_project_manifest_limits_backend_and_keeps_dependencies(self):
        from itpeval.runtime.fleet_project import build_project
        with tempfile.TemporaryDirectory() as tmp:
            project = Path(tmp)
            path = project / "itpeval-fleet.json"
            units = [{"kind": "build", "id": "a", "cwd": ".", "argv": ["Holmake"]},
                     {"kind": "build", "id": "b", "cwd": ".", "argv": ["Holmake"], "needs": ["a"]}]
            args = build_parser().parse_args(command("hol4") + ["--project", tmp])
            with patch("itpeval.runtime.fleet_project.allocation", return_value=("123", ["n1"], 1, 1)):
                path.write_text(json.dumps({"prover": "pvs", "units": units}))
                with self.assertRaisesRegex(ValueError, "hol4"):
                    build_project(args)
                path.write_text(json.dumps({"prover": "hol4", "units": [{"kind": "pvs", "id": "x"}]}))
                with self.assertRaisesRegex(ValueError, "units"):
                    build_project(args)
                path.write_text(json.dumps({"prover": "hol4", "units": units}))
                with patch("itpeval.runtime.fleet_project.run_plan", return_value=0) as run:
                    self.assertEqual(build_project(args), 0)
                    self.assertEqual(run.call_args.kwargs["data"]["units"], units)

    def test_agda_source_tree_discovery(self):
        from itpeval.runtime.fleet_project import native_units
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "src/Example").mkdir(parents=True)
            (root / "src/Example/Hello.agda").touch()
            [unit] = native_units("agda", root, root, [], 2, 1)
            self.assertEqual(unit["argv"][-3:], ["-i", "src", "src/Example/Hello.agda"])


@unittest.skipUnless(os.environ.get("ITPEVAL_TEST_SLURM_PROJECTS"), "requires all ten native tools and two CPU nodes")
class NativeFleetProjects(unittest.TestCase):
    def test_training_collection_shares_a_lock_across_cpu_nodes(self):
        from itpeval.backends.registry import curated_project
        from itpeval.learning.training_data import export_training_data
        with tempfile.TemporaryDirectory(dir=os.environ["ITPEVAL_TEST_SLURM_PROJECTS"]) as tmp:
            root = Path(tmp)
            collections = []
            for prover in prover_ids():
                with self.subTest(prover=prover):
                    source = curated_project(prover)
                    target = json.loads((source / "completion.json").read_bytes())
                    accepted, rejected = target["allowed_edits"][:2]
                    attempts = root / f"{prover}.jsonl"
                    attempts.write_text(json.dumps({"candidates": [rejected, accepted]}) + "\n" +
                                        json.dumps({"candidates": [rejected]}) + "\n")
                    output = root / prover
                    subprocess.run([sys.executable, "-m", "itpeval.cli", "fleet", "collect", prover, *FLAGS,
                                    "--project", str(source), "--entrypoint", target["entrypoint"],
                                    "--attempts", str(attempts), "--output", str(output)], check=True)
                    units = json.loads((output / "fleet/report.json").read_bytes())["units"]
                    self.assertEqual(len({row["host"] for row in units}), 2)
                    self.assertEqual([row["task_success"] for row in units if row["kind"] == "rollout"], [True, False])
                    collections.append(output)
            export = export_training_data(root / "mixed", collections=collections)
            total = len(prover_ids())
            self.assertEqual(len(export["runtime_tasks"]), total)
            self.assertEqual(export["views"]["trajectory"], total * 3)
            self.assertEqual([export["views"][v] for v in ("sft", "repair", "preference")], [total] * 3)

    def test_same_invocation_from_each_project(self):
        with tempfile.TemporaryDirectory(dir=os.environ["ITPEVAL_TEST_SLURM_PROJECTS"]) as tmp:
            root = Path(tmp)
            env = dict(os.environ, XDG_CACHE_HOME=str(root / "cache"))
            for prover in prover_ids():
                with self.subTest(prover=prover):
                    project = root / prover
                    shutil.copytree(adapter_root(prover) / "hello", project)
                    if prover == "lean4":
                        (project / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n")
                        (project / "lakefile.toml").write_text('name = "example"\ndefaultTargets = ["Hello"]\n[[lean_lib]]\nname = "Hello"\n')
                    if prover == "metamath":
                        with (project / "hello.mm").open("a") as db:
                            db.write("\nth2 $p foo $= th1 $.\n")
                    if prover == "rocq":
                        (project / "_RocqProject").write_text("hello.v\n")
                    proc = subprocess.run([sys.executable, "-m", "itpeval.cli", *command(prover), *FLAGS],
                                          cwd=project, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
                    output = proc.stdout
                    if prover in {"lean4", "rocq"}:
                        self.assertEqual(proc.returncode, 0, output)
                        artifact = "Hello.olean" if prover == "lean4" else "hello.vo"
                        self.assertTrue(any(project.rglob(artifact)), output)
                    else:
                        reports = list((root / "cache/itpeval/fleet").glob(f"{prover}-*/report.json"))
                        self.assertEqual(len(reports), 1, output)
                        report = json.loads(reports[0].read_bytes())
                        self.assertEqual(proc.returncode, 0, (output, report))
                        rows = report["units"]
                        self.assertEqual(len(report["nodes"]), 2)
                        self.assertTrue(rows and all(row["status"] == "passed" for row in rows), rows)
                        if prover == "metamath":
                            self.assertEqual(len({row["host"] for row in rows}), 2, rows)
                            self.assertEqual(sum(row["labels"] for row in rows), 2, rows)
                    print(f"{prover} project passed", flush=True)
