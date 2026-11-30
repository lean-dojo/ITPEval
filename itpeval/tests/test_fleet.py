import json
import os
import tempfile
import unittest
from argparse import Namespace
from collections import deque
from pathlib import Path
from unittest.mock import patch

from itpeval.backends.lean4.slurm import PIN, toolchain
from itpeval.environments.cache import sha256
from itpeval.runtime.fleet import allocation, execute, plan, schedule
from itpeval.runtime.fleet_collect import bind_units, collection_units, entrypoints_in
from itpeval.runtime.fleet_metamath import check_shard
from itpeval.runtime.process import ProcessResult


class FleetTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.manifest = self.root / "plan.json"

    def plan(self, units):
        self.manifest.write_text(json.dumps({"units": units}))
        return plan(self.manifest, self.root)

    def build(self, name, *deps):
        return {"id": name, "kind": "build", "cwd": ".", "argv": ["true"], "needs": list(deps)}

    def test_failure_blocks_descendants_and_keeps_independent_work(self):
        units, graph, order = self.plan([self.build("a"), self.build("b", "a"), self.build("c", "b"),
                                         self.build("other")])
        def launch(unit, host):
            if unit["id"] == "a":
                raise OSError("step lost")
            self.assertEqual(unit["id"], "other")
            return {"id": "other", "status": "passed"}
        rows = schedule(units, graph, order, deque(["host-a", "host-b"]), launch)
        self.assertEqual([r["status"] for r in rows], ["error", "blocked", "blocked", "passed"])

    def test_dag_validation(self):
        for units in ([self.build("a", "b")], [self.build("a"), self.build("a")],
                      [self.build("a", "b"), self.build("b", "a")], [self.build("../escape")]):
            with self.subTest(units=units), self.assertRaises(ValueError):
                self.plan(units)

    def test_training_units_deduplicate_inputs_and_preserve_attempt_order(self):
        attempts = self.root / "attempts.jsonl"
        sequence = {"model": "local", "candidates": ["first", "second"]}
        rows = [sequence, dict(sequence, manifest="completion.json"), dict(sequence, candidates=["second", "first"])]
        attempts.write_text("".join(json.dumps(row) + "\n" for row in rows))
        units = collection_units(["base.mm", "client.mm", "./base.mm"], attempts)
        self.assertEqual([u["kind"] for u in units], ["extract", "extract", "rollout", "rollout"])
        self.assertEqual([u["candidates"] for u in units[2:]], [["first", "second"], ["second", "first"]])
        for row in [{"manifest": "../other", "candidates": ["x"]}, {"candidates": []}, {"unexpected": "field"}]:
            with self.subTest(row=row), self.assertRaisesRegex(ValueError, "attempts.jsonl:2"):
                attempts.write_text(json.dumps(sequence) + "\n" + json.dumps(row))
                collection_units([], attempts)

    def test_collection_globs_expand_relative_to_the_project(self):
        (self.root / "src/sub").mkdir(parents=True)
        for name in ("src/B.v", "src/sub/A.v"):
            (self.root / name).touch()
        units = collection_units(entrypoints_in(self.root, ["src/**/*.v", "./src/B.v"]), None)
        self.assertEqual([unit["entrypoint"] for unit in units], ["src/B.v", "src/sub/A.v"])
        for invalid in ("../*.v", "missing/**/*.v"):
            with self.subTest(invalid=invalid), self.assertRaises(ValueError):
                list(entrypoints_in(self.root, [invalid]))

    def test_equivalent_task_manifests_share_one_recorded_run(self):
        rows = [dict(kind="rollout", manifest=name, candidates=[edit], id=str(i))
                for i, (name, edit) in enumerate([("first.json", "a"), ("alias.json", "a"), ("alias.json", "b")])]
        with patch("itpeval.backends.projects.build_task", return_value=Namespace(task_id="same")) as build:
            units = list(bind_units(rows, Namespace(lock_path=self.manifest), 180))
        self.assertEqual([u["candidates"] for u in units], [["a"], ["b"]])
        self.assertEqual(build.call_count, 2)

    def test_exact_proof_partition_and_barrier(self):
        src = self.root / "test.mm"
        src.write_text("$( ignored $p $) a $p P $= x $. $( split\ncomment $) b $p P $= a $. c $p P $= b $.")
        units, deps, _ = self.plan([{"kind": "metamath", "id": "mm", "shards": 2, "database": src.name},
                                    self.build("next", "mm")])
        self.assertEqual(deps["next"], ["mm@1", "mm@2"])
        self.assertEqual(units["mm@1"]["labels"], ["a", "b"])
        self.assertEqual(units["mm@2"]["labels"], ["c"])
        src.write_text("changed")
        self.assertIn(b"b $p", Path(units["mm@1"]["database"]).read_bytes())

    def test_includes_and_suppressed_articles(self):
        (self.root / "db.mm").write_text("$[ elsewhere.mm $]")
        with self.assertRaisesRegex(ValueError, "includes"):
            self.plan([{"kind": "metamath", "id": "mm", "database": "db.mm"}])
        for code in ("::$V-\nbegin", "theorem T: X @proof end;"):
            (self.root / "a.miz").write_text(code)
            with self.assertRaisesRegex(ValueError, "suppression"):
                self.plan([{"kind": "mizar", "id": "article", "project": ".", "entrypoint": "a.miz"}])

    def test_shard_receipts(self):
        db = self.root / "database.mm"
        db.write_text("sample")
        unit = dict(labels=["a", "b"], sha256=sha256(db), database=str(db), total=2, timeout=1)
        for receipt, expected in [("a b", "passed"), ("a", "error"), ("a b\nWarning: incomplete", "failed"),
                                  ("a b\n?Error on line 2", "failed")]:
            stdout = "MM> continuous\nMM> 2 are $p.\nNo errors were found.\nMM> " + receipt + "\nMM> "
            process = ProcessResult(0, "exited", stdout, "", 1, False)
            with patch("itpeval.runtime.fleet_metamath.run_process", return_value=process):
                self.assertEqual(check_shard(unit, self.root, self.root)["status"], expected)

    def test_pvs_requires_named_tcc_and_complete_totals(self):
        unit = dict(kind="pvs", project=str(self.root), entrypoint="test.pvs",
                    obligations=["lemma", "lemma_TCC1"], timeout=10)
        lines = "lemma.....proved - complete\nlemma_TCC1.....proved - complete\nGrand Totals: 2 proofs, 2 attempted, 2 succeeded"
        for stdout, expected in [(lines, "passed"), (lines.replace("2 succeeded", "1 succeeded"), "failed"),
                                 (lines.replace("lemma_TCC1", "other"), "failed"), ("", "error")]:
            with patch("itpeval.runtime.fleet.run_process", return_value=ProcessResult(0, "exited", stdout, "", 1, False)):
                self.assertEqual(execute(unit, self.root, self.root)["status"], expected)

    def test_heterogeneous_allocation(self):
        args = Namespace(nodes=2, jobs_per_node=2, cpus_per_job=2)
        env = dict(SLURM_JOB_ID="123", SLURM_JOB_NODELIST="n[1-3]", SLURM_JOB_CPUS_PER_NODE="4(x2),2")
        with patch.dict(os.environ, env, clear=True), patch("subprocess.check_output", return_value="n1\nn2\nn3\n"):
            self.assertEqual(allocation(args), ("123", ["n1", "n2"], 2, 2))
            args.nodes = 3
            with self.assertRaisesRegex(ValueError, "CPUs"):
                allocation(args)
            args.jobs_per_node = None
            self.assertEqual(allocation(args), ("123", ["n1", "n2", "n3"], 1, 2))

    def test_stable_pin(self):
        (self.root / "lean-toolchain").write_text(PIN + "-rc1")
        with self.assertRaisesRegex(ValueError, "pin"):
            toolchain(self.root, self.root, self.root)
