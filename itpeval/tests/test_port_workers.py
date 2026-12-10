import json
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from itpeval.port import api, ledger, model_worker, workers
from itpeval.tests.test_port import _bundle


class PortWorkersTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.target = self.root / "rocq"
        self.path = self.target / "port.json"
        api.init(source_prover="lean4", source_root=str(self.root), target_prover="rocq",
                 target_root=str(self.target), main=["c"], bundles=[str(_bundle(self.root / "bundle"))])
        self.template = "(* λ *) Theorem c : True. Admitted."
        self.file = self.target / "C.v"
        self.file.write_text(self.template)
        api.update(ledger=str(self.path), changes=[{"id": "c", "target_name": "c", "target_file": "C.v",
                                                    "depends_on": [], "note": "use Rocq's I for True"}])
        self.tasks = {"c": {"slot": "Admitted."}}

    def unit(self, fragment="Proof. exact I. Qed."):
        command = [sys.executable, "-c", "import pathlib, sys; pathlib.Path(sys.argv[2]).write_text(" + repr(fragment) + ")"]
        return workers.units(ledger.load(self.path), self.path, self.tasks, command, 10)[0]

    def test_target_plan_preserves_source_proof_evidence_and_legacy_unknown(self):
        view = api.plan(ledger=str(self.path))["items"]
        self.assertEqual([item["id"] for item in view], ["c"])
        self.assertEqual({(edge["target"], edge["relation"], edge["in_project"]) for edge in view[0]["source_uses"]},
                         {("b", "proof_used_premise", True), ("Mathlib.foo", "proof_used_premise", False)})
        record = ledger.load(self.path)
        for item in record["items"]:
            item.pop("source_uses", None)
        ledger.save(record, self.path)
        self.assertIsNone(api.plan(ledger=str(self.path))["items"][0]["source_uses"])

    def test_restore_retry_and_resume(self):
        unit = self.unit()
        directory = self.root / "attempt"
        directory.mkdir()
        with patch.object(workers.checks, "check_file", return_value={"complete": False}):
            self.assertEqual(workers.prove(unit, directory, self.root)["status"], "failed")
        self.assertEqual(self.file.read_text(), self.template)
        self.assertEqual(api.plan(ledger=str(self.path))["items"][0]["status"], "todo")
        with patch.object(workers.checks, "check_file", return_value={"complete": True}):
            self.assertEqual(workers.prove(unit, directory, self.root)["status"], "passed")
        self.assertEqual(self.file.read_text(), self.template.replace("Admitted.", "Proof. exact I. Qed."))
        record = ledger.load(self.path)
        self.assertEqual(workers.units(record, self.path, self.tasks, ["agent"], 10), [])
        self.file.write_text(self.template)
        with self.assertRaisesRegex(ValueError, "checked source changed"):
            workers.units(record, self.path, self.tasks, ["agent"], 10)

    def test_model_worker_preserves_unicode_slot_and_uses_local_config(self):
        candidate = self.root / "candidate"
        request = self.root / "request.json"
        start = self.template.encode().index(b"Admitted.")
        request.write_text(json.dumps({"declaration": {"id": "c"}, "prerequisites": [],
                                       "target": {"prover": "rocq"}, "template": str(self.file),
                                       "start_byte": start, "end_byte": start + len("Admitted.")}))
        args = ["worker", "--model", "local-test", "--base-url", "http://localhost:8000/v1",
                str(request), str(candidate)]
        with patch.object(sys, "argv", args), patch.object(model_worker, "translate", return_value="```rocq\nexact I.\n```") as transport:
            model_worker.main()
        prompt = json.loads(transport.call_args.kwargs["user_prompt"])
        self.assertEqual(prompt["replace"], "Admitted.")
        self.assertIn("λ", prompt["before"])
        self.assertEqual(transport.call_args.kwargs["model_cfg"]["provider"], "local")
        self.assertEqual(candidate.read_text(), "exact I.")

    def test_admission_and_stale_input(self):
        unit = self.unit("Admitted.")
        directory = self.root / "run"
        directory.mkdir()
        with patch.object(workers.checks, "check_file", side_effect=AssertionError):
            self.assertEqual(workers.prove(unit, directory, self.root)["status"], "failed")
        self.file.write_text("a human edit")
        with self.assertRaisesRegex(ValueError, "changed after planning"):
            workers.prove(unit, directory, self.root)
        self.assertEqual(self.file.read_text(), "a human edit")

    def test_recover_interrupted_publish_preserves_human_edits(self):
        state = workers._state(self.target, self.file)
        state.mkdir(parents=True)
        original = self.file.read_bytes()
        (state / "original").write_bytes(original)
        ledger.save({"id": "c", "run": "lost", "ledger": str(self.path), "original": workers.digest(original),
                     "candidate": workers.digest(b"unfinished")}, state / "pending.json")
        self.file.write_bytes(b"human edit")
        with self.assertRaisesRegex(ValueError, "reconcile"):
            workers._recover(state, self.file)
        self.file.write_bytes(b"unfinished")
        workers._recover(state, self.file)
        self.assertEqual(self.file.read_bytes(), original)

    def test_invalid_prerequisites_or_duplicate_ownership_fail_before_launch(self):
        api.update(ledger=str(self.path), changes=[{"id": "c", "depends_on": ["b"]}])
        with self.assertRaisesRegex(ValueError, "unfinished prerequisites"):
            self.unit()
        api.update(ledger=str(self.path), changes=[{"id": "b", "depends_on": [], "target_name": "b", "target_file": "C.v"}])
        with self.assertRaisesRegex(ValueError, "separate target files"):
            workers.units(ledger.load(self.path), self.path, {**self.tasks, "b": self.tasks["c"]}, ["agent"], 10)
