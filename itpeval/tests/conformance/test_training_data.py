"""Test trainer views built from recorded checks and content-addressed sources."""

import importlib.util
import json
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from itpeval.core.types import TaskSpec
from itpeval.corpus.storage import encode, jsonl, read_jsonl, store_blob
from itpeval.extraction.pvs_proofs import _prooflite, _saved
from itpeval.learning.library_proofs import full_proof_rows
from itpeval.learning.training_data import export_training_data
from itpeval.verification.service import assemble


ROOT = Path(__file__).resolve().parents[3]
EVIDENCE = ROOT / "benchmarks/runtime/evidence/lean4"


def lean_episode():
    conformance = json.loads((EVIDENCE / "conformance.json").read_bytes())
    return json.loads((EVIDENCE / conformance["episode"]).read_bytes())


class TrainingDataTest(unittest.TestCase):
    @unittest.skipUnless((EVIDENCE / "conformance.json").is_file(), "requires repository evidence")
    def test_aligned_episode_views_with_chat_and_parquet(self):
        episode = lean_episode()
        with_parquet = importlib.util.find_spec("pyarrow")
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            source, duplicate = root / "episode.jsonl", root / "duplicate.jsonl"
            for path in (source, duplicate):
                jsonl(path, [episode])
            out = root / "export"
            result = export_training_data(
                out, episodes=[source, duplicate], format="both" if with_parquet else "jsonl", style="chat",
            )
            self.assertEqual(result["views"], {
                "pretraining": 0, "retrieval": 0, "sft": 1, "repair": 1, "preference": 1,
                "unpaired": 2, "grpo": 1, "trajectory": 2,
            })
            if with_parquet:
                import pyarrow.parquet as pq

                for view, count in result["views"].items():
                    if count:
                        rows = list(read_jsonl(out / f"{view}.jsonl"))
                        self.assertEqual(rows, pq.read_table(out / f"{view}.parquet").to_pylist())
            pair, = read_jsonl(out / "preference.jsonl")
            self.assertEqual(pair["chosen"], [{"role": "assistant", "content": "rfl"}])
            self.assertEqual(pair["rejected"], [{"role": "assistant", "content": "exact False.elim"}])
            prompt = pair["prompt"][0]["content"]
            self.assertIn("<PROOF>", prompt)
            self.assertNotIn("rfl", prompt)
            self.assertNotIn("exact False.elim", prompt)
            repair, = read_jsonl(out / "repair.jsonl")
            self.assertIn("exact False.elim", repair["prompt"][0]["content"])
            self.assertIn("Checker verdict: rejected", repair["prompt"][0]["content"])
            first, last = read_jsonl(out / "trajectory.jsonl")
            self.assertEqual((first["terminated"], first["truncated"]), (False, False))
            self.assertEqual((last["terminated"], last["truncated"]), (True, False))

    @unittest.skipUnless((EVIDENCE / "conformance.json").is_file(), "requires repository evidence")
    def test_unknown_episode_only_supplies_prompt_and_unscored_transition(self):
        episode = lean_episode()
        first = episode["transitions"][0]
        first["evidence"].update(execution_outcome="timed_out", checker_outcome="not_run", task_success=None)
        first["observation"].update(execution_outcome="timed_out", checker_outcome="not_run", task_success=None)
        episode["transitions"] = [first]
        episode["final_candidate"] = first["action"]["candidate"]
        episode["final_artifact"] = assemble(
            TaskSpec.from_dict(episode["task"]), episode["final_candidate"],
        ).to_dict()
        episode["final_evidence"] = first["evidence"]
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            source = root / "episode.jsonl"
            jsonl(source, [episode])
            out = root / "export"
            result = export_training_data(out, episodes=[source])
            self.assertEqual({k: v for k, v in result["views"].items() if v}, {"grpo": 1, "trajectory": 1})
            trajectory, = read_jsonl(out / "trajectory.jsonl")
            self.assertIsNone(trajectory["reward"])
            self.assertEqual(trajectory["disposition"], "infrastructure_failure")
            self.assertEqual((trajectory["terminated"], trajectory["truncated"]), (False, True))

    @unittest.skipUnless((EVIDENCE / "conformance.json").is_file(), "requires repository evidence")
    def test_grpo_deduplicates_runtime_tasks_and_archived_prompts(self):
        episode = lean_episode()
        task = TaskSpec.from_dict(episode["task"])
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            source = root / "episode.jsonl"
            jsonl(source, [episode])
            lock = root / "local-lock.json"
            out = root / "export"
            with (patch("itpeval.learning.training_data.load_project") as load,
                  patch("itpeval.learning.training_data.build_task", return_value=task) as build):
                result = export_training_data(out, locks=[lock, lock], episodes=[source])
            load.assert_called_once_with(lock)
            build.assert_called_once_with(load.return_value, "completion.json")
            row, = read_jsonl(out / "grpo.jsonl")
            binding = result["runtime_tasks"][row["task_id"]]
            self.assertEqual(binding["lock_path"], str(lock))
            self.assertEqual(binding["environment_id"], row["environment_id"])
            self.assertEqual(result["views"]["sft"], 1)

    def test_pretraining_deduplicates_sources_and_excludes_exact_holdouts(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            bundles = [root / "bundle-a", root / "bundle-b"]
            for bundle in bundles:
                native_source = store_blob(bundle / "blobs", b"same source")
                holdout = store_blob(bundle / "blobs", b"reserved source")
                failed = store_blob(bundle / "blobs", b"failed source")
                (bundle / "report.json").write_text(json.dumps({
                    "succeeded": ["A.lean", "held-out.lean"],
                    "sources": {"A.lean": native_source, "held-out.lean": holdout, "failed.lean": failed},
                    "prover": "lean4", "environment_id": "example",
                    "fields": {"proof_used_premises": "unavailable"},
                }), encoding="utf-8")
                for name in ("declarations", "contexts", "dependencies"):
                    (bundle / f"{name}.jsonl").touch()
            out = root / "export"
            replica = root / "replica" / bundles[0].name
            shutil.copytree(bundles[0], replica)
            result = export_training_data(out, bundles=[*bundles, replica], split="train", exclude_source_hashes=[holdout])
            self.assertEqual(result["views"]["pretraining"], 1)
            source, = read_jsonl(out / "pretraining.jsonl")
            self.assertEqual(source["text"], "same source")
            self.assertEqual(source["split"], "train")
            self.assertEqual([origin["extraction_id"] for origin in source["origins"]], ["bundle-a", "bundle-b"])

    def test_library_proof_and_optional_goals_share_exact_utf8_spans(self):
        with TemporaryDirectory() as tmp:
            bundle = Path(tmp) / "plain"
            blobs = bundle / "blobs"
            statement = "theorem identité (n : Nat) : n = n := "
            answer = "by\n  exact Eq.refl n"
            start = len(statement.encode())
            source = (statement + answer).encode()
            end = len(source)
            sha = store_blob(blobs, source)
            region = store_blob(blobs, encode({"format": "lean.proof-region.v1", "source_sha256": sha,
                                               "start_byte": start, "end_byte": end}))
            native = store_blob(blobs, encode({"name": "N.identité", "proofRegion": [start, end],
                                               "axioms": [], "refs": ["Eq.refl"]}))
            decl = {"checking_status": "kernel_checked", "context_id": "context", "declaration_id": "d",
                    "environment_id": "env", "prover": "lean4", "evidence": [native], "kind": "theorem",
                    "name": "N.identité", "statement": "∀ n : Nat, n = n", "start_byte": 0, "end_byte": end,
                    "source_path": "A.lean", "source_hash": sha}
            jsonl(bundle / "declarations.jsonl", [decl, {**decl, "declaration_id": "admitted",
                                                        "checking_status": "admission_dependency"}])
            jsonl(bundle / "dependencies.jsonl", [{"origin": "A.lean", "relation": "import", "target_name": "Init"}])
            report = {"succeeded": ["A.lean"], "sources": {"A.lean": sha}, "prover": "lean4",
                      "environment_id": "env", "structures": {"d": region, "admitted": region}}
            (bundle / "report.json").write_bytes(encode(report))
            row, = full_proof_rows([bundle], set())
            self.assertEqual((row["prompt"], row["completion"]), (statement + "<PROOF>", answer))
            self.assertIsNone(row["metadata"]["infoview"])
            self.assertEqual(row["metadata"]["imports"], ["Init"])
            self.assertEqual(list(full_proof_rows([bundle], {sha})), [])

            traced = Path(tmp) / "traced"
            shutil.copytree(bundle, traced)
            trace = {"format": "lean.infoview.v1", "source_sha256": sha, "tactics": []}
            for tactics in ([], [{"pos": {"byteIdx": start + 5}, "endPos": {"byteIdx": end},
                                 "stateBefore": "n : Nat\n⊢ n = n", "stateAfter": "no goals"}]):
                receipt = store_blob(traced / "blobs", encode({**trace, "tactics": tactics}))
                report["structures"]["A.lean#infoview"] = receipt
                (traced / "report.json").write_bytes(encode(report))
                row, = full_proof_rows([bundle, traced], set())
                steps = row["metadata"]["infoview"]
                self.assertEqual([step["tactic"] for step in steps], ["exact Eq.refl n"] if tactics else [])
                self.assertNotIn("⊢", row["prompt"])
            longer = store_blob(blobs, source + b"\n")
            shortened = store_blob(blobs, encode({"format": "lean.proof-region.v1", "source_sha256": longer,
                                                  "start_byte": start, "end_byte": end}))
            jsonl(bundle / "declarations.jsonl", [{**decl, "source_hash": longer, "end_byte": end + 1}])
            report["sources"]["A.lean"] = longer
            report["structures"] = {"d": shortened}
            (bundle / "report.json").write_bytes(encode(report))
            self.assertEqual(list(full_proof_rows([bundle], set())), [])

    def test_pvs_maps_only_complete_unambiguous_named_strategies(self):
        script = b"  %|- foo : PROOF\n  %|- (grind)\n  %|- QED foo"
        self.assertEqual(_prooflite(script, True), {"foo": (0, len(script))})
        self.assertEqual(_prooflite(script + b"\n" + script, True), {})
        self.assertEqual(_prooflite(script.replace(b"QED foo", b"QED bar"), True), {})

        alternative = b'(|foo-1| NIL 0 ("" (GRIND) NIL))'
        entry = b"(|foo| 0 " + alternative + b")"
        saved = b"(|sample| " + entry + b")"
        self.assertEqual(saved[slice(*_saved(saved, "sample")["foo"])], b'("" (GRIND) NIL)')
        self.assertEqual(_saved(saved, "different"), {})
        self.assertEqual(_saved(saved[:-1] + b" (|foo| 1 " + alternative + b"))", "sample"), {})

    def test_whole_proof_in_separate_strategy_file(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            blobs = root / "blobs"
            statement, strategy = b"step: LEMMA TRUE", b'step : PROOF\n(grind)\nQED step'
            sha = store_blob(blobs, statement)
            answer_sha = store_blob(blobs, strategy)
            decl = {"prover": "pvs", "environment_id": "env", "declaration_id": "d", "context_id": "ctx",
                    "source_path": "A.pvs", "source_hash": sha, "name": "A.step", "statement": "TRUE",
                    "checking_status": "typechecked", "start_byte": 0, "end_byte": len(statement)}
            jsonl(root / "declarations.jsonl", [decl])
            jsonl(root / "dependencies.jsonl", [])
            proof = {"format": "itpeval.library-proof.v1", "declaration_id": "d", "source_sha256": sha,
                     "proof_source": "A.prl", "proof_sha256": answer_sha, "kind": "prooflite",
                     "start": 0, "end": len(statement), "proof_start": 0, "proof_end": len(strategy),
                     "details": {"proved_tccs": []}, "use_type": True, "checking_status": "proof_replayed"}
            report = {"prover": "pvs", "environment_id": "env", "succeeded": ["A.pvs"],
                      "sources": {"A.pvs": sha, "A.prl": answer_sha},
                      "structures": {"d#full-proof": store_blob(blobs, encode(proof))}}
            (root / "report.json").write_bytes(encode(report))
            row, = full_proof_rows([root, root], set())
            self.assertEqual((row["prompt"], row["completion"]), ("A.step\nTRUE", strategy.decode()))
            self.assertEqual(row["metadata"]["checking_status"], "proof_replayed")
            self.assertEqual(json.loads(row["metadata"]["native_evidence_json"]), {"proved_tccs": []})
            for held_out in (sha, answer_sha):
                self.assertEqual(list(full_proof_rows([root], {held_out})), [])
            report["sources"]["A.prl"] = sha
            (root / "report.json").write_bytes(encode(report))
            with self.assertRaisesRegex(ValueError, "proof source"):
                list(full_proof_rows([root], set()))

    @unittest.skipUnless((EVIDENCE / "conformance.json").is_file(), "requires repository evidence")
    def test_offline_fleet_export_matches_the_receipt_and_keeps_the_live_binding(self):
        episode = lean_episode()
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            work = root / "fleet"
            work.mkdir()
            jsonl(work / "episodes.jsonl", [episode])
            unit = {"id": "first", "kind": "rollout", "lock": "/cluster/lock.json", "manifest": "proof.json"}
            (root / "plan.json").write_text(json.dumps({"units": [unit]}))
            receipt = {"id": "first", "kind": "rollout", "status": "passed", "episodes": "episodes.jsonl",
                       "prover": "lean4", "task_id": episode["task_id"]}
            (work / "report.json").write_text(json.dumps({"units": [receipt]}))
            with patch("itpeval.learning.training_data.load_project", side_effect=AssertionError("offline export")):
                result = export_training_data(root / "data", collections=[root, root])
            self.assertEqual(result["views"]["grpo"], 1)
            self.assertEqual(result["runtime_tasks"][episode["task_id"]]["lock_path"], unit["lock"])
            receipt["task_id"] = "wrong-target"
            (work / "report.json").write_text(json.dumps({"units": [receipt]}))
            with self.assertRaisesRegex(ValueError, "receipt"):
                export_training_data(root / "bad", collections=[root])
            self.assertFalse((root / "bad").exists())


if __name__ == "__main__":
    unittest.main()
