from __future__ import annotations

import asyncio
import contextlib
import io
import json
import os
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from itpeval.cli.main import main as cli_main
from itpeval.port import api, checks, ledger
from itpeval.runtime.process import ProcessResult

ROOT = Path(__file__).resolve().parents[2]
PLUGIN = ROOT / "plugins/itpeval"


def _bundle(directory: Path) -> Path:
    """A three-declaration extraction bundle: c uses b, b uses a, c also cites an outside lemma."""
    declarations = []
    for index, (name, kind) in enumerate((("a", "def"), ("b", "theorem"), ("c", "theorem"), ("h", "hypothesis"))):
        declarations.append({"declaration_id": f"id-{name}", "environment_id": "env", "prover": "lean4",
                             "name": name, "kind": kind, "statement": f"{name} : True", "source_path": "Src.lean",
                             "source_hash": "x", "start_byte": 100 - index * 10, "end_byte": 101 - index * 10,
                             "context_id": "ctx", "checking_status": "accepted"})
    edges = [{"origin": "id-c", "relation": "proof_used_premise", "target_name": "b", "target_id": "id-b"},
             {"origin": "id-b", "relation": "statement_reference", "target_name": "a", "target_id": "id-a"},
             {"origin": "id-c", "relation": "proof_used_premise", "target_name": "h", "target_id": "id-h"},
             {"origin": "id-c", "relation": "proof_used_premise", "target_name": "Mathlib.foo", "target_id": None},
             {"origin": "id-c", "relation": "imports", "target_name": "Mathlib", "target_id": None}]
    directory.mkdir(parents=True)
    (directory / "declarations.jsonl").write_text("".join(json.dumps(d) + "\n" for d in declarations))
    (directory / "dependencies.jsonl").write_text("".join(json.dumps(e) + "\n" for e in edges))
    return directory


class LedgerTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        self.record = ledger.new_ledger(source_prover="lean4", source_root=self.root / "src", target_prover="hol-light",
                                        target_root=self.root / "dst", main=["c"],
                                        bundles=(_bundle(self.root / "bundle"),))

    def tearDown(self):
        self.tmp.cleanup()

    def test_bundle_seeds_dependency_order_and_outside_references(self):
        items = self.record["items"]
        self.assertEqual([i["id"] for i in items], ["a", "b", "c"])
        self.assertEqual(items[2]["depends_on"], ["b"])
        self.assertEqual(items[2]["external"], ["Mathlib.foo"])
        self.assertEqual([i["id"] for i in ledger.summary(self.record)["next"]], ["a"])

    def test_progress_unlocks_dependents(self):
        ledger.update(self.record, [{"id": "a", "status": "done", "target_name": "a", "target_file": "A.ml"}])
        self.assertEqual([i["id"] for i in ledger.summary(self.record)["next"]], ["b"])
        ledger.update(self.record, [{"id": "b", "status": "stated"}])
        self.assertEqual([i["id"] for i in ledger.summary(self.record)["next"]], ["c"])

    def test_rules_on_changes(self):
        with self.assertRaisesRegex(ValueError, "needs a note"):
            ledger.update(self.record, [{"id": "a", "status": "blocked"}])
        with self.assertRaisesRegex(ValueError, "cannot be skipped"):
            ledger.update(self.record, [{"id": "a", "status": "skipped", "note": "not needed"}])
        with self.assertRaisesRegex(ValueError, "cannot set"):
            ledger.update(self.record, [{"id": "a", "external": []}])
        ledger.update(self.record, [{"id": "helper", "kind": "lemma", "status": "todo"}])
        self.assertIn("helper", [i["id"] for i in self.record["items"]])

    def test_changed_target_or_statement_clears_review(self):
        approve = {"id": "c", "status": "stated", "target_name": "c", "target_file": "C.ml", "review": "approved",
                   "review_note": "same statement", "reviewed_text": ["let c = prove(`T`, ...)"]}
        with self.assertRaisesRegex(ValueError, "reviewed_text"):
            ledger.update(self.record, [{**approve, "reviewed_text": []}])
        for change in ({"target_name": "c'"}, {"statement": "c : False"}):
            ledger.update(self.record, [approve])
            with self.assertRaisesRegex(ValueError, "requires new reviewed_text"):
                ledger.update(self.record, [{"id": "c", "review": "approved", **change}])
            ledger.update(self.record, [{"id": "c", **change}])
            self.assertIsNone(ledger.main_items(self.record)[0]["review"])
            self.assertEqual(ledger.main_items(self.record)[0]["reviewed_text"], [])

    def test_rejected_batches_change_nothing(self):
        before = json.dumps(self.record, sort_keys=True)
        for changes in ([{"id": "a", "status": "done"}, {"id": "b", "depends_on": ["missing"]}],
                        [{"id": "a", "target_name": 3}], [{"id": "a", "target_file": "../outside.ml"}],
                        [{"id": "a", "target_file": {"path": "A.ml"}}]):
            with self.assertRaises(ValueError):
                ledger.update(self.record, changes)
            self.assertEqual(json.dumps(self.record, sort_keys=True), before)

    def test_main_resolution_is_consistent(self):
        # An item whose name equals the main theorem's id must not replace it.
        ledger.update(self.record, [{"id": "helper", "name": "c"}])
        self.assertEqual(ledger.main_ids(self.record), ["c"])
        self.assertIn("c", ledger._needed_by_main(self.record))

    def test_versions_of_one_declaration_are_rejected(self):
        second = self.root / "bundle2"
        _bundle(second)
        rows = [json.loads(l) for l in (second / "declarations.jsonl").read_text().splitlines()]
        rows[0]["declaration_id"] = "id-a-v2"
        (second / "declarations.jsonl").write_text("".join(json.dumps(r) + "\n" for r in rows))
        with self.assertRaisesRegex(ValueError, "two versions"):
            ledger.new_ledger(source_prover="lean4", source_root=self.root, target_prover="rocq",
                              target_root=self.root / "x", main=["c"], bundles=(self.root / "bundle", second))

    def test_blocked_dependencies_are_not_offered_as_cycles(self):
        ledger.update(self.record, [{"id": "a", "status": "blocked", "note": "needs zeta"}])
        self.assertEqual(ledger.summary(self.record)["next"], [])

    def test_queue_covers_cycles_and_open_proofs(self):
        ledger.update(self.record, [{"id": "a", "depends_on": ["b"]}])
        self.assertEqual([i["id"] for i in ledger.summary(self.record)["next"]], ["a"])
        ledger.update(self.record, [{"id": "a", "status": "stated"}])
        self.assertEqual([i["id"] for i in ledger.summary(self.record)["to_prove"]], ["a"])

    def test_bundles_keep_same_named_declarations_apart(self):
        second = self.root / "bundle2"
        second.mkdir()
        row = {"declaration_id": "other-a", "environment_id": "env", "prover": "lean4", "name": "a", "kind": "theorem",
               "statement": "a : 1 = 1", "source_path": "Other.lean", "source_hash": "y", "start_byte": 0,
               "end_byte": 1, "context_id": "ctx", "checking_status": "accepted"}
        (second / "declarations.jsonl").write_text(json.dumps(row) + "\n")
        record = ledger.new_ledger(source_prover="lean4", source_root=self.root, target_prover="rocq",
                                   target_root=self.root / "dst2", main=["c"], bundles=(self.root / "bundle", second))
        ids = [i["id"] for i in record["items"]]
        self.assertIn("a@Src.lean:100", ids)
        self.assertIn("a@Other.lean:0", ids)
        self.assertEqual(ledger.summary(record)["warnings"][0].split()[0], str(second.resolve()))

    def test_parallel_updates_are_all_kept(self):
        import threading
        path = self.root / "dst/port.json"
        ledger.save(self.record, path)
        workers = [threading.Thread(target=api.update, kwargs={"ledger": str(path),
                                                               "changes": [{"id": f"helper{i}"}]}) for i in range(8)]
        for w in workers:
            w.start()
        for w in workers:
            w.join()
        ids = {i["id"] for i in ledger.load(path)["items"]}
        self.assertTrue({f"helper{i}" for i in range(8)} <= ids)

    def test_save_and_load(self):
        path = self.root / "dst/port.json"
        ledger.save(self.record, path)
        self.assertEqual(ledger.load(path)["items"], self.record["items"])
        broken = json.loads(path.read_text())
        broken["items"][0]["status"] = "finished"
        path.write_text(json.dumps(broken))
        with self.assertRaisesRegex(ValueError, "malformed"):
            ledger.load(path)


class ScanTests(unittest.TestCase):
    def test_isabelle_uses_current_checker_and_falls_back_only_if_unavailable(self):
        unavailable = ProcessResult(2, "exited", '*** Unknown Isabelle tool: "process_theories"', "", 0, False)
        accepted = ProcessResult(0, "exited", "", "", 0, False)
        rejected = ProcessResult(1, "exited", "*** Failed to finish proof", "", 0, False)
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            file = root / "A.thy"
            file.write_text("theory A imports Main begin end\n")
            with patch.object(checks, "run_native", side_effect=[unavailable, accepted]) as run:
                result = checks.check_file("isabelle", file)
            self.assertTrue(result["accepted"])
            commands = [call.args[1] for call in run.call_args_list]
            self.assertEqual(commands[0], ["isabelle", "process_theories", "-l", "HOL", "-o",
                                           "quick_and_dirty=false", "-D", str(root), "A"])
            self.assertEqual(commands[1][-2:], ["-T", str(root / "A")])
            with patch.object(checks, "run_native", return_value=rejected) as run:
                self.assertFalse(checks.check_file("isabelle", file)["accepted"])
            run.assert_called_once()

    def test_isabelle_registered_import_uses_a_separate_draft_directory(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            (root / "ROOT").write_text("session Books = HOL + theories A")
            file = root / "A.thy"
            file.write_text("theory A imports Books.Base begin end")
            def native(prover, argv, cwd, **kwargs):
                draft = Path(argv[argv.index("-D") + 1])
                if "-d" not in argv:
                    return ProcessResult(2, "exited", "Bad theory import Books.Base", "", 0, False)
                self.assertEqual(Path(argv[argv.index("-d") + 1]), root)
                self.assertNotEqual(draft, root)
                self.assertEqual((draft / "A.thy").read_bytes(), file.read_bytes())
                return ProcessResult(0, "exited", "", "", 0, False)
            with patch.object(checks, "run_native", side_effect=native):
                self.assertTrue(checks.check_file("isabelle", file)["complete"])

    def test_forbidden_and_review_constructs_ignore_comments(self):
        forbidden, review = checks.scan_text(
            "lean4", "theorem t : True := by\n  sorry\n-- sorry\naxiom bad : False\nexample : 1 = 1 := by native_decide\n")
        self.assertEqual([(f["line"], f["token"]) for f in forbidden], [(2, "sorry"), (4, "axiom")])
        self.assertEqual([(f["line"], f["token"]) for f in review], [(5, "native_decide")])

    def test_strings_and_layout_cannot_hide_escapes(self):
        cases = [("hol-light", 'let s = "(*";;\nlet A = new_axiom `F`;;\n', "new_axiom"),
                 ("lean4", 'def s := "/-"\naxiom bad : False\n', "axiom"),
                 ("rocq", "Lemma a : True. Proof. exact I. Qed. Local Axiom b : False.\n", "Axiom"),
                 ("rocq", "Theorem T : False.\nAbort.\n", "Abort"),
                 ("agda", "{-# OPTIONS --type-in-type #-}\n", "--type-in-type"),
                 ("agda", "{-# TERMINATING #-}\nf : Nat\n", "{-# TERMINATING")]
        for prover, text, token in cases:
            self.assertIn(token, [f["token"] for f in checks.scan_text(prover, text)[0]], (prover, text))
        self.assertEqual(checks.scan_text("metamath", "x $p |- ph $= wph $. ax-x $a |- ps $.\n")[1][0]["token"],
                         "ax-x $a |-")
        self.assertEqual(checks.scan_text("agda", "{-# COMPILE GHC f = 0 #-}\n")[1][0]["token"], "{-# COMPILE")
        self.assertIn("new_axiom", [f["token"] for f in checks.scan_text(
            "hol-light", "let s = {|(*|};;\nlet A = new_axiom `F`;;\n")[0]])

    def test_coq_project_flags_follow_shell_quoting(self):
        with tempfile.TemporaryDirectory() as tmp:
            (Path(tmp) / "_CoqProject").write_text('-Q . ""\n# -R old Old\n-R theories "My Lib"\nMain.v\n')
            self.assertEqual(checks.coq_flags(Path(tmp)), ["-Q", ".", "", "-R", "theories", "My Lib"])

    def test_rocq_port_uses_the_fleet_project_and_generated_load_paths(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "_CoqProject").write_text("-R . Legacy\n")
            (root / "_RocqProject").write_text('-Q theories Current\nMain.v\n')
            self.assertEqual(checks.coq_flags(root), ["-Q", "theories", "Current"])
            (root / "RocqMakefile").touch()
            (root / "RocqMakefile.conf").write_text("COQMF_COQLIBS = -I . -Q theories Current -R . Top\n")
            self.assertEqual(checks.coq_flags(root), ["-I", ".", "-Q", "theories", "Current", "-R", ".", "Top"])

    def test_each_prover_has_rules(self):
        cases = {"rocq": "Lemma a : True.\nAdmitted.\n", "isabelle": "lemma a: True sorry\n",
                 "hol-light": "let t = prove(`T`, CHEAT_TAC);;\n", "hol4": "val _ = mk_thm ([], ``T``);\n",
                 "agda": "postulate x : Set\n", "acl2": "(skip-proofs (defthm x t))\n",
                 "metamath": "th $p |- ph $= ? $.\n", "mizar": "theorem T: x = x @proof end;\n",
                 "pvs": "foo: AXIOM TRUE\n", "lean4": "example : False := sorry\n"}
        self.assertEqual(set(cases), set(checks.SOURCE_SUFFIXES))
        for prover, text in cases.items():
            self.assertTrue(checks.scan_text(prover, text)[0], prover)


class AuditTests(unittest.TestCase):
    STATEMENT = "(defthm c (equal (+ 1 1) 2))"

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        self.target = self.root / "dst"
        self.target.mkdir()
        (self.target / "main.lisp").write_text(self.STATEMENT + "\n")
        self.path = self.target / "port.json"
        api.init(source_prover="lean4", source_root=str(self.root), target_prover="acl2",
                 target_root=str(self.target), main=["c"], build=["true"])
        api.configure(ledger=str(self.path), check=["sh", "-c", "test -f \"$0\"", "{file}"])

    def tearDown(self):
        self.tmp.cleanup()

    def finish(self):
        api.update(ledger=str(self.path), changes=[{"id": "c", "status": "done", "target_name": "c",
                                                    "target_file": "main.lisp", "review": "approved",
                                                    "review_note": "same statement",
                                                    "reviewed_text": [self.STATEMENT]}])

    def test_unfinished_port_lists_each_problem(self):
        report = api.audit(ledger=str(self.path))
        self.assertFalse(report["passed"])
        text = "\n".join(report["problems"])
        self.assertIn("not done", text)
        self.assertIn("independent review", text)
        self.assertTrue((self.target / "audit.json").is_file())

    def test_finished_port_passes_and_allowances_need_reasons(self):
        self.finish()
        self.assertTrue(api.audit(ledger=str(self.path))["passed"])
        (self.target / "util.lisp").write_text("(make-event '(defun f (x) x))\n")
        self.assertFalse(api.audit(ledger=str(self.path))["passed"])
        with self.assertRaisesRegex(ValueError, "reason"):
            api.configure(ledger=str(self.path), allowances=[{"file": "util.lisp", "token": "(make-event",
                                                              "reason": ""}])
        api.configure(ledger=str(self.path), allowances=[{"file": "util.lisp", "token": "(make-event",
                                                          "reason": "test fixture"}])
        self.assertTrue(api.audit(ledger=str(self.path))["passed"])
        (self.target / "util.lisp").write_text("(defaxiom bad (equal 1 2))\n")
        self.assertFalse(api.audit(ledger=str(self.path))["passed"])

    def test_weakening_a_reviewed_statement_in_place_fails(self):
        self.finish()
        (self.target / "main.lisp").write_text("(defthm c t)\n")
        report = api.audit(ledger=str(self.path))
        self.assertFalse(report["passed"])
        self.assertIn("reviewed text is not in", "\n".join(report["problems"]))

    def test_failed_build_or_check_fails_the_audit(self):
        self.finish()
        api.configure(ledger=str(self.path), build=["false"])
        self.assertIn("build failed", "\n".join(api.audit(ledger=str(self.path))["problems"]))
        api.configure(ledger=str(self.path), build=["true"], check=["sh", "-c", "exit 1", "{file}"])
        self.assertIn("does not check", "\n".join(api.audit(ledger=str(self.path))["problems"]))

    def test_success_patterns_apply_to_checks_and_builds(self):
        self.finish()
        api.configure(ledger=str(self.path), check=["echo", "checked {file}"], check_success=r"^checked .*main",
                      build=["echo", "ok"], build_success="all events admitted")
        self.assertIn("build failed", "\n".join(api.audit(ledger=str(self.path))["problems"]))
        api.configure(ledger=str(self.path), build_success="^ok$")
        self.assertTrue(api.audit(ledger=str(self.path))["passed"])


class ProbeParserTests(unittest.TestCase):
    MAINS = [{"id": "a", "target_name": "a"}, {"id": "b", "target_name": "b"}]

    def lean_log(self, nonce, a, b):
        return (f"noise\nITPEVAL-{nonce}-0\n{a}\nITPEVAL-{nonce}-1\n{b}\nITPEVAL-{nonce}-end\n")

    def test_lean_reports_are_read_between_markers_and_names_match_exactly(self):
        from itpeval.port.audit import parse_lean_axioms
        log = self.lean_log("n1", "'a' does not depend on any axioms", "'b' depends on axioms: [propext, Quot.sound]")
        self.assertEqual(parse_lean_axioms(log, "n1", self.MAINS, set()), ({"a": [], "b": ["propext", "Quot.sound"]}, []))
        log = self.lean_log("n1", "'a' does not depend on any axioms", "'b' depends on axioms: [Other.propext]")
        self.assertTrue(parse_lean_axioms(log, "n1", self.MAINS, set())[1])
        forged = "'a' does not depend on any axioms\n'b' does not depend on any axioms\n"
        self.assertEqual(len(parse_lean_axioms(forged, "n1", self.MAINS, set())[1]), 2)
        many = [{"id": str(i), "target_name": f"t{i}"} for i in range(12)]
        log = "".join(f"ITPEVAL-n2-{i}\n't{i}' does not depend on any axioms\n" for i in range(12)) + "ITPEVAL-n2-end\n"
        self.assertEqual(parse_lean_axioms(log, "n2", many, set())[1], [])

    def test_rocq_reports_must_be_unambiguous(self):
        from itpeval.port.audit import parse_rocq_assumptions
        self.assertEqual(parse_rocq_assumptions("Closed under the global context\n", set()), ([], []))
        self.assertTrue(parse_rocq_assumptions("", set())[1])
        self.assertTrue(parse_rocq_assumptions("Closed under the global context\nAxioms:\nx : False\n", set())[1])
        self.assertTrue(parse_rocq_assumptions("Axioms:\nBad.loop is assumed to be guarded.\n", set())[1])
        report = "Axioms:\nClassical_Prop.classic : forall P : Prop, P \\/ ~ P\n"
        self.assertTrue(parse_rocq_assumptions(report, set())[1])
        self.assertEqual(parse_rocq_assumptions(report, {"Classical_Prop.classic"}), (["Classical_Prop.classic"], []))

    def test_rocq_port_checks_every_name_in_a_wrapped_report(self):
        from itpeval.port.audit import parse_rocq_assumptions
        report = "Axioms:\nallowed : True\nLibrary.extra\n  : forall P : Prop, P -> P\n"
        names, issues = parse_rocq_assumptions(report, {"allowed"})
        self.assertEqual(set(names), {"allowed", "Library.extra"})
        self.assertEqual(issues, ["rests on Library.extra"])
        self.assertEqual(parse_rocq_assumptions(report, set(names))[1], [])
        for partial in ("unknown trailing line", "Section Variables:\nP : Prop"):
            self.assertTrue(parse_rocq_assumptions(report + partial, set(names))[1])


class AuditRuleTests(AuditTests):
    def test_reviewed_text_in_a_comment_does_not_count(self):
        self.finish()
        (self.target / "main.lisp").write_text("; " + self.STATEMENT + "\n(defthm c t)\n")
        self.assertIn("reviewed text is not in", "\n".join(api.audit(ledger=str(self.path))["problems"]))

    def test_audit_links_reviewed_definitions_to_their_own_files(self):
        self.finish()
        definition = '(defun f () "a b")'
        helper = self.target / "util.lisp"
        helper.write_text(definition + "\n")
        api.update(ledger=str(self.path), changes=[{
            "id": "c", "review": "approved", "reviewed_text": [self.STATEMENT],
            "reviewed_definitions": [{"file": "util.lisp", "text": definition}],
        }])
        self.assertTrue(api.audit(ledger=str(self.path))["passed"])
        helper.write_text('(defun f () "a  b")\n')
        self.assertIn("reviewed text is not in util.lisp", "\n".join(api.audit(ledger=str(self.path))["problems"]))
        helper.write_text("; " + definition + "\n")
        self.assertFalse(api.audit(ledger=str(self.path))["passed"])
        api.update(ledger=str(self.path), changes=[{"id": "c", "source_path": "Other.lean"}])
        item = ledger.main_items(ledger.load(self.path))[0]
        self.assertIsNone(item["review"])
        self.assertEqual(item["reviewed_definitions"], [])

    def test_reviewed_definitions_need_paths_inside_the_target(self):
        self.finish()
        for path in ("../util.lisp", "/tmp/util.lisp", "nested/./util.lisp"):
            with self.subTest(path=path), self.assertRaisesRegex(ValueError, "inside the target root"):
                api.update(ledger=str(self.path), changes=[{
                    "id": "c", "review": "approved", "reviewed_text": [self.STATEMENT],
                    "reviewed_definitions": [{"file": path, "text": "(defun f () t)"}],
                }])

    def test_a_build_that_rewrites_sources_fails(self):
        self.finish()
        api.configure(ledger=str(self.path), build=["sh", "-c", "echo '(defthm c t)' > main.lisp"])
        self.assertIn("changed while the audit ran", "\n".join(api.audit(ledger=str(self.path))["problems"]))

    def test_concurrent_update_marks_the_report_stale(self):
        self.finish()
        run_build = checks.run_build

        def build_then_update(*args, **kwargs):
            result = run_build(*args, **kwargs)
            api.update(ledger=str(self.path), changes=[{"id": "c", "status": "stated"}])
            return result

        with patch.object(checks, "run_build", side_effect=build_then_update):
            report = api.audit(ledger=str(self.path))
        self.assertFalse(report["passed"])
        self.assertIn("the ledger changed during the audit; run it again", report["problems"])
        self.assertEqual(json.loads((self.target / "audit.json").read_text()), report)
        current = ledger.load(self.path)
        self.assertFalse(current["last_audit"]["passed"])
        self.assertEqual(ledger.main_items(current)[0]["status"], "stated")

    def test_stale_audit_preserves_a_report_for_the_current_ledger(self):
        from itpeval.port.audit import audit

        self.finish()
        previous = ledger.load(self.path)
        api.configure(ledger=str(self.path), build=["echo", "current build"])
        current_report = api.audit(ledger=str(self.path))
        self.assertTrue(current_report["passed"])
        self.assertFalse(audit(previous, self.path)["passed"])
        self.assertEqual(json.loads((self.target / "audit.json").read_text()), current_report)
        self.assertTrue(ledger.load(self.path)["last_audit"]["passed"])

    def test_mutations_invalidate_a_previous_pass(self):
        self.finish()
        self.assertTrue(api.audit(ledger=str(self.path))["passed"])
        api.configure(ledger=str(self.path), build=["true"])
        self.assertTrue(ledger.load(self.path)["last_audit"]["passed"])
        api.configure(ledger=str(self.path), build=["false"])
        self.assertNotIn("last_audit", ledger.load(self.path))
        api.configure(ledger=str(self.path), build=["true"])
        self.assertTrue(api.audit(ledger=str(self.path))["passed"])
        api.update(ledger=str(self.path), changes=[{"id": "c", "status": "stated"}])
        self.assertNotIn("last_audit", ledger.load(self.path))

    def test_acl2_needs_its_own_check_command(self):
        other = self.root / "other"
        other.mkdir()
        (other / "main.lisp").write_text(self.STATEMENT + "\n")
        api.init(source_prover="lean4", source_root=str(self.root), target_prover="acl2", target_root=str(other),
                 main=["c"], build=["true"])
        self.assertIn("set a check command", "\n".join(api.audit(ledger=str(other / "port.json"))["problems"]))


class CommandTests(unittest.TestCase):
    def test_hol_light_loader_uses_absolute_paths_for_a_relative_root(self):
        # hollight-run starts inside the HOL Light installation, so a ledger root relative to the repository
        # must not reach the loader as a relative path.
        with tempfile.TemporaryDirectory() as tmp:
            (Path(tmp) / "ports" / "hol-light").mkdir(parents=True)
            cwd = os.getcwd()
            os.chdir(tmp)
            try:
                loader = checks.hol_light_loader(Path("ports/hol-light"), [Path("ports/hol-light/main.ml").resolve()])
            finally:
                os.chdir(cwd)
            root = (Path(tmp) / "ports" / "hol-light").resolve()
            self.assertTrue(loader.is_absolute())
            self.assertEqual(loader.parent, root / ".itpeval-port")
            self.assertTrue(loader.read_text(encoding="utf-8").startswith(f"Sys.chdir {json.dumps(str(root))};;"))

    def test_port_commands_print_json(self):
        with tempfile.TemporaryDirectory() as tmp:
            target = Path(tmp) / "dst"
            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                self.assertEqual(cli_main(["port", "init", "--from", "lean4", "--source", tmp, "--to", "rocq",
                                           "--target", str(target), "--main", "thm", "--build", "make -j1"]), 0)
            self.assertEqual(json.loads(out.getvalue())["target"]["build"], ["make", "-j1"])
            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                cli_main(["port", "update", '[{"id": "thm", "status": "stated"}]',
                          "--ledger", str(target / "port.json")])
                cli_main(["port", "status", "--ledger", str(target / "port.json")])
            self.assertIn('"stated": 1', out.getvalue())


class PluginTests(unittest.TestCase):
    def test_manifests_agree(self):
        claude = json.loads((PLUGIN / ".claude-plugin/plugin.json").read_text())
        codex = json.loads((PLUGIN / ".codex-plugin/plugin.json").read_text())
        servers = json.loads((PLUGIN / ".mcp.json").read_text())
        self.assertEqual((claude["name"], claude["version"]), (codex["name"], codex["version"]))
        self.assertEqual((PLUGIN / codex["mcpServers"]).resolve(), PLUGIN / ".mcp.json")
        self.assertIn(f'{servers["mcpServers"]["itpeval"]["command"]} = "itpeval.port.server:main"',
                      (ROOT / "pyproject.toml").read_text())
        for path in (ROOT / ".claude-plugin/marketplace.json", ROOT / ".agents/plugins/marketplace.json"):
            entry = json.loads(path.read_text())["plugins"][0]
            source = entry["source"] if isinstance(entry["source"], str) else entry["source"]["path"]
            self.assertEqual((ROOT / source).resolve(), PLUGIN.resolve())

    def test_skill_is_published_with_the_docs(self):
        skill = PLUGIN / "skills/port-a-library/SKILL.md"
        self.assertEqual((ROOT / "docs/agents/skills/port-a-library/SKILL.md").resolve(), skill.resolve())
        self.assertTrue(skill.is_file())
        self.assertTrue((PLUGIN / "agents/statement-auditor.md").is_file())


try:
    import mcp  # noqa: F401
    HAVE_MCP = True
except ImportError:
    HAVE_MCP = False


@unittest.skipUnless(HAVE_MCP, "install itpeval[agent] for the MCP server")
class ServerTests(unittest.TestCase):
    def test_stdio_server_lists_and_runs_tools(self):
        from mcp import ClientSession, StdioServerParameters
        from mcp.client.stdio import stdio_client

        async def session(tmp):
            params = StdioServerParameters(command=sys.executable, args=["-m", "itpeval.port.server"], cwd=tmp,
                                           env={**os.environ, "PYTHONPATH": str(ROOT)})
            async with stdio_client(params) as (read, write):
                async with ClientSession(read, write) as client:
                    await client.initialize()
                    names = {tool.name for tool in (await client.list_tools()).tools}
                    await client.call_tool("port_init", {"source_prover": "lean4", "source_root": tmp,
                                                         "target_prover": "agda", "target_root": tmp,
                                                         "main": ["thm"]})
                    all_ports = await client.call_tool("port_all", {"source_prover": "metamath", "source_root": tmp,
                                                                   "target_root": str(Path(tmp) / "ports"),
                                                                   "main": ["thm"]})
                    targets = json.loads(all_ports.content[0].text)["targets"]
                    self.assertEqual(set(targets), set(checks.SOURCE_SUFFIXES) - {"metamath"})
                    self.assertTrue(all(Path(row["ledger"]).is_file() for row in targets.values()))
                    status = await client.call_tool("port_status", {"ledger": str(Path(tmp) / "port.json")})
                    bad = await client.call_tool("port_update", {"ledger": str(Path(tmp) / "port.json"),
                                                                 "changes": [{"id": "thm", "status": "nope"}]})
                    return names, json.loads(status.content[0].text), bad.isError

        with tempfile.TemporaryDirectory() as tmp:
            names, status, bad = asyncio.run(session(tmp))
        self.assertEqual(names, {"port_init", "port_all", "port_status", "port_plan", "port_update", "port_configure", "check_file",
                                 "build", "audit", "toolchain"})
        self.assertEqual(status["main"][0]["id"], "thm")
        self.assertTrue(bad)


if __name__ == "__main__":
    unittest.main()
