from __future__ import annotations

import io
import os
import sys
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

from itpeval.backends.registry import prover_ids
from itpeval.languages import EXTENSION
from itpeval.cli.main import main
from itpeval.runtime.process import ProcessResult


# Fixed drafts exercise every native statement format with reproducible inputs.
DRAFTS = {
    "lean4": "theorem claim (n : Nat) : n = n := by sorry",
    "rocq": "Theorem claim : forall n : nat, n = n. Admitted.",
    "isabelle": 'theory Claim imports Main\nbegin\nlemma claim: "(x::nat) = x" sorry\nend',
    "hol-light": "let claim = `!(x:num). x = x`;;",
    "hol4": "val claim = ``!x:num. x = x``;",
    "acl2": '(in-package "ACL2")\n(defun claim (x) (equal x x))\n(value-triple :itpeval-statement-checked)\n:q',
    "agda": "module Claim where\nopen import Agda.Builtin.Equality\nClaimType : Set₁\n"
            "ClaimType = (A : Set) (x : A) → x ≡ x",
    "metamath": "$c term |- = $.\n$v x $.\nvx $f term x $.\nclaim $a |- x = x $.",
    "mizar": "environ\nbegin\n::$P-\ntheorem for x being set holds x = x\nproof\nend;\n::$P+",
    "pvs": "Reflexivity: THEORY\nBEGIN\n  reflexive_prop: bool = (FORALL (x: nat): x = x)\nEND Reflexivity",
}
BAD_DRAFTS = {
    "lean4": "theorem claim : missing_type := by sorry",
    "rocq": "Theorem claim : missing_type. Admitted.",
    "isabelle": 'theory Claim imports Main\nbegin\nlemma claim: "(True ::" sorry\nend',
    "hol-light": "let claim = `(x:num) =`;;",
    "hol4": "val claim = ``(x:num) =``;",
    "acl2": DRAFTS["acl2"].replace("(equal x x)", "(unknown-function x)"),
    "agda": "module Claim where\nClaimType : Set\nClaimType = MissingType",
    "metamath": "$c |- $.\nclaim $a |- undeclared $.",
    "mizar": DRAFTS["mizar"].replace("holds x = x", "holds x ="),
    "pvs": DRAFTS["pvs"].replace("x = x", "x = missing_constant"),
}


class FormalizeTests(unittest.TestCase):
    def test_every_registered_prover_generates_and_rechecks_without_another_call(self):
        self.assertEqual(set(prover_ids()), set(EXTENSION))
        self.assertEqual(set(prover_ids()), set(DRAFTS))
        with tempfile.TemporaryDirectory() as tmp:
            claim = Path(tmp) / "Claim.txt"
            claim.write_text("Equality is reflexive.\n")
            for prover, draft in DRAFTS.items():
                with self.subTest(prover=prover), patch("itpeval.statements.translate", return_value=draft) as generate, \
                        patch("itpeval.statements.execute_checker", return_value=ProcessResult(
                            0, "exited", ":ITPEVAL-STATEMENT-CHECKED", "", 0, False)) as check, redirect_stdout(io.StringIO()):
                    self.assertEqual(main(["formalize", prover, str(claim)]), 0)
                    saved = claim.with_suffix(EXTENSION[prover])
                    self.assertEqual(saved.read_text(), draft + "\n")
                    self.assertEqual(generate.call_args.kwargs["user_prompt"], claim.read_text())
                    self.assertEqual(check.call_args.args[2]["ITPEVAL_OPERATION"], "statement")
                    with redirect_stderr(io.StringIO()), self.assertRaises(SystemExit):
                        main(["formalize", prover, str(claim)])
                    self.assertEqual(main(["formalize", prover, "--check", str(saved)]), 0)
                    generate.assert_called_once()
                    self.assertEqual(check.call_count, 2)

    def test_inline_claim_uses_the_same_generation_and_check(self):
        with tempfile.TemporaryDirectory() as tmp, redirect_stdout(io.StringIO()):
            dest = Path(tmp) / "rh.mm"
            with patch("itpeval.statements.translate", return_value=DRAFTS["metamath"]) as model, \
                    patch("itpeval.statements.execute_checker", return_value=ProcessResult(0, "exited", "", "", 0, False)):
                self.assertEqual(main(["formalize", "metamath", "--text", "Equality is reflexive.", "--output", str(dest)]), 0)
                self.assertEqual(model.call_args.kwargs["user_prompt"], "Equality is reflexive.")
                self.assertEqual(dest.read_text(), DRAFTS["metamath"] + "\n")

    def test_default_model_uses_the_current_messages_api(self):
        def create(*, model, max_tokens, system, messages):
            self.assertEqual(model, "claude-sonnet-4-6")
            self.assertEqual(messages, [{"role": "user", "content": "Equality is reflexive."}])
            return SimpleNamespace(content=[SimpleNamespace(text=DRAFTS["metamath"])])

        def client(*, api_key):
            self.assertEqual(api_key, "local-test-key")
            return SimpleNamespace(messages=SimpleNamespace(create=create))

        sdk = SimpleNamespace(Anthropic=client)
        with tempfile.TemporaryDirectory() as tmp, redirect_stdout(io.StringIO()):
            args = ["formalize", "metamath", "--text", "Equality is reflexive.", "--output", str(Path(tmp) / "r.mm")]
            ok = ProcessResult(0, "exited", "", "", 0, False)
            with patch.dict(sys.modules, {"anthropic": sdk}), \
                    patch.dict(os.environ, {"ANTHROPIC_API_KEY": "local-test-key", "ITPEVAL_MODEL": ""}), \
                    patch("itpeval.drafting.transport._ensure_loaded"), \
                    patch("itpeval.statements.execute_checker", return_value=ok) as native:
                self.assertEqual(main(args), 0)
            self.assertNotIn("ANTHROPIC_API_KEY", native.call_args.args[2])

    def test_checker_reads_verbatim_isabelle_source(self):
        with tempfile.TemporaryDirectory() as tmp, redirect_stdout(io.StringIO()), redirect_stderr(io.StringIO()):
            source = Path(tmp) / "Claim.thy"
            source.write_text(DRAFTS["isabelle"].replace(" sorry", "\n  by sorry"))

            def observe(script, work, env, **kwargs):
                self.assertEqual((work / "Claim.thy").read_bytes(), source.read_bytes())
                return ProcessResult(1, "exited", "", "bad placeholder", 0, False)

            with patch("itpeval.statements.execute_checker", side_effect=observe):
                self.assertEqual(main(["formalize", "isabelle", "--check", str(source)]), 1)

    def test_rejected_draft_is_editable_and_provider_failure_creates_no_file(self):
        with tempfile.TemporaryDirectory() as tmp, redirect_stdout(io.StringIO()), redirect_stderr(io.StringIO()):
            claim = Path(tmp) / "My claim.txt"
            claim.write_text("Some theorem.")
            output = Path(tmp) / "out/Thm.mm"
            args = ["formalize", "metamath", str(claim), "--output", str(output)]
            with patch("itpeval.statements.translate", side_effect=RuntimeError("offline")), self.assertRaises(SystemExit):
                main(args)
            self.assertFalse(output.exists())
            with patch("itpeval.statements.translate", return_value="```mm\n$c a $.\n```"), \
                    patch("itpeval.statements.execute_checker") as native:
                self.assertEqual(main(args), 1)
                self.assertEqual(output.read_text(), "$c a $.\n")
                native.assert_not_called()

    @unittest.skipUnless(os.getenv("ITPEVAL_TEST_FORMALIZE_NATIVE"), "requires all ten installed native provers")
    def test_all_native_provers_accept_and_reject_statement_drafts(self):
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            claim = directory / "Claim.txt"
            claim.write_text("Equality is reflexive.")
            for prover, draft in DRAFTS.items():
                with self.subTest(prover=prover), patch("itpeval.statements.translate", return_value=draft):
                    saved = claim.with_suffix(EXTENSION[prover])
                    logs = io.StringIO()
                    with redirect_stderr(logs):
                        self.assertEqual(main(["formalize", prover, str(claim)]), 0, logs.getvalue())
                        saved.write_text(BAD_DRAFTS[prover])
                        self.assertEqual(main(["formalize", prover, "--check", str(saved)]), 1, logs.getvalue())
                        self.assertIn("Native statement check failed", logs.getvalue())
                    print(f"Native positive and negative controls passed for {prover}", flush=True)
