"""Cross-prover routing, independent retries, and the local chat protocol."""
import io
import json
import os
import tempfile
import threading
import unittest
from concurrent.futures import ThreadPoolExecutor
from contextlib import redirect_stderr, redirect_stdout
from http.server import BaseHTTPRequestHandler, HTTPServer
from pathlib import Path
from unittest.mock import patch

from itpeval.drafting.formats import PROVER_DISPLAY
from itpeval.drafting.models import drafting_model
from itpeval.cli.main import main
from itpeval.languages import EXTENSION, PROVERS
from itpeval.port.all_targets import port_all
from itpeval.tests.test_formalize import BAD_DRAFTS, DRAFTS


class PortAllTests(unittest.TestCase):
    def test_every_source_gets_the_other_nine_and_keeps_progress(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for source in PROVERS:
                with self.subTest(source=source):
                    project = root / source
                    project.mkdir()
                    kwargs = dict(source_prover=source, source_root=str(project), main=["thm"])
                    report = port_all(**kwargs)
                    self.assertTrue(report["ok"])
                    self.assertEqual(set(report["targets"]), set(PROVERS) - {source})
                    for target, row in report["targets"].items():
                        data = json.loads(Path(row["ledger"]).read_text())
                        self.assertEqual((data["source"]["prover"], data["target"]["prover"]), (source, target))
                    path = Path(next(iter(report["targets"].values()))["ledger"])
                    original = path.read_bytes()
                    self.assertEqual(port_all(**kwargs), report)
                    self.assertEqual(path.read_bytes(), original)
                    changed = port_all(**{**kwargs, "main": ["other"]})
                    self.assertFalse(changed["ok"])
                    self.assertEqual(path.read_bytes(), original)

    def test_failure_stays_with_its_target_and_an_edit_survives_a_retry(self):
        with tempfile.TemporaryDirectory() as directory:
            project = Path(directory) / "lean"
            project.mkdir()
            source = project / "Original.lean"
            source.write_text("theorem claim : 1 = 1 := rfl")
            kwargs = dict(source_prover="lean4", source_root=str(project), main=["claim"], draft=source.name,
                          model="tiny-model", base_url="http://localhost:7777/v1")

            def generate(target, text, file, config, **options):
                if target == "pvs":
                    raise ValueError("the model failed")
                file.write_text(DRAFTS[target])

            with patch("itpeval.port.all_targets.write_draft", side_effect=generate), \
                    patch("itpeval.port.all_targets.statement_error", return_value=None):
                report = port_all(**kwargs)
            self.assertFalse(report["ok"])
            self.assertEqual(report["targets"]["pvs"]["status"], "failed")
            row = report["targets"]["metamath"]
            self.assertEqual(row["statement"], "accepted")
            Path(row["file"]).write_text("my edited statement")
            with patch("itpeval.port.all_targets.write_draft") as draft, \
                    patch("itpeval.port.all_targets.statement_error", return_value=None):
                self.assertTrue(port_all(**kwargs)["ok"])
                self.assertEqual([call.args[0] for call in draft.call_args_list], ["pvs"])
                self.assertEqual(Path(row["file"]).read_text(), "my edited statement")
                source.write_text("theorem changed : True := trivial")
                self.assertFalse(port_all(**kwargs)["ok"])
                self.assertEqual(draft.call_count, 1)

    def test_single_translation_selects_the_named_declaration(self):
        with tempfile.TemporaryDirectory() as tmp:
            source = Path(tmp) / "Original.lean"
            source.write_text("theorem chosen : True := trivial")
            output = Path(tmp) / "Renamed.mm"
            with patch("itpeval.statements.translate", return_value=DRAFTS["metamath"]) as model, \
                    patch("itpeval.cli.formalize.statement_error", return_value=None), redirect_stdout(io.StringIO()):
                args = ["formalize", "metamath", "--from", "lean4", str(source), "--main", "chosen",
                        "--output", str(output), "--base-url", "http://localhost:8000/v1", "--model", "mine",
                        "--max-tokens", "123"]
                self.assertEqual(main(args), 0)
            request = model.call_args.kwargs
            self.assertIn('"chosen"', request["user_prompt"])
            self.assertIn(source.read_text(), request["user_prompt"])
            self.assertEqual(request["max_tokens"], 123)
            self.assertEqual(output.read_text().strip(), DRAFTS["metamath"])

    def test_two_agents_open_the_same_ports(self):
        with tempfile.TemporaryDirectory() as directory:
            kwargs = dict(source_prover="pvs", source_root=directory, main=["x"],
                          target_root=str(Path(directory) / "ports"))
            with ThreadPoolExecutor(max_workers=2) as workers:
                jobs = [workers.submit(port_all, **kwargs) for _ in range(2)]
                reports = [job.result() for job in jobs]
            self.assertTrue(reports[0]["ok"])
            self.assertEqual(*reports)
            broken = Path(reports[0]["targets"]["lean4"]["ledger"])
            for malformed in ('{"schema_version": 1}', '[]'):
                broken.write_text(malformed)
                resumed = port_all(**kwargs)
                self.assertEqual([p for p, r in resumed["targets"].items() if r["status"] == "failed"], ["lean4"])

    def test_local_model_requires_its_own_server_id(self):
        with patch.dict(os.environ, {"ITPEVAL_MODEL": "", "ITPEVAL_BASE_URL": "http://localhost:8000/v1"}):
            with self.assertRaisesRegex(ValueError, "model ID"):
                drafting_model()
            with self.assertRaises(ValueError):
                drafting_model("tiny", "file:///tmp/chat")
            config = drafting_model("local/research:Q4")
            self.assertEqual(config["id"], "local/research:Q4")

    @unittest.skipUnless(os.getenv("ITPEVAL_TEST_FORMALIZE_NATIVE"), "requires nine native target provers")
    def test_local_http_to_nine_native_targets(self):
        calls = []

        class Server(BaseHTTPRequestHandler):
            def do_POST(self):
                request = json.loads(self.rfile.read(int(self.headers["Content-Length"])))
                calls.append((self.path, self.headers.get("Authorization"), request))
                end = request["messages"][-1]["content"].splitlines()[-1]
                target = next(k for k, v in PROVER_DISPLAY.items() if end == f"=== {v} statement ===")
                text = BAD_DRAFTS[target] if target == "metamath" else DRAFTS[target]
                text = text.replace("theory Claim ", "theory Ported ").replace("module Claim where", "module Ported where")
                body = json.dumps({"choices": [{"message": {"content": text}}]}).encode()
                self.send_response(200)
                self.end_headers()
                self.wfile.write(body)

            def log_message(self, *args):
                pass

        server = HTTPServer(("127.0.0.1", 0), Server)
        self.addCleanup(server.server_close)
        with tempfile.TemporaryDirectory() as tmp:
            thread = threading.Thread(target=server.serve_forever, daemon=True)
            thread.start()
            self.addCleanup(thread.join)
            self.addCleanup(server.shutdown)
            root = Path(tmp)
            source = root / "original"
            source.mkdir()
            claim = "theorem claim (n : Nat) : n = n := rfl"
            (source / "Original.lean").write_text(claim)
            args = ["port", "all", "--from", "lean4", "--main", "claim", "--source", str(source),
                    "--target", str(root / "ports"), "--draft", "Original.lean",
                    "--base-url", f"http://127.0.0.1:{server.server_port}/v1", "--model", "local/test-model"]
            output = io.StringIO()
            with patch.dict(os.environ, {"ANTHROPIC_API_KEY": "private", "ITPEVAL_API_KEY": "endpoint-only"}), \
                    redirect_stdout(output), redirect_stderr(io.StringIO()):
                self.assertEqual(main(args), 1)
            rows = json.loads(output.getvalue())["targets"]
            self.assertEqual(set(rows), set(PROVERS) - {"lean4"})
            for prover, row in rows.items():
                self.assertEqual(row["statement"], "rejected" if prover == "metamath" else "accepted", row)
                self.assertEqual(Path(row["file"]).suffix, EXTENSION[prover])
            self.assertEqual(len(calls), 9)
            for path, auth, request in calls:
                self.assertEqual(path, "/v1/chat/completions")
                self.assertEqual(auth, "Bearer endpoint-only")
                self.assertEqual(request["model"], "local/test-model")
                self.assertIn(claim, request["messages"][-1]["content"])
