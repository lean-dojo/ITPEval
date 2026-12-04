import json
import os
import sys
import tempfile
import unittest
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

from itpeval.backends.registry import curated_project, get_backend
from itpeval.cli import lib
from itpeval.cli.toolchains import _probe
from itpeval.environments import prepare_project
from itpeval.environments.toolchains import _query
from itpeval.extraction import ExtractionError, extract_project
from itpeval.itp import run_itp


class CliRunDirectories(unittest.TestCase):
    def test_simultaneous_runs_get_separate_metadata(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            with patch.object(lib, "RUNS_ROOT", root), patch.object(lib, "utc_timestamp", return_value="same-second"):
                with ThreadPoolExecutor(12) as pool:
                    paths = list(pool.map(lambda n: lib.create_run_dir("check", root, str(n)), range(40)))
            self.assertEqual(len(set(paths)), 40)
            for n, path in enumerate(paths):
                self.assertEqual(json.loads((path / "meta.json").read_bytes())["task"], str(n))


class ToolchainPrerequisites(unittest.TestCase):
    def test_toolchain_query_handles_unicode_help_under_an_ascii_parent_locale(self):
        code = ("import locale, sys; locale.setlocale(locale.LC_CTYPE, ''); "
                "sys.stdout.reconfigure(encoding=locale.nl_langinfo(locale.CODESET)); "
                "print('--no-write-interfaces: Setω')")
        with patch.dict(os.environ, LC_ALL="C", LANG="C"):
            output = _query([sys.executable, "-c", code], Path.cwd())
        self.assertEqual(output, "--no-write-interfaces: Setω")

    def test_toolchain_query_preserves_native_failure_diagnostics(self):
        code = "import sys; sys.stderr.write('native probe failed\\n'); sys.exit(1)"
        with self.assertRaisesRegex(ValueError, "native probe failed"):
            _query([sys.executable, "-c", code], Path.cwd())

    def test_bundled_lean_sample_rejects_an_unmatched_compiler_before_extraction(self):
        from itpeval.cli.main import build_parser
        from itpeval.cli.projects import _dataset

        args = build_parser().parse_args(["dataset", "lean4", "--output", "unused"])
        prepared = SimpleNamespace(build={"version": "Lean (version 4.29.0-rc8, fixture)"})
        with (patch("itpeval.cli.projects.prepare_project", return_value=prepared),
              patch("itpeval.corpus.datasets.export_dataset") as export):
            with self.assertRaisesRegex(ValueError, "bundled Lean/Mathlib sample.*--project"):
                _dataset(args)
            export.assert_not_called()

    def test_version_success_does_not_hide_missing_workflow_requirements(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            project = root / "project"
            project.mkdir()
            (project / "source").write_text("fixture")
            for prover, name, missing in (("agda", "agda", "--no-write-interfaces"),
                                          ("rocq", "rocq", "coqidetop")):
                with self.subTest(prover=prover):
                    launcher = root / prover / "bin" / name
                    launcher.parent.mkdir(parents=True)
                    launcher.write_text("#!/bin/sh\necho 'fixture version'\n")
                    launcher.chmod(0o755)
                    version = SimpleNamespace(stdout="fixture version", stderr="", outcome="exited", returncode=0)
                    with patch("itpeval.cli.toolchains.run_process", return_value=version):
                        result = _probe(prover, root, 2)
                    self.assertEqual(result["status"], "unavailable")
                    self.assertIn(missing, result["detail"])
                    prepared = SimpleNamespace(spec=SimpleNamespace(prover=prover), prefix=root,
                                               project=project, environment_id="fixture", validate=lambda: None)
                    with patch(f"itpeval.extraction.{prover}.extract") as native:
                        with self.assertRaisesRegex(ExtractionError, missing):
                            extract_project(prepared, "source", root / "out")
                        native.assert_not_called()
                    if prover == "agda":
                        launcher.write_text("#!/bin/sh\necho --no-write-interfaces\n")
                    else:
                        helper = launcher.with_name("coqidetop")
                        helper.write_text("#!/bin/sh\nexit 0\n")
                        helper.chmod(0o755)
                    with patch("itpeval.cli.toolchains.run_process", return_value=version):
                        self.assertEqual(_probe(prover, root, 2)["status"], "available")


@unittest.skipUnless(os.environ.get("ITPEVAL_REAL_METAMATH"), "requires native Metamath")
class BackendInterface(unittest.TestCase):
    def test_locked_project_through_registry(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            env = prepare_project("metamath", curated_project("metamath"), prefix=lib.default_prefix(), cache=root)
            backend = get_backend("metamath")
            task = backend.build_task(env)
            result = backend.inspect_declarations(env, task.artifact.entrypoint, root / "bundles")
            self.assertGreater(result.report["declarations"], 1)
            session = backend.open_document(task, prepared=env)
            handle, evidence = session.submit(session.handle, task.allowed_edits[0])
            self.assertTrue(evidence.task_success, evidence.stderr)
            self.assertEqual(evidence.artifact_id, session.finalize(handle).artifact_id)
            original = run_itp(task=task, candidate=task.allowed_edits[0], prepared=env)
            self.assertEqual((original.task_success, original.artifact_id), (True, evidence.artifact_id))
            with self.assertRaisesRegex(ValueError, "own artifact"):
                run_itp(task=task, candidate=task.allowed_edits[0], prepared=env, timeout_s=1)
            with self.assertRaisesRegex(ValueError, "another backend"):
                get_backend("mizar").open_document(task, prepared=env)
