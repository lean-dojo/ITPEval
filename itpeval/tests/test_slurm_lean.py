"""Opt-in two-node integration test on shared storage and stable Lean 4.36.0."""
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest


@unittest.skipUnless(os.environ.get("ITPEVAL_TEST_SLURM_DIR"), "requires a shared directory and a two-node Slurm job")
class DistributedLeanBuild(unittest.TestCase):
    def test_cold_incremental_and_failure(self):
        from itpeval.backends.lean4.slurm import PIN, toolchain
        from itpeval.cli.lib import default_prefix
        with tempfile.TemporaryDirectory(dir=os.environ["ITPEVAL_TEST_SLURM_DIR"]) as workspace:
            project = Path(workspace) / "project"
            modules = project / "Proofs"
            modules.mkdir(parents=True)
            (project / "lean-toolchain").write_text(PIN + "\n")
            root = toolchain(project, None, default_prefix())
            (project / "lakefile.lean").write_text(
                "import Lake\nopen Lake DSL\npackage proofs\n@[default_target] lean_lib Proofs where\n"
                "  leanOptions := #[⟨`compiler.postponeCompile, true⟩]\n")
            names = [f"P{i}" for i in range(12)]
            for name in names:
                (modules / f"{name}.lean").write_text(
                    f"module\npublic def value{name} (n : Nat) := n + 1\n"
                    f"public theorem proof{name} (n : Nat) : value{name} n = value{name} n := rfl\n")
            (project / "Proofs.lean").write_text("module\n" + "".join(f"public import Proofs.{n}\n" for n in names))

            build = project / ".lake/build"
            def artifacts():
                return {p.relative_to(build): hashlib.sha256(p.read_bytes()).hexdigest()
                        for p in build.rglob("*") if p.suffix in {".olean", ".private", ".server", ".c", ".ir"}}

            def run(command, *, cwd=None, success=True):
                result = subprocess.run(command, cwd=cwd, stdout=subprocess.PIPE,
                                        stderr=subprocess.STDOUT, text=True)
                self.assertEqual(result.returncode == 0, success, result.stdout)
                return result.stdout

            stock = [root / "bin/lake", "build"]
            fleet = [sys.executable, "-m", "itpeval.cli", "fleet", "lean-build", "--project", str(project),
                     "--toolchain", str(root), "--nodes", "2", "--jobs-per-node", "1"]
            run(stock, cwd=project)
            expected = artifacts()
            self.assertGreaterEqual(len(expected), 26)
            for mode in ([], ["--pipeline-imports"]):
                build.rename(Path(workspace) / ("before-pipeline" if mode else "before-ordinary"))
                out = run(fleet + mode)
                counts = re.findall(r"lakefleet \[([^\]]+)\] (\d+) compiler actions", out)
                self.assertEqual(len({host for host, n in counts if int(n) > 0}), 2, out)
                self.assertEqual(artifacts(), expected)
                run(stock, cwd=project)
                warm = run(fleet + mode)
                self.assertEqual(re.findall(r"\] (\d+) compiler actions", warm), ["0", "0"], warm)
            (modules / "P3.lean").write_text("theorem broken : False := by trivial\n")
            run(fleet, success=False)
