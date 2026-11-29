"""Exercise native project discovery, incremental builds and failure on two CPU nodes."""
import hashlib
import os
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from collections import Counter
from pathlib import Path


@unittest.skipUnless(os.environ.get("ITPEVAL_TEST_SLURM_DIR"), "requires a shared directory and two Slurm nodes")
class DistributedRocqBuild(unittest.TestCase):
    def test_project_build(self):
        from itpeval.cli.lib import default_prefix

        slots = int(os.environ.get("ITPEVAL_TEST_ROCQ_CPUS", "1"))
        with tempfile.TemporaryDirectory(dir=os.environ["ITPEVAL_TEST_SLURM_DIR"]) as workspace:
            project = Path(workspace)
            src = project / "theories"
            src.mkdir()
            names = [f"Leaf{i}" for i in range(2 * slots)]
            for name in names:
                (src / f"{name}.v").write_text(f"Lemma proof{name} : True. Proof. exact I. Qed.\n")
            (src / "Join.v").write_text("From Example Require Import " + " ".join(names) + ".\n"
                                        + f"Lemma join : True. Proof. exact proof{names[-1]}. Qed.\n")
            (project / "_RocqProject").write_text("-Q theories Example\n" +
                                                  "".join(f"theories/{n}.v\n" for n in [*names, "Join"]))
            fleet = [sys.executable, "-m", "itpeval.cli", "fleet", "rocq-build", "--project", str(project),
                     "--nodes=2", f"--ntasks-per-node={slots}", "--cpus-per-task=1", "--trace"]
            def run(cmd, *, success=True, cwd=None, env=None):
                result = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
                self.assertEqual(result.returncode == 0, success, result.stdout)
                return result.stdout

            def actions(out):
                return re.findall(r"^rocq-build \[([^\]]+)\] .*?theories/(\w+)\.v$", out, re.M)

            out = run(fleet + ["theories/Join.vo"])
            cold = actions(out)
            self.assertCountEqual([name for _, name in cold], [*names, "Join"], out)
            hosts = Counter(host for host, _ in cold)
            self.assertEqual(len(hosts), 2, out)
            print(f"cold build: {len(cold)} module compilations on {dict(hosts)}", flush=True)
            def fingerprints():
                return {f.name: hashlib.sha256(f.read_bytes()).hexdigest() for f in src.glob("*.vo")}
            expected = fingerprints()
            self.assertEqual(len(expected), len(names) + 1)
            self.assertEqual(actions(run(fleet)), [])
            # Use the stock entry point in the same directory with the same flags and source paths.
            env = os.environ.copy()
            env["PATH"] = str(Path(default_prefix()) / "rocq/bin") + os.pathsep + env["PATH"]
            make = ["make", "-f", "RocqMakefile"]
            run(make + ["clean"], cwd=project, env=env)
            run(make + [f"-j{slots}"], cwd=project, env=env)
            self.assertEqual(fingerprints(), expected)

            leaf = src / "Leaf0.v"
            original = leaf.read_text()
            leaf.write_text("Lemma broken : False. Proof. exact I. Qed.\n")
            bad = actions(run(fleet, success=False))
            self.assertEqual([name for _, name in bad], ["Leaf0"])
            leaf.write_text(original)
            self.assertEqual([n for _, n in actions(run(fleet))], ["Leaf0", "Join"])
            self.assertEqual(fingerprints(), expected)

            # A legacy descriptor also works from a clean project.
            legacy = project / "legacy"
            legacy.mkdir()
            shutil.copy(leaf, legacy / leaf.name)
            (legacy / "_CoqProject").write_text(leaf.name + "\n")
            run(fleet + ["--project", str(legacy)])
            self.assertTrue((legacy / "Leaf0.vo").is_file())
