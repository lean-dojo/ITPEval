"""Regression cases for published result files the installed release gate consumes."""
import hashlib
import json
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from scripts.check_release import check
from scripts.qualify_native import VERIFY_INSTALLED_WHEEL


ROOT = Path(__file__).resolve().parents[2] / "benchmarks/runtime"
COMMON = ROOT.parents[1] / "itpeval/bin/common.sh"


class DownloadCacheTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.cache = self.root / "cache"
        self.attempts = self.root / "attempts"
        self.destination = self.root / "installed.tar.gz"
        self.attempts.touch()

    def download(self, mode):
        digest = hashlib.sha256(b"archive").hexdigest()
        return subprocess.run(["bash", "-c", r'''
source "$1"
export ITPEVAL_DOWNLOAD_CACHE="$2"
attempts_file=$4
mode=$5
sleep() { :; }
curl() {
  local output="${@: -1}"
  printf '.\n' >> "$attempts_file"
  case "$mode" in
    incomplete) printf 'partial' > "$output"; return 35 ;;
    wrong) printf 'wrong' > "$output" ;;
    retry)
      if [[ $(wc -l < "$attempts_file") == 1 ]]; then
        printf 'partial' > "$output"
        return 35
      fi
      printf 'archive' > "$output"
      ;;
    good) printf 'archive' > "$output" ;;
  esac
}
# Use a substitution as the installer does. It disables Bash's errexit by default.
path=$(download_cached https://example.invalid/archive.tar.gz "$6" "$3")
printf '%s\n' "$path"
''', "test-download", str(COMMON), str(self.cache), str(self.destination),
            str(self.attempts), mode, digest], capture_output=True, text=True)

    def test_never_publishes_an_incomplete_or_wrong_download(self):
        for mode, diagnostic in (("incomplete", "download failed"), ("wrong", "sha256 mismatch")):
            with self.subTest(mode=mode):
                result = self.download(mode)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn(diagnostic, result.stderr)
                self.assertEqual(result.stdout, "")
                self.assertFalse(self.destination.exists())
                self.assertEqual(list(self.cache.iterdir()), [])

    def test_retries_and_repairs_an_invalid_cache_entry(self):
        result = self.download("retry")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(len(self.attempts.read_text().splitlines()), 2)
        self.assertEqual(self.destination.read_bytes(), b"archive")
        entry, = self.cache.iterdir()
        entry.write_bytes(b"bad cache")
        result = self.download("good")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(entry.read_bytes(), b"archive")
        self.assertEqual(self.destination.read_bytes(), b"archive")


class InstalledWheelTests(unittest.TestCase):
    def test_checks_both_pep_610_hash_forms(self):
        expected = "a" * 64
        cases = [
            ({"archive_info": {"hashes": {"sha256": expected}}}, True),
            ({"archive_info": {"hash": "sha256=" + expected}}, True),
            ({"archive_info": {"hash": "sha256=" + ("b" * 64)}}, False),
            ({"dir_info": {"editable": True}}, False),
        ]
        for metadata, accepted in cases:
            with self.subTest(metadata=metadata), patch("importlib.metadata.distribution") as distribution, \
                    patch("sys.argv", ["-c", expected]):
                distribution.return_value.read_text.return_value = json.dumps(metadata)
                if accepted:
                    exec(VERIFY_INSTALLED_WHEEL, {})
                else:
                    with self.assertRaisesRegex(SystemExit, "installed wheel digest differs"):
                        exec(VERIFY_INSTALLED_WHEEL, {})


class ReleaseEvidenceTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.evidence = self.root / "evidence/metamath"
        shutil.copytree(ROOT / "evidence/metamath", self.evidence)
        self.report = self.root / "qualification.jsonl"
        rows = [line for line in (ROOT / self.report.name).read_text().splitlines()
                if json.loads(line)["prover"] == "metamath"]
        self.report.write_text("\n".join(rows) + "\n")

    def validate(self):
        check([self.report], ["metamath"], historical=True)

    def test_published_shard_passes(self):
        self.validate()

    def test_published_shard_does_not_qualify_a_current_release(self):
        with self.assertRaisesRegex(ValueError, "missing operations"):
            check([self.report], ["metamath"])
        with self.assertRaisesRegex(ValueError, "cannot qualify supplied distributions"):
            check([self.report], ["metamath"], self.root, historical=True)

    def test_missing_native_probe_fails(self):
        rows = [line for line in self.report.read_text().splitlines()
                if json.loads(line)["operation"] != "replay_stack"]
        self.report.write_text("\n".join(rows))
        with self.assertRaisesRegex(ValueError, "replay_stack"):
            self.validate()

    def test_stale_markers_do_not_qualify_a_different_distribution(self):
        path = self.evidence / "smoke.json"
        data = json.loads(path.read_bytes())
        data["wheel_sha256"] = "0" * 64
        path.write_text(json.dumps(data))
        with self.assertRaisesRegex(ValueError, "installed CLI receipt"):
            self.validate()

    def test_unverified_trainer_evidence_fails_even_when_reward_matches(self):
        path = self.evidence / "evaluation.json"
        data = json.loads(path.read_bytes())
        data["valid"]["native_evidence"]["trainer"]["target_preservation"] = "unchecked"
        path.write_text(json.dumps(data))
        with self.assertRaises(ValueError):
            self.validate()

    def test_missing_replay_action_fails(self):
        record = json.loads((self.evidence / "conformance.json").read_bytes())
        path = self.evidence / record["replay"]
        data = json.loads(path.read_bytes())
        data["transitions"].pop(0)
        path.write_text(json.dumps(data))
        with self.assertRaisesRegex(ValueError, "number of transitions"):
            self.validate()
