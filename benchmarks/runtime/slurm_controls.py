"""Run one reviewed positive and negative proof per selected prover in an allocation."""
import argparse
import json
import os
from pathlib import Path

from itpeval.backends.registry import curated_project, prover_ids
from itpeval.cli.main import main as itpeval
from itpeval.environments import prepare_project
from itpeval.environments.cache import write_json


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prefix", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True, help="new directory on shared storage")
    parser.add_argument("--provers", nargs="+", choices=prover_ids(), default=prover_ids())
    parser.add_argument("--jobs-per-node", type=int, default=1)
    args = parser.parse_args()
    if not os.environ.get("SLURM_JOB_ID"):
        parser.error("run this benchmark in a Slurm CPU allocation")
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=False)
    units = []
    for prover in dict.fromkeys(args.provers):
        source = curated_project(prover)
        good, bad = json.loads((source / "completion.json").read_bytes())["allowed_edits"][:2]
        prepared = prepare_project(prover, source, prefix=args.prefix, cache=output / "prepared")
        for name, candidate in (("good", good), ("bad", bad)):
            units.append(dict(id=f"{prover}-{name}", kind="verify", lock=str(prepared.lock_path), candidate=candidate))
    plan = output / "controls.json"
    write_json(plan, {"units": units})
    run = output / "run"
    code = itpeval(["--prefix", str(args.prefix), "fleet", "run", str(plan), "--output", str(run),
                    "--jobs-per-node", str(args.jobs_per_node)])
    rows = json.loads((run / "report.json").read_bytes())["units"]
    mismatches = []
    for row in rows:
        expected = row["id"].endswith("-good")
        evidence = row.get("evidence", {})
        if (evidence.get("execution_outcome") != "exited" or evidence.get("task_success") is not expected
                or evidence.get("checker_outcome") not in ({"accepted"} if expected else {"rejected", "incomplete"})):
            mismatches.append(row["id"])
    if code != 1 or [r["id"] for r in rows] != [u["id"] for u in units] or mismatches:
        raise SystemExit(f"unexpected native control outcomes {mismatches}; see {run / 'report.json'}")
    print(f"{len(rows)}/{len(units)} expected native verdicts across {len({r['host'] for r in rows})} hosts")


if __name__ == "__main__":
    main()
