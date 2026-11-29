"""Check disjoint sets of labels against one unchanged Metamath source database."""
import re
from pathlib import Path

from itpeval.environments.cache import sha256
from itpeval.runtime.process import run_process


def proof_labels(path: Path) -> list[str]:
    labels = []
    previous = b""
    comment = False
    with path.open("rb") as source:
        for line in source:
            for word in line.split():
                if comment:
                    comment = word != b"$)"
                elif word == b"$(":
                    comment = True
                elif word == b"$[":
                    raise ValueError("Metamath sharding needs a self-contained database; expand includes first")
                else:
                    if word == b"$p":
                        if not re.fullmatch(rb"[a-zA-Z0-9._-]+", previous):
                            raise ValueError("invalid proof label before $p")
                        labels.append(previous.decode("ascii"))
                    previous = word
    if comment or not labels or len(labels) != len(set(labels)):
        raise ValueError("expected a database with unique proof labels and closed comments")
    return labels


def check_shard(unit, directory, prefix):
    database = Path(unit["database"])
    if sha256(database) != unit["sha256"]:
        return {"status": "error", "diagnostic": "database snapshot differs from the plan on this worker"}
    labels = unit["labels"]
    # A native range selects statements in database order. Each worker scans
    # the database once regardless of the number of labels assigned to it.
    selection = labels[0] if len(labels) == 1 else f"{labels[0]}~{labels[-1]}"
    commands = directory / "commands"
    commands.write_text(f"set scroll continuous\nread database.mm\nverify proof {selection}\nexit\n")
    proc = run_process([str(prefix / "metamath/bin/metamath")], cwd=database.parent,
                       stdin_path=commands, timeout_s=unit["timeout"],
                       max_log_bytes=(1 << 20) + 3 * sum(len(x) + 1 for x in labels))
    out = proc.stdout
    result = {"database_sha256": unit["sha256"], "labels": len(labels)}
    if proc.outcome != "exited" or proc.returncode or proc.truncated:
        return dict(result, status="error", diagnostic=(proc.outcome + "\n" + proc.stderr + out)[-2500:])
    if re.search(r"^\s*(?:\?Error|Warning:)", out, re.M):
        return dict(result, status="failed", diagnostic=out[-2500:])
    parts = out.split("MM> ")
    counts = re.search(r"\b(\d+) (?:are|is) \$p\.", out)
    if (counts is None or int(counts[1]) != unit["total"] or "No errors were found." not in out
            or len(parts) != 5 or parts[-1].strip() or parts[3].split() != labels):
        return dict(result, status="error", diagnostic="missing exact native label coverage\n" + out[-2200:])
    return dict(result, status="passed")
