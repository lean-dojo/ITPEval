"""Pair a checked library declaration with its complete, source-backed proof."""

import json
from bisect import bisect_left
from collections import Counter, defaultdict

from itpeval.corpus.storage import read_blob, read_jsonl


def _goal_states(bundle, receipt, source_hash, source):
    if receipt is None:
        return None
    trace = json.loads(read_blob(bundle, receipt))
    if trace["format"] != "lean.infoview.v1" or trace["source_sha256"] != source_hash:
        raise ValueError("Lean goal states do not match their source receipt")
    steps = []
    for tactic in trace["tactics"]:
        start, end = (tactic[key]["byteIdx"] for key in ("pos", "endPos"))
        if not 0 <= start < end <= len(source):
            raise ValueError("Lean tactic span outside its source")
        steps.append({"start_byte": start, "end_byte": end, "tactic": source[start:end].decode(),
                      "before": tactic["stateBefore"], "after": tactic["stateAfter"]})
    steps.sort(key=lambda step: (step["start_byte"], -step["end_byte"]))
    return [step["start_byte"] for step in steps], steps


def _within(trace, start, end):
    if trace is None:
        return None
    positions, steps = trace
    return [step for step in steps[bisect_left(positions, start):bisect_left(positions, end)]
            if step["end_byte"] <= end]


def _lean_bundles(bundles):
    traced, plain = [], []
    for bundle in bundles:
        report = json.loads((bundle / "report.json").read_bytes())
        if report["prover"] == "lean4" and report.get("structures"):
            has_goals = any(key.endswith("#infoview") for key in report["structures"])
            (traced if has_goals else plain).append(bundle)
    # Prefer optional observations without holding every library's source map in memory.
    yield from traced
    yield from plain


def full_proof_rows(bundles, excluded):
    seen = set()
    for bundle in _lean_bundles(bundles):
        report = json.loads((bundle / "report.json").read_bytes())
        structures = report["structures"]
        by_source = defaultdict(list)
        succeeded = set(report["succeeded"])
        for decl in read_jsonl(bundle / "declarations.jsonl"):
            if (decl["kind"] == "theorem" and decl["checking_status"] == "kernel_checked"
                    and decl["declaration_id"] in structures and decl["source_path"] in succeeded
                    and decl["source_hash"] not in excluded):
                by_source[decl["source_path"]].append(decl)
        by_source = {path: ds for path, ds in by_source.items() if any(d["declaration_id"] not in seen for d in ds)}
        if not by_source:
            continue
        imports = defaultdict(list)
        for edge in read_jsonl(bundle / "dependencies.jsonl"):
            if edge["relation"] == "import" and edge["origin"] in by_source:
                imports[edge["origin"]].append(edge["target_name"])
        for path, declarations in by_source.items():
            source_hash = report["sources"][path]
            source = read_blob(bundle, source_hash)
            trace = _goal_states(bundle, structures.get(path + "#infoview"), source_hash, source)
            # An older extractor could assign one command's proof to its generated auxiliaries.
            spans = Counter((d["start_byte"], d["end_byte"]) for d in declarations)
            for decl in declarations:
                key = decl["declaration_id"]
                if key in seen or spans[decl["start_byte"], decl["end_byte"]] != 1:
                    continue
                region = json.loads(read_blob(bundle, structures[key]))
                if (region["format"] != "lean.proof-region.v1" or region["source_sha256"] != source_hash
                        or decl["source_hash"] != source_hash or decl["environment_id"] != report["environment_id"]):
                    raise ValueError(f"proof region does not match declaration {key}")
                start, end = region["start_byte"], region["end_byte"]
                first, last = decl["start_byte"], decl["end_byte"]
                if not 0 <= first < start < end <= last <= len(source):
                    raise ValueError(f"invalid proof span for {key}")
                # Older extractors recorded just the main term of a theorem with local helpers.
                if end != last:
                    continue
                native = json.loads(read_blob(bundle, decl["evidence"][0]))
                if native["name"] != decl["name"] or native["proofRegion"] != [start, end]:
                    raise ValueError(f"native proof evidence differs for {key}")
                seen.add(key)
                yield {"prover": decl["prover"], "environment_id": decl["environment_id"], "declaration_id": key,
                       "prompt": source[first:start].decode() + "<PROOF>", "completion": source[start:end].decode(),
                       "metadata": {"name": decl["name"], "type": decl["statement"], "context_id": decl["context_id"],
                                    "source_path": path, "source_sha256": source_hash, "start_byte": first,
                                    "proof_start_byte": start, "end_byte": end, "checking_status": decl["checking_status"],
                                    "imports": imports[path], "axioms": sorted(native["axioms"]),
                                    "used_constants": sorted(set(native["refs"] or [])),
                                    "infoview": _within(trace, start, end)}}
