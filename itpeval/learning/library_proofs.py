"""Pair a checked library declaration with its complete, source-backed proof."""

import json
from bisect import bisect_left
from collections import Counter, defaultdict

from itpeval.corpus.storage import encode, read_blob, read_jsonl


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


def _ordered_bundles(bundles):
    traced, plain = [], []
    for bundle in bundles:
        report = json.loads((bundle / "report.json").read_bytes())
        structures = report.get("structures", {})
        if (report["prover"] == "lean4" and structures) or any(k.endswith("#full-proof") for k in structures):
            has_goals = any(k.endswith("#infoview") for k in structures)
            (traced if has_goals else plain).append(bundle)
    # Prefer the copy with optional observations when entrypoints overlap.
    yield from traced
    yield from plain


def _lean_receipt(bundle, decl, region, source, trace):
    key = decl["declaration_id"]
    if region["format"] != "lean.proof-region.v1" or region["source_sha256"] != decl["source_hash"]:
        raise ValueError(f"proof region does not match declaration {key}")
    first, last = decl["start_byte"], decl["end_byte"]
    start, stop = region["start_byte"], region["end_byte"]
    if not 0 <= first < start < stop <= last <= len(source):
        raise ValueError(f"invalid proof span for {key}")
    if stop != last:
        return None  # Older bundles can omit a theorem's trailing local helpers.
    native = json.loads(read_blob(bundle, decl["evidence"][0]))
    if native["name"] != decl["name"] or native["proofRegion"] != [start, stop]:
        raise ValueError(f"native proof evidence differs for {key}")
    return ({"start": first, "proof_start": start, "proof_end": stop, "end": last,
             "kind": "proof", "use_type": False},
            {"axioms": sorted(native["axioms"]), "used_constants": sorted(set(native["refs"] or [])),
             "infoview": _within(trace, start, stop), "native_evidence_json": None})


def _native_receipt(bundle, decl, proof):
    key = decl["declaration_id"]
    if (proof["format"] != "itpeval.library-proof.v1" or proof["declaration_id"] != key
            or proof["source_sha256"] != decl["source_hash"]):
        raise ValueError(f"native proof receipt does not match {key}")
    details = proof["details"]
    if proof.get("observations"):
        details = {**details, "observations": json.loads(read_blob(bundle, proof["observations"]))}
    return proof, {"axioms": None, "used_constants": None, "infoview": None,
                   "native_evidence_json": encode(details).decode()}


def full_proof_rows(bundles, excluded):
    seen = set()
    for bundle in _ordered_bundles(bundles):
        report = json.loads((bundle / "report.json").read_bytes())
        structures = report["structures"]
        lean = report["prover"] == "lean4"
        by_file = defaultdict(list)
        succeeded = set(report["succeeded"])
        for decl in read_jsonl(bundle / "declarations.jsonl"):
            if lean and (decl["kind"] != "theorem" or decl["checking_status"] != "kernel_checked"):
                continue
            key = decl["declaration_id"]
            receipt = structures.get(key if lean else key + "#full-proof")
            if receipt and decl["source_path"] in succeeded and decl["source_hash"] not in excluded:
                by_file[decl["source_path"]].append((decl, receipt))
        by_file = {path: items for path, items in by_file.items()
                   if any(d["declaration_id"] not in seen for d, _ in items)}
        if not by_file:
            continue
        imports = defaultdict(list)
        for edge in read_jsonl(bundle / "dependencies.jsonl"):
            if edge["relation"] == "import" and edge["origin"] in by_file:
                imports[edge["origin"]].append(edge["target_name"])
        for path, items in by_file.items():
            sha = report["sources"][path]
            source = read_blob(bundle, sha)
            sources = {sha: source}
            trace = _goal_states(bundle, structures.get(path + "#infoview"), sha, source) if lean else None
            # Older Lean extractors could assign a single proof to generated auxiliary names.
            spans = Counter((d["start_byte"], d["end_byte"]) for d, _ in items) if lean else {}
            for decl, receipt in items:
                key = decl["declaration_id"]
                if key in seen or spans.get((decl["start_byte"], decl["end_byte"]), 1) != 1:
                    continue
                if (sha != decl["source_hash"] or
                        (decl["prover"], decl["environment_id"]) != (report["prover"], report["environment_id"])):
                    raise ValueError(f"declaration differs from its source or environment: {key}")
                record = json.loads(read_blob(bundle, receipt))
                decoded = _lean_receipt(bundle, decl, record, source, trace) if lean else _native_receipt(bundle, decl, record)
                if decoded is None:
                    continue
                proof, metadata = decoded
                first, start, stop, end = (proof[k] for k in ("start", "proof_start", "proof_end", "end"))
                answer_path = proof.get("proof_source", path)
                answer_sha = report["sources"][answer_path]
                if proof.get("proof_sha256", sha) != answer_sha:
                    raise ValueError(f"proof source differs from its receipt: {key}")
                if answer_sha in excluded:
                    continue
                if answer_sha not in sources:
                    sources[answer_sha] = read_blob(bundle, answer_sha)
                answer = sources[answer_sha]
                if (not 0 <= first < end <= len(source) or not 0 <= start < stop <= len(answer)
                        or not proof["use_type"] and not (path == answer_path and first <= start < stop <= end)):
                    raise ValueError(f"invalid proof interval for {key}")
                prompt = (decl["name"] + "\n" + decl["statement"] if proof["use_type"] else
                          source[first:start].decode() + "<PROOF>" + source[stop:end].decode())
                seen.add(key)
                yield {"prover": decl["prover"], "environment_id": decl["environment_id"], "declaration_id": key,
                       "prompt": prompt, "completion": answer[start:stop].decode(),
                       "metadata": {**metadata, "name": decl["name"], "type": decl["statement"],
                                    "context_id": decl["context_id"], "imports": imports[path],
                                    "source_path": path, "source_sha256": sha, "start_byte": first, "end_byte": end,
                                    "proof_source_path": answer_path, "proof_source_sha256": answer_sha,
                                    "proof_start_byte": start, "proof_end_byte": stop, "completion_kind": proof["kind"],
                                    "checking_status": proof.get("checking_status") or decl["checking_status"]}}
