"""Explain a theorem's source evidence alongside the agent's current target plan."""
from __future__ import annotations

from . import ledger


def explain(record: dict, item: str | None = None) -> dict:
    by_id = {row["id"]: row for row in record["items"]}
    roots = [item] if item is not None else ledger.main_ids(record)
    pending, seen = roots.copy(), set()
    while pending:
        key = pending.pop()
        if key not in by_id:
            raise ValueError(f"unknown declaration {key!r}")
        if key not in seen:
            seen.add(key)
            pending.extend(by_id[key]["depends_on"])

    def describe(row):
        keys = ("id", "name", "source_path", "statement", "kind", "status", "target_name",
                "target_file", "depends_on", "external", "note", "source_location")
        # None distinguishes an older ledger or a hand-added item from an observed empty list.
        return {**{key: row.get(key) for key in keys}, "source_uses": row.get("source_uses")}

    warnings = ledger.bundle_warnings(record)
    if not record["source"]["bundles"]:
        warnings.append("No source extraction was supplied. The target plan contains manually recorded dependencies.")
    elif any(by_id[key].get("source_uses") is None for key in seen):
        warnings.append("Some declarations have no saved relation evidence. Inspect their source before inferring independence.")
    return {"roots": roots, "source": record["source"], "target": record["target"],
            "warnings": warnings,
            "items": [describe(row) for row in record["items"] if row["id"] in seen]}
