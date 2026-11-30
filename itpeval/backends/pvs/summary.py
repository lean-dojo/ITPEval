"""Read native PVS proof summaries from file checks and strategy replay."""
import re


def proof_results(text):
    """Return the reported totals and the names marked proved and complete."""
    totals = re.findall(r"^Grand Totals:\s+(\d+) proofs?, (\d+) attempted, (\d+) succeeded", text, re.M)
    proved = set(re.findall(r"^\s*([\w?'-]+)\.{2,}proved - complete\b", text, re.M))
    return totals, proved


def proof_summary(stdout, obligations):
    totals, proved = proof_results(stdout)
    if not totals:
        return None
    return (all(int(n) > 0 and n == attempted == succeeded for n, attempted, succeeded in totals)
            and bool(proved) and set(obligations) <= proved)
