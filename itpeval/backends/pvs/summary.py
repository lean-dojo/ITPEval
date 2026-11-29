"""Read complete ProofLite receipts emitted by the native file checker."""
import re


def proof_summary(stdout, obligations):
    totals = re.findall(r"^Grand Totals:\s+(\d+) proofs?, (\d+) attempted, (\d+) succeeded", stdout, re.M)
    if not totals:
        return None
    proved = set(re.findall(r"^\s*([\w?'-]+)\.{2,}proved - complete\b", stdout, re.M))
    return (all(int(n) > 0 and n == attempted == succeeded for n, attempted, succeeded in totals)
            and bool(proved) and set(obligations) <= proved)
