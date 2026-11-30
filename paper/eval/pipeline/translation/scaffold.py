from __future__ import annotations

from eval.pipeline.translation.validation import validate_statement_only
from itpeval.drafting.response import ScaffoldError, extract_statement_response as extract_statement_response
from itpeval.validation import validate_proof_no_escape


def validate_statement_output(prover: str, code: str) -> None:
    """Reject statement translations that smuggle proofs or admissions."""
    try:
        validate_statement_only(prover, code)
    except ValueError as exc:
        raise ScaffoldError(str(exc)) from exc


def validate_ungrounded_proof_output(
    code: str,
    *,
    prover: str | None = None,
) -> None:
    """Reject proof outputs that rely on an admission placeholder."""
    try:
        validate_proof_no_escape(prover, code)
    except ValueError as exc:
        raise ScaffoldError(str(exc)) from exc
