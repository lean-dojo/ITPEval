from __future__ import annotations
import os
from pathlib import Path

import itpeval
from eval.datasets import data_root
from itpeval.drafting.formats import (
    PROVER_DISPLAY as PROVER_DISPLAY, PROVER_TIMEOUTS as PROVER_TIMEOUTS,
    STATEMENT_FENCE_ALIASES as STATEMENT_FENCE_ALIASES, STATEMENT_TARGET_INSTRUCTIONS as STATEMENT_TARGET_INSTRUCTIONS,
)
from itpeval.drafting.models import MODELS as MODELS
from itpeval.languages import PROVERS as PROVERS

# Published artifact names are relative to the checkout. Experiment output lives beside this package.
REPO_ROOT = Path(itpeval.__file__).resolve().parents[1]
EVAL_DIR = Path(__file__).resolve().parents[1]

DATA_DIR = data_root()
STMTS_JSON = DATA_DIR / "stmts.json"
PROOFS_JSON = DATA_DIR / "proofs.json"
_state_home = Path(os.environ.get("XDG_STATE_HOME", Path.home() / ".local/state"))
_default_results = EVAL_DIR / "results" if (EVAL_DIR / "data/proofs.json").exists() else _state_home / "itpeval/results"
RESULTS_DIR = Path(os.environ.get("ITPEVAL_RESULTS_DIR", _default_results)).expanduser()
GENERATED_DIR     = RESULTS_DIR / "generated"
VERIFIED_DIR      = RESULTS_DIR / "verified"
BATCH_JOBS_DIR = RESULTS_DIR / "batch_jobs"

EXTENDED_STMTS_MANIFEST = DATA_DIR / "extended" / "manifest.json"
