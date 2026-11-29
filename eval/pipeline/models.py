from __future__ import annotations

import os
import sys
from typing import TypedDict
from urllib.parse import urlsplit

from eval.pipeline.config import MODELS


class ModelConfig(TypedDict):
    id: str
    provider: str
    label: str


def select_models(labels_csv: str | None, models: list[ModelConfig] | None = None) -> list[ModelConfig]:
    available = models if models is not None else MODELS
    if not labels_csv:
        return available

    # Fail early on misspelled model labels so long eval runs do not start partially
    wanted = {label.strip() for label in labels_csv.split(",") if label.strip()}
    known = {m["label"] for m in available}
    unknown = wanted - known
    if unknown:
        sys.exit(
            "Unknown model label(s): "
            f"{', '.join(sorted(unknown))}. Known labels: {', '.join(sorted(known))}"
        )
    return [m for m in available if m["label"] in wanted]


def drafting_model(label: str | None = None, base_url: str | None = None) -> dict:
    """Use the exact model ID advertised by a user-supplied chat server."""
    endpoint = base_url or os.getenv("ITPEVAL_BASE_URL")
    label = label or os.getenv("ITPEVAL_MODEL")
    if endpoint:
        url = urlsplit(endpoint)
        if (url.scheme not in {"http", "https"} or not url.hostname or url.username is not None
                or url.password is not None or url.query or url.fragment):
            raise ValueError("use an HTTP(S) API base URL such as http://localhost:8000/v1")
        if not label or not label.strip():
            raise ValueError("set --model or ITPEVAL_MODEL to the model ID served by the endpoint")
        return {"provider": "local", "id": label, "label": label, "base_url": endpoint.rstrip("/")}
    label = label or "claude-sonnet-4-6"
    for config in MODELS:
        if config["label"] == label:
            return config
    raise ValueError(f"unknown hosted model {label!r}. For a local model supply --base-url or ITPEVAL_BASE_URL")
