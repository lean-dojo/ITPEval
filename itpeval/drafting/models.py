from __future__ import annotations

import os
from urllib.parse import urlsplit

MODELS: list[dict] = [
    {"id": "gpt-5.5",                  "provider": "openai",      "label": "gpt-5.5"},
    {"id": "claude-sonnet-4-6",        "provider": "anthropic",   "label": "claude-sonnet-4-6"},
    {"id": "gemini-3.1-pro-preview",   "provider": "gemini",      "label": "gemini-3.1-pro-preview"},
    {"id": "deepseek/deepseek-v4-pro", "provider": "openrouter",  "label": "deepseek-v4-pro"},
    {"id": "qwen/qwen3-235b-a22b",     "provider": "openrouter",  "label": "qwen3-235b-a22b"},
]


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
