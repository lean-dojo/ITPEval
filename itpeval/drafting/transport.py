from __future__ import annotations

import json
import os
from urllib.request import Request, urlopen


def _load_keys() -> None:
    """Load .env if python-dotenv is available, otherwise rely on environment."""
    try:
        from dotenv import load_dotenv
        from pathlib import Path
        load_dotenv(Path(__file__).resolve().parents[2] / "paper" / "eval" / ".env")
    except ImportError:
        pass


_loaded = False


def _ensure_loaded() -> None:
    global _loaded
    if not _loaded:
        # Load local API keys lazily so import-only commands do not require credentials
        _load_keys()
        _loaded = True


def translate(
    *,
    system_prompt: str,
    user_prompt: str,
    model_cfg: dict,
    max_tokens: int = 16000,
    temperature: float | None = 0.0,
) -> str:
    """Call the appropriate LLM API and return the generated proof string."""
    provider = model_cfg["provider"]
    model_id = model_cfg["id"]
    sampling = {} if temperature is None else {"temperature": temperature}

    messages = [{"role": "system", "content": system_prompt}, {"role": "user", "content": user_prompt}]
    if provider == "local":
        # A local server gets only its own optional token. The core install can use it directly.
        request = Request(model_cfg["base_url"] + "/chat/completions", headers={"Content-Type": "application/json"},
                          data=json.dumps(dict(model=model_id, messages=messages, max_tokens=max_tokens,
                                               **sampling)).encode("utf-8"))
        if token := os.getenv("ITPEVAL_API_KEY"):
            request.add_unredirected_header("Authorization", f"Bearer {token}")
        with urlopen(request, timeout=600) as response:
            payload = json.load(response)
        try:
            text = payload["choices"][0]["message"]["content"]
        except (IndexError, KeyError, TypeError) as exc:
            raise ValueError("expected text in choices[0].message.content from the local server") from exc
        if not isinstance(text, str) or not text.strip():
            raise ValueError("the local server returned an empty or non-text completion")
        return text

    _ensure_loaded()
    # Provider branches normalize each SDK response to a single text string
    if provider == "anthropic":
        import anthropic

        client = anthropic.Anthropic(api_key=os.environ["ANTHROPIC_API_KEY"])
        message = client.messages.create(
            model=model_id,
            max_tokens=max_tokens,
            **sampling,
            system=system_prompt,
            messages=[{"role": "user", "content": user_prompt}],
        )
        text = message.content[0].text
        if not text:
            raise ValueError(f"Empty response (stop_reason={message.stop_reason})")
        return text

    elif provider in {"openai", "groq", "openrouter"}:
        import openai

        # These services share the chat protocol. Each has its own credentials and token limits.
        options = {}
        limits = {"max_tokens": max_tokens, **sampling}
        if provider == "openai":
            limits = {"max_completion_tokens": max_tokens}
        elif provider == "groq":
            options["base_url"] = "https://api.groq.com/openai/v1"
        else:
            options.update(base_url="https://openrouter.ai/api/v1", timeout=600.0)
        client = openai.OpenAI(api_key=os.environ[f"{provider.upper()}_API_KEY"], **options)
        response = client.chat.completions.create(model=model_id, messages=messages, **limits)
        if not response.choices:
            raise ValueError("No choices in response (model may have returned an error)")
        first = response.choices[0]
        if not first.message.content:
            raise ValueError(f"Empty response (finish_reason={first.finish_reason})")
        return first.message.content

    elif provider == "gemini":
        from google import genai
        from google.genai import types as genai_types

        client = genai.Client(api_key=os.environ["GEMINI_API_KEY"])
        response = client.models.generate_content(
            model=model_id,
            contents=user_prompt,
            config=genai_types.GenerateContentConfig(
                system_instruction=system_prompt,
                max_output_tokens=max_tokens,
                **sampling,
            ),
        )
        text = response.text
        if not text:
            raise ValueError("Empty response from Gemini")
        return text

    else:
        raise ValueError(f"Unknown provider: {provider}")
