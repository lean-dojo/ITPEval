"""A Fleet proof writer for ITPEval's configured chat model or a local chat endpoint."""
from __future__ import annotations

import argparse
import json
from pathlib import Path

from itpeval.drafting.models import drafting_model
from itpeval.drafting.transport import translate


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--model")
    parser.add_argument("--base-url")
    parser.add_argument("--max-tokens", type=int, default=2048)
    parser.add_argument("request", type=Path)
    parser.add_argument("candidate", type=Path)
    args = parser.parse_args()
    if args.max_tokens < 1:
        parser.error("--max-tokens must be positive")
    request = json.loads(args.request.read_bytes())
    template = Path(request["template"]).read_bytes()
    start, end = request["start_byte"], request["end_byte"]
    prompt = {"source_excerpt": request.get("source_excerpt"), "declaration": request["declaration"], "prerequisites": request["prerequisites"],
              "before": template[:start].decode(), "replace": template[start:end].decode(),
              "after": template[end:].decode()}
    answer = translate(system_prompt=f"Write the missing proof in {request['target']['prover']}. "
                       "Return only the native proof fragment replacing the marked bytes. Preserve the statement "
                       "and its assumptions. Use the available target lemmas without introducing admissions.",
                       user_prompt=json.dumps(prompt, ensure_ascii=False),
                       model_cfg=drafting_model(args.model, args.base_url), max_tokens=args.max_tokens,
                       temperature=None)
    # Preserve whitespace in native source. Unwrap a single Markdown fence if the model added one.
    lines = answer.strip().splitlines()
    if len(lines) >= 3 and lines[0].startswith("```") and lines[-1] == "```":
        answer = "\n".join(lines[1:-1])
    args.candidate.write_text(answer, encoding="utf-8")


if __name__ == "__main__":
    main()
