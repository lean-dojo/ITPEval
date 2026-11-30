# Reproduce the ITPEval paper

Our paper follows the same theorem through Lean, Rocq, Isabelle/HOL and HOL Light. The extended statement benchmark covers all ten provers. [Read the paper](https://arxiv.org/abs/2607.19407) · [Cite ITPEval](../README.md#citation)

| Directory | What it contains |
|---|---|
| [eval](eval/README.md) | Statement and proof translation, round trips, Lean equivalence checks, and the published subsets |
| [data](data/README.md) | Native source files, dataset indexes, licenses, and the deterministic export builder |
| [corpus-extension](corpus-extension/statement_translation_prompt.md) | Instructions and reviewed resolutions for the extended corpus |

From the repository root, install the checkout and preview one paper input without running a model.

```bash
python -m pip install -e .
python -m eval.pipeline.translation.run --corpus published --sources babel-formal \
  --ids 1 --src lean4 --tgt rocq --model gpt-5.5 --dry-run
```

To reproduce the extended inventory, run `python paper/data/build_eval_jsons.py --check` and `python paper/audit_extended_dataset.py`. Resolve paths recorded in the frozen manifests relative to this `paper/` directory. For example, a recorded `data/` path points into `paper/data/` in this checkout.

For your own claims or libraries, use the [formalization and porting guide](../docs/guides/formalization-and-translation.md).
