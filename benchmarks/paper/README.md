# Reproduce the ITPEval paper

The translation experiments compare the same theorem across provers. The published study covers four provers. The extended statement benchmark covers all ten.

| Directory | What it contains |
|---|---|
| [eval](eval/README.md) | Statement and proof translation, round trips, Lean equivalence checks, and the published subsets |
| [data](data/README.md) | Native source files, dataset indexes, licenses, and the deterministic export builder |
| [corpus-extension](corpus-extension/statement_translation_prompt.md) | Instructions and reviewed resolutions for the extended corpus |

From the repository root, preview one paper input without running a model.

```bash
python -m eval.pipeline.translation.run --corpus published --sources babel-formal \
  --ids 1 --src lean4 --tgt rocq --model gpt-5.5 --dry-run
```

To reproduce the extended inventory, run `python benchmarks/paper/data/build_eval_jsons.py --check` and `python benchmarks/paper/audit_extended_dataset.py`. Released manifests use paths beginning with `data/` and `eval/`. The checkout keeps those paths available through links to this directory. The same applies to the recorded `corpus-extension/` paths.

For your own claims or libraries, use the [formalization and porting guide](../../docs/guides/formalization-and-translation.md).
