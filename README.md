# <img src="website/theme/assets/proof-bridge-symbol.png" width="44" height="44" alt=""> ITPEval

[Paper](https://arxiv.org/abs/2607.19407) · [Documentation](https://lean-dojo.github.io/ITPEval/) · [Citation](#citation)

ITPEval is the first benchmark for automated proof translation across various interactive theorem provers. It provides a statement benchmark and shared infrastructure for building and evaluating AI systems for formal reasoning, supporting Lean 4, Rocq (Coq), Isabelle/HOL, HOL Light, ACL2, Agda, HOL4, Metamath, Mizar, and PVS.

ITPEval aims to make formal knowledge reusable across provers and support the training and evaluation of reasoning models. Its Python interfaces cover proof checking, library extraction, proof search, and model–prover interaction, with distributed execution on Slurm. [Quickstart](#quickstart) · [Features](docs/start/features.md)

The dataset spans competition mathematics, classical theorems, mathematical libraries, and program verification. It includes **2,634 aligned statement items from eight datasets**, each stated in every supported prover (**26,340 statement records**), and **74 proof items** with full proofs in Lean 4, Rocq, Isabelle/HOL, and HOL Light. [Dataset coverage](docs/benchmarks/datasets/index.md)

[![ITPEval overview. Statement translation spans every supported prover. Full-proof translation and the English round trip cover Lean 4, Rocq, Isabelle/HOL and HOL Light. The target prover checks the translated file.](paper/images/overview.jpg)](paper/images/overview.jpg)

## Quickstart

From a repository checkout, install the Python package and the Metamath prover. See [platform setup](docs/runtime/toolchains.md) for system dependencies and other provers.

```bash
python -m pip install -e .
itpeval install metamath
```

Verify a proof candidate against the bundled Metamath task:

```python
from pathlib import Path

from itpeval.backends.registry import curated_project, get_backend
from itpeval.cli.lib import default_prefix
from itpeval.environments import prepare_project
from itpeval.verification import verify

# Lock the sources and checker before submitting a proof.
project = prepare_project("metamath", curated_project("metamath"),
                          prefix=default_prefix(), cache=Path("cache"))
task = get_backend("metamath").build_task(project)
evidence = verify(task, "vx vy distinct", prepared=project)
assert evidence.task_success is True, evidence.stderr
```

The result records the checker's verdict, task success, and diagnostics. [Project setup and verification](docs/guides/work-with-a-library.md) · [Python API](docs/reference/python.md)

## Capabilities

| Workflow | Description |
|---|---|
| [Formalization and translation](docs/guides/formalization-and-translation.md) | Generate formal statements from natural language, restate them in English, and translate between provers. |
| [Library extraction](docs/guides/extract-and-build-a-dataset.md) | Extract declarations, dependencies, and available native proof traces. |
| [Training data](docs/guides/training-data.md) | Export whole proofs, premise-selection data, proof steps, and repair examples. |
| [Automated proof search](docs/guides/automated-proving.md) | Use E or Vampire on TPTP problems and supported prover goals, with verification of reconstructed proofs. |
| [Proof agents and repair](docs/guides/verification-and-learning.md) | Run model–prover interaction loops, record attempts and feedback, and replay candidate proofs. |
| [Library porting](docs/guides/formalization-and-translation.md#port-to-all-nine-targets) | Translate theorems and dependencies with Codex or Claude Code, retaining checks and progress records. |
| [Distributed execution](docs/runtime/slurm.md) | Build libraries, verify proofs, and collect training data across CPU nodes on Slurm. |

## Benchmark evaluation

The [paper reproduction guide](paper/README.md) describes the experiment layout and reproduction commands. Import the released corpus with its original IDs and provenance:

```bash
# Import the released data into a fresh directory.
python -m itpeval.corpus.importers.itpeval . ./released-corpus
```

```bash
# Preview one Lean-to-PVS translation prompt without a model call.
python -m pip install -e '.[evaluation]'
python -m eval.pipeline.translation.run --sources babel-formal --ids 1 \
  --src lean4 --tgt pvs --model gpt-5.5 --dry-run
```

See the [benchmark evaluation quickstart](docs/benchmarks/translation.md#quick-start) for model configuration, checking, and batch evaluation.

## Reference and licensing

[Python API](docs/reference/python.md) · [Agent skills](docs/agents/index.md) · [Backend capabilities](docs/reference/capabilities.md) · [Local documentation preview](website/README.md#preview-a-change)

The MIT license covers the original repository material. The dataset notices identify upstream licenses. [Repository license](LICENSE) · [Third-party notices](paper/data/third_party_licenses/README.md)

## How we used AI

We used AI coding agents while building ITPEval, in particular for the framework. We also wrote some of it by hand, especially the general components, since we wanted ITPEval to be a general framework.

The evaluation is a benchmark of language models. All the translation results come from running LLMs on the tasks, and every output is accepted or rejected by the target prover's own checker. A checker can accept a translation that says something different from its source, so the paper also measures semantic equivalence. For the statements and proofs in the dataset, the provers check every file, and we reviewed a subset by hand. Decisions about whether two statements say the same thing are recorded item by item, with the reason, in [`paper/corpus-extension/`](paper/corpus-extension/) (2,284 records).

If you find an item we got wrong, please open an issue :)

## Citation
```
@inproceedings{
wu2026itpeval,
title={{ITPE}val: Benchmarking Formal Translation Across Interactive Theorem Provers},
author={Jiayi Wu and Robert Joseph George and Anima Anandkumar},
booktitle={The Fortieth Annual Conference on Neural Information Processing Systems Evaluations and Datasets Track},
year={2026},
url={https://arxiv.org/abs/2607.19407}
}
```
