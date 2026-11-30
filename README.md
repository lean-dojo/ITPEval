# <img src="website/theme/assets/brand.svg" width="44" height="36" alt=""> ITPEval

[Paper](https://arxiv.org/abs/2607.19407) · [Documentation](https://lean-dojo.github.io/ITPEval/) · [Citation](#citation)

When we translate a theorem from Lean to Rocq, we’d like to know whether Rocq accepts the proof and whether the translation still says what we meant. Consider one of the AIME problems in our benchmark. Both formal statements ask us to prove that a logarithm equals 60. In the Lean file, `x` is a natural number, so the hypothesis `1 < x` tells us that `x` is at least two. In the Rocq file, `x` is real, and even `3/2` satisfies that same bound. It’s the sort of detail we’d miss if we only compared the conclusions. [Read the two statements for `aime_1983_p1`](paper/eval/data/minif2f_nl4itp.jsonl#L243)

ITPEval gives us a common Python interface to ten proof assistants. We use it to read statements side by side, try proofs in the prover they were written for, and save what the checker said about each attempt. You can start with a single file. When you have a library of proofs to check or collect for training, Fleet can share that work across CPU nodes on Slurm. [Quickstart](docs/start/quickstart.md) · [Features](docs/start/features.md)

[![ITPEval overview. Statement translation spans ten provers. Full-proof translation and the English round trip cover the four paper provers. The target prover checks the translated file.](paper/images/overview.jpg)](paper/images/overview.jpg)

> **Review branch.** This is a development snapshot. Full release qualification for the newer proof-session and ATP features is pending. [Release checks](docs/runtime/release.md)

## Start with an English claim

In Codex or Claude Code, ask “Write ‘every object is equal to itself’ as a Metamath assertion in `statement.mm` and check it with ITPEval.” Your agent writes the file and runs the installed native checker.

Once the agent has written the file, you can rerun `itpeval formalize metamath --check statement.mm` yourself.

ITPEval can also draft the file using a local model server or a hosted provider. For a local model, set `ITPEVAL_BASE_URL` and `ITPEVAL_MODEL`, then run `itpeval formalize metamath --text "Every object is equal to itself."` The same workflow supports all ten provers. [Install and check a statement](docs/guides/formalization-and-translation.md#formalize-your-own-text)

## Run on a Slurm cluster

From a project on shared storage, run `itpeval fleet lean-build --nodes=2 --ntasks-per-node=30 --cpus-per-task=1` inside a Slurm allocation. For Rocq, change `lean-build` to `rocq-build`. For PVS, use `pvs-build`. All ten provers take the same resource flags. This example allows up to 30 single-CPU tasks per node.

What can two nodes check at the same time? In a Lean or Rocq build, Lake or Make tells us which modules have all their imports ready. Metamath gives us a different way to divide the work. When we checked the 48,443 proofs in a revision of `set.mm`, both workers read the same database. One checked 24,222 proof labels and the other checked 24,221. Other provers can work on independent projects, theories or articles. For a batch of proposed proofs, use `itpeval fleet run`. [Project commands and measurements](docs/runtime/slurm.md)

Use the same CPU allocation to collect training data. From a Metamath project, run `itpeval fleet collect metamath --entrypoint base.mm client.mm --output ../training`. Read `../training/data/full_proofs.jsonl` for theorem statements paired with their complete label sequences. All ten provers use the same command and export supported whole proofs in their own syntax. Fleet also writes deduplicated source text and premise pairs when available. Add `--attempts attempts.jsonl` for feedback on a model’s own proofs. [Collect on Slurm](docs/runtime/slurm.md#collect-training-data) · [Proof forms and metadata by prover](docs/guides/training-data/export-a-dataset.md#train-a-whole-proof-generator)

For a Lean-only workflow, Lev adds build tracing, recovery options and independent kernel checks. [Lev](https://github.com/Robertboy18/lev)

## Prepare a project and verify a proof

From a checkout, install the Python package and Metamath. [Platform setup](docs/runtime/toolchains.md)

```bash
python -m pip install -e .
itpeval install metamath
```

The bundled Metamath project is small enough to see exactly what the checker cares about. Its `distinct` rule requires two different variables. Here we give it `x` and `y` and ask it to prove `|- pair x y`.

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

Try changing `vx vy distinct` to `vx vx distinct`. Metamath rejects the second proof because it uses `x` in both places. The theorem we asked it to prove stayed fixed. You can set up the same comparison for your own theorem by marking the part of its source a candidate may edit. To try a bundled exercise in VS Code, run `itpeval practice` with your prover ID. [Work with your own files](docs/guides/work-with-a-library.md) · [Try a VS Code exercise](docs/start/proof-completion.md)

## Extract a library for training

```bash
# Write declaration records and premise-selection examples.
itpeval dataset metamath --output ./metamath-dataset
```

Look up `pair-rule` in the exported premise records. You can see which earlier results were available when the author wrote the proof and which labels the proof actually used, including `pair-dv`. Use `--project DIR --entrypoint FILE` to ask the same questions of your library. The export records which of those answers each prover can give. [Combine libraries](docs/guides/extract-and-build-a-dataset/combine-libraries.md) · [Choose a training view](docs/guides/training-data/choose-a-view.md)

## Search for a proof with an ATP

Run E or Vampire on TPTP problems or ask for help on supported interactive goals. ITPEval checks completed interactive proofs in the original prover. [Automated proof search](docs/guides/automated-proving.md)

## Run an agent or evaluation loop

An agent can submit a full proof candidate or advance a native proof one action at a time. Save candidate edits, goals, and checker feedback with the project lock. Reuse setup and run independent checks across workers. [Agent examples](docs/guides/verification-and-learning.md) · [Measured throughput](docs/runtime/measurements/throughput.md)

```bash
# Record a rejected proof, its repair, and a fresh replay.
python -m itpeval.learning.example --prover metamath --cache ./cache \
  --output ./evidence/metamath
```

## Port a library with Codex or Claude Code

Ask your agent to port a named theorem and its dependencies to another prover, or say “Port this theorem to all nine other provers.” From a Lean project, the agent can open all nine workspaces with one command.

```bash
itpeval port all --from lean4 --main my_theorem
```

Each target has its own source files, progress ledger, native checks and final review. The agent maps definitions and writes the proofs. Rerun the command to resume each target. [Install the plugin](docs/agents/index.md#install-the-plugin) · [Use a local model or port to all targets](docs/guides/formalization-and-translation.md#port-to-all-nine-targets)

Use `itpeval port plan` to see which definitions occur in the source statement and which helpers the source proof used, when the extractor records those relations. Once the target statements are ready, `itpeval port prove` can assign their proofs to coding agents on Slurm. [Distributed proof writing](docs/runtime/slurm.md#write-port-proofs-on-slurm) · [Native proof checks and agent skills for ten provers](docs/agents/proof-checks.md)

## Import the translation benchmark

The benchmark has **2,634 aligned statement items across ten provers** and **74 proof items across four**. The paper’s experiments, source data, and reproduction commands live under [paper](paper/README.md). A release checkout can import the corpus with its original IDs and provenance. [Benchmark and paper](docs/benchmarks/translation.md) · [Dataset inventory](docs/new_data_description.md)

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

## Reference and licensing

[Python API](docs/reference/python.md) · [Agent skills](docs/agents/index.md) · [Backend capabilities](docs/reference/capabilities.md) · [Documentation preview](website/README.md)

The MIT license covers the original repository material. The dataset notices identify upstream licenses. [Repository license](LICENSE) · [Third-party notices](paper/data/third_party_licenses/README.md)

## Citation

If you use ITPEval in your research, please cite our paper.

Jiayi Wu, Robert Joseph George, and Anima Anandkumar. *ITPEval: Benchmarking Formal Translation Across Interactive Theorem Provers*. arXiv:2607.19407, 2026. [Paper](https://arxiv.org/abs/2607.19407) · [BibTeX](https://arxiv.org/bibtex/2607.19407)
