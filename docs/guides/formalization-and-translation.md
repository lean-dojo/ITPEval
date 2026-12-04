# Formalization and translation

## Formalize your own text

Let’s start with “Every object is equal to itself” and write it in Metamath. On x86-64 Linux, install ITPEval and the Metamath checker in your working environment. On Slurm, do this on a CPU node and run the checks there too. [Platform prerequisites](../runtime/toolchains.md)

```bash
python -m pip install 'itpeval @ git+https://github.com/lean-dojo/ITPEval.git@release'
itpeval toolchains install metamath
```

**If you’re using Codex or Claude Code**, paste the sentence into your session or save it in `claim.txt`. For the file version, ask “Read `claim.txt` and write the assertion in `claim.mm`. Check it with `itpeval formalize metamath --check claim.mm`, then show me where the assertion says that an object equals itself.” Open the file your agent wrote. You can edit it and rerun that check locally without a model key.

**Using a local model.** Start your model server with an OpenAI-compatible chat completions endpoint. Set its API base URL and the exact model ID it serves. For a server on the same CPU node, a typical setup looks like this.

```bash
export ITPEVAL_BASE_URL=http://127.0.0.1:8000/v1
export ITPEVAL_MODEL=my-served-model
itpeval formalize metamath --text "Every object is equal to itself."
```

Open `statement.mm` in the current directory. To read from a file, use `itpeval formalize metamath claim.txt`; this writes `claim.mm` beside the input. The core package can call the local server. Set `ITPEVAL_API_KEY` if your endpoint requires a bearer token. Use `--max-tokens` to fit its context window.

**Using a hosted model directly.** Install the `evaluation` extra and set the provider key. With `ITPEVAL_BASE_URL` unset, the default model is `claude-sonnet-4-6` and its key is `ANTHROPIC_API_KEY`. The `--model` option selects another configured provider model.

All ten targets accept `itpeval formalize PROVER --check FILE`. For Metamath, this checks that the native checker accepts a draft assertion written with `$a`. A proved theorem uses `$p`. Compare the definitions, hypotheses and conclusion with the source before proving the claim. Relative Metamath database includes resolve from the draft's directory. [Check a fixed proof target](../reference/task-manifests.md)

## Translate your own theorem

Say you already have a Lean proof in `DoubleFlip.lean` and want to see how it reads in Rocq. Install Rocq, then ask your coding agent “Translate the theorem and proof into `DoubleFlip.v` and run `itpeval port check DoubleFlip.v --prover rocq`.” Open the two files side by side. Do they make the same assumptions and reach the same conclusion? For a project port, the plugin keeps that review together with the dependencies and target build. [Install the port plugin](../agents/index.md#install-the-plugin)

For a **statement draft** from your local or hosted model, give the source language, target and file. This example writes `DoubleFlip.v` beside the original and checks it with Rocq. If the file declares several theorems, select one with `--main NAME`.

```bash
itpeval formalize rocq --from lean4 DoubleFlip.lean
```

## Port to all nine targets

From the source project, ask your agent “Port `double_flip` to all nine other provers. Check each proof and tell me which targets still need work.” The plugin tool is `port_all`. Run the same operation in a terminal.

```bash
itpeval port all --from lean4 --main double_flip
```

A coding agent backed by a local model can follow the same port instructions through the CLI. Give it the source project, shell access on your CPU node, and the port skill. It can write a proof, read a native error, edit the file and retry. [Port skill](../../plugins/itpeval/skills/port-a-library/SKILL.md)

For a library port, inspect the source dependencies with `itpeval port plan`. After choosing target statements and reusable lemmas, run `itpeval port prove` to give independent proofs to workers inside your allocation. [Distributed proof writing](../runtime/slurm.md#write-port-proofs-on-slurm) · [What counts as a checked proof?](../agents/proof-checks.md)


For a project directory named `my-lean`, `itpeval port all` creates `my-lean-ports/rocq/port.json`, `my-lean-ports/metamath/port.json` and a ledger for every other target. The agent works in those target directories and runs each native check, build and audit. Run the same command again to resume. Use `--target DIR` to choose the output parent. The launcher accepts any bundled prover as the source.

To generate and check all nine **statement drafts**, install their native tools once with `itpeval toolchains install all`. Configure your local server or hosted provider and add the file containing the named declaration.

```bash
itpeval port all --from lean4 --main double_flip --draft DoubleFlip.lean
```

Each target gets an editable `Ported` file with its native extension. The JSON report lists each file, the drafting model, whether it was generated or rechecked, and any checker diagnostic. A failed target leaves the others running. A retry rechecks saved drafts and requests only missing drafts. For a changed source declaration, choose a fresh output directory. The ledger keeps the theorem open for proof and review.

## Released evaluation workflows

| Task | Input | Output | Released benchmark scope |
|---|---|---|---|
| Autoformalization | A theorem statement in English | A formal statement | Lean 4 alone, or Lean 4, Rocq, Isabelle/HOL and HOL Light together |
| Auto-informalization | One or more formal versions of a theorem | An English statement of its assumptions and conclusion | The same two configurations, as the middle step of a round trip |
| Cross-prover statement translation | A formal statement in one prover | A formal statement in another | Ten provers, 90 directed source–target pairs |
| Cross-prover proof translation | A proof in one prover | A complete proof file for another | Lean 4, Rocq, Isabelle/HOL and HOL Light |

## Autoformalization

“The square of every real number is nonnegative” becomes `∀ x : ℝ, 0 ≤ x ^ 2` in Lean. The quantifier covers every `x`, `ℝ` fixes the domain, and `0 ≤ x ^ 2` states the claim. The round-trip experiment leaves the proof open. [Paper, §4.7](https://arxiv.org/html/2607.19407v1#S4.SS7)

<details markdown="1">
<summary>What changes if the model writes ℕ?</summary>

The claim then ranges over natural numbers. It has a smaller domain than the English sentence, which also covers negative numbers and noninteger real numbers. Both statements can be valid and still express different claims.

</details>

## Auto-informalization

Ask the model to express a formal statement's domain, assumptions, and conclusion in English. In the square example, `ℝ` becomes “real number” and `0 ≤` becomes “nonnegative.” The saved round trip records the English claim in `step2_nl`. To explain how the theorem was proved, read the proof as well. [Worked proof explanation](../start/reading-proofs.md#what-is-a-proof-explanation)

## Cross-prover translation

Full-proof translation produces both the theorem statement and its proof in the target language. If the target claim is already reviewed, use a proof-completion task to fill its proof. [Fixed-target proof tasks](../reference/task-manifests.md)

From the checkout, use `--dry-run` to review a Lean-to-PVS task selection and preview its prompt locally.

```bash
# Preview the first Babel-formal statement in this translation direction.
python -m eval.pipeline.translation.run --sources babel-formal --ids 1 \
  --src lean4 --tgt pvs --model claude-sonnet-4-6 --dry-run
```

Remove `--dry-run` when the target prover and model provider are ready. [Run a translation](../benchmarks/translation.md#quick-start)

## Round-trip evaluation

The cycle runner starts with English, generates a formal statement, turns it back into English, then generates a second formal statement. Read the intermediate English along with the first and last formal outputs to locate where a change entered the cycle.

In the paper’s worked example, a logarithm problem formalized over natural numbers in the reference came back with real-valued variables. The generated Lean versions preserved that change through both passes. A reader comparing only the two generated versions could miss the change of domain. [Worked example, Appendix E.1](https://arxiv.org/html/2607.19407v1#A5.SS1.SSS0.Px1)

To try the same problem, run the following from the repository root. Install the evaluation extra and target provers and configure a model provider for the generation step. [Evaluation setup](../benchmarks/translation.md#quick-start)

```python
# Select the paper's worked example from the released miniF2F records.
import json
from pathlib import Path

records = Path("paper/eval/data/minif2f_nl4itp.jsonl").read_text(encoding="utf-8").splitlines()
record = next(line for line in records if json.loads(line)["name"] == "aime_1983_p1")
# Keep only the selected record so the round trip processes one problem.
folder = Path("build/aime-round-trip")
folder.mkdir(parents=True, exist_ok=True)
(folder / "input.jsonl").write_text(record + "\n", encoding="utf-8")
```

```bash
# Generate all three stages with the configured model, then verify the formal outputs.
export ITPEVAL_RESULTS_DIR="$PWD/build/aime-round-trip/results"
python -m eval.pipeline.cycle.run --data build/aime-round-trip/input.jsonl --cycle 2 --model claude-sonnet-4-6
python -m eval.pipeline.cycle.verify --cycle 2 --model claude-sonnet-4-6
```

Use `--cycle 1` in both commands for Lean alone. Cycle 2 saves the English description as `step2_nl` and the first and final Lean outputs as `step1_lean4` and `step3_lean4`, alongside the other three provers’ outputs. The verifier writes a sibling file ending in `_verified.jsonl`.

## Semantic equivalence in Lean

Lean BEq tries to prove both $G \Rightarrow R$ and $R \Rightarrow G$ for a generated statement $G$ and reference $R$. Read each direction separately. If the budget expires before both proofs are found, the result is *equivalence not established*. [Paper, §3.4](https://arxiv.org/html/2607.19407v1#S3.SS4)

Run BEq on verified Lean-target **statement translations** saved by the translation pipeline. Give it the results JSONL for your run. The checker resolves Lean references from the statement shards or the archived paper records. For declarations in your own prepared Lean project, the Python API also exposes a bidirectional check. [Python API](../reference/python.md)

```bash
# Supply the verified translation results file as the positional argument.
python -m eval.pipeline.beq.beq_check translations.jsonl --target lean4 --output-dir ./build/beq
```
