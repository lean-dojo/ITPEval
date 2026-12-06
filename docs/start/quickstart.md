# Quickstart

We’ll start with `2 + 2 = 4`, a theorem you can check in your head. Let’s see what Lean accepts as a proof. If you’re new to ITPEval, start with [installation](#installation).

## Check a file

Save this as `MyProof.lean`. Lean already knows about natural numbers, so you can run the example in an empty directory.

```lean4
-- The two sides reduce to the same natural number.
theorem two_plus_two : 2 + 2 = (4 : Nat) := by
  rfl
```

<div class="interface-switch" data-label="Check a file" markdown="1">
<section class="interface-panel" markdown="1">

### Check a file in Python

```python
from pathlib import Path

from itpeval.itp import run_itp

# Run Lean on the saved source file.
result = run_itp(prover="lean4", code_path=Path("MyProof.lean"))
print(result.ok)
```

```text
True
```

`True` means Lean accepted the file. If you get `False`, read `result.stdout` and `result.stderr` for Lean’s explanation.

</section>
<section class="interface-panel" markdown="1">

### Check a file at the command line

```bash
# Check the saved Lean file and print the result.
itpeval eval --prover lean4 --file MyProof.lean
```

</section>
</div>

Why did `rfl` work? Lean can compute both sides of the equality, and both give `4`. Change the right-hand side to `5`, save the file and run the same check again. This time Lean rejects the proof.

For your own project, keep the file with anything it imports. You can use another prover’s ID and its native files in the same interface. [Check your own project](../guides/work-with-a-library.md#check-a-file-you-already-have) · [Find your prover](../provers/index.md)

## The task

Now suppose you want to compare two proofs of the same theorem. ITPEval comes with a small task for that. It fixes the claim that every natural number equals itself, $\forall x \in \mathbb{N},\; x = x$. You get to fill in the line after `by`. [How to read a theorem](reading-proofs.md)

```lean4
-- The statement stays fixed. The candidate supplies the proof after "by".
theorem itpeval_target (x : Nat) : x = x := by
  rfl
```

## Verify a candidate

<div class="interface-switch" markdown="1">
<section class="interface-panel" markdown="1">

### Python

```python
import os
from pathlib import Path

from itpeval.backends.registry import curated_project, get_backend
from itpeval.environments import prepare_project
from itpeval.verification import verify

# Lock the sources and the installed Lean compiler.
prefix = Path(os.getenv("ITPEVAL_PREFIX", Path.home() / ".local/share/itpeval/toolchains/current"))
project = prepare_project("lean4", curated_project("lean4"), prefix=prefix, cache=Path("cache"))

# Read the target from the project's manifest, then submit a proof fragment.
task = get_backend("lean4").build_task(project)
result = verify(task, "rfl", prepared=project)
print(result.checker_outcome, result.task_success)
```

```text
accepted True
```

Lean accepted `rfl`, and `task_success` is `True` because it proves the required theorem under the task’s rules. Try replacing `"rfl"` with `"exact Eq.refl x"`. You’ll get the same verdict with a different proof.

</section>
<section class="interface-panel" markdown="1">

### Command line

```bash
# With no project argument, prepare the bundled Lean task.
itpeval prepare lean4 --cache ./cache > project.json
lock=$(python -c 'import json; print(json.load(open("project.json"))["lock_path"])')

# Reuse that lock to check a candidate and print its evidence as JSON.
itpeval verify-task --lock "$lock" --candidate 'rfl'
```

The JSON record includes the checker’s verdict, task success and diagnostics. Try `--candidate 'exact False.elim'` to see Lean’s type error. Add `--summary` for a short terminal result.

</section>
</div>

## Installation

Choose your setup for [macOS](../runtime/toolchains.md#macos), [Windows](../runtime/toolchains.md#windows), or [Linux](../runtime/toolchains.md#linux). Each path installs the Python package and Lean, then sets `ITPEVAL_PREFIX` for the examples above.

<!-- release-downloads -->

## Use a library project

Pick a prover you already use. Its guide opens a real project and shows where one theorem gets its proof. If you’d like to edit a proof yourself, open the VS Code exercise. [Prover guides](../provers/index.md) · [VS Code exercises](proof-completion.md#choose-your-prover) · [More things to try](features.md)
