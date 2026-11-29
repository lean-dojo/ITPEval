# Proof task manifests

A completion manifest makes a theorem available as a proof task. It says which theorem must be proved, what part of the source a candidate can replace and what the verifier must observe to accept it. Save the manifest as `completion.json` in your project before preparing the lock. You can use `itpeval eval` to check a whole file directly. [Check a file you already have](../guides/work-with-a-library.md#check-a-file-you-already-have)

You can submit a proof fragment, a revised file or the full set of project files. ITPEval finds the target in the locked source and checks that the edit stays inside the chosen proof region.

The environment also fixes imported libraries. If the proof needs a lemma from Mathlib or the Rocq Stdlib, prepare that dependency before writing the task. [Lean libraries](../provers/lean4.md#libraries) · [Rocq libraries](../provers/rocq.md#libraries)

## Define the theorem and the editable region

Suppose `Hello.lean` contains `theorem exampleTarget : True := True.intro`. This manifest lets a candidate replace `True.intro`. Lean still checks the candidate against `exampleTarget` with the original statement `True`. For other syntax, open the proof-completion exercise for your prover. [Exercises for all ten provers](../start/proof-completion.md#choose-your-prover)

```json
{
  "schema_version": 1,
  "entrypoint": "Hello.lean",
  "files": ["Hello.lean"],
  "anchor": "theorem exampleTarget : True := True.intro",
  "target": "exampleTarget",
  "statement": "True",
  "proof_slot": "True.intro",
  "allowed_edits": ["True.intro", "False.elim"]
}
```

| Field | What to put in it |
| --- | --- |
| `entrypoint` | The source path relative to the project root |
| `files` | The entrypoint and any other source or build files the checker needs. Include `ROOT` for an Isabelle session or the theory driver and `Holmakefile` for HOL4. |
| `anchor` | Text that identifies the target declaration and occurs exactly once in the source. Include the reference proof or proof fragment in this span. |
| `target`, `statement` | The theorem’s native name and the proposition it must prove |
| `proof_slot` | The exact text to replace. It must occur once within `anchor`. |
| `observer_anchor` | Optional text marking a separate native observation point, such as the end of a Rocq section |

Binders, imports, local variables and namespaces all remain fixed. For Lean or Rocq modules that use local dependencies, include each source in `files` and list the paths in compilation order in `dependency_sources`. The native checker compiles them in the attempt directory before checking the entrypoint. Use `budgets` to set a versioned resource budget.

## Choose the edits and require evidence

`allowed_edits` lists complete fragments the project owner has reviewed for this task. You can include edits that are permitted but fail to prove the statement, such as `False.elim` against the example above. A training loop can learn from the native diagnostic.

Where the backend supports it, `proof_atoms` allows bounded sequences of reviewed commands or labels. Lean supports `<;>`, Rocq accepts semicolon-separated tactics followed by a period, and HOL tactics use `THEN`. Metamath accepts premise labels, Mizar accepts reviewed statements one per line and PVS accepts `then` with reviewed commands. Native checkers execute with the permissions of the invoking account, so the manifest, allowed edits, source and libraries are trusted inputs.

After preparing a project, use the same command for a proof completion on any of the ten provers. The lock selects the prover, and the manifest names the target, proof slot and allowed assumptions.

```bash
itpeval verify-task --lock "$LOCK" --candidate-file proof.txt --summary
```

Exit code 0 means the candidate passed the task, 1 means it failed, and 2 means ITPEval could not establish a verdict. Omit `--summary` for the JSON evidence, including the native output and diagnostics. The checks depend on the prover.

| Prover | What the strict proof-completion profile checks |
| --- | --- |
| Lean 4 | Checks the target against the manifest type and reads `#print axioms`. Rejects `sorryAx` and dependencies outside `allowed_assumptions`. |
| Rocq | Checks the target type and collects `Print Assumptions` for that target in its own receipt. Rejects unlisted assumptions. Other declarations printed by the project have no bearing on that receipt. |
| Metamath | Verifies the proof and disjoint-variable conditions. Compares the transitive axiom labels from `show trace_back /axioms` with `allowed_assumptions`. |
| Isabelle | Checks the named theorem in its session and inspects its derivation for skipped proofs. |
| HOL4 and HOL Light | Checks the named theorem's conclusion and requires an empty list of local hypotheses. Global axiom dependencies are a separate property. |
| Agda | Checks a witness referring to the named definition in safe mode, including its imports. |
| ACL2 | Requires native admission of the named theorem event in the resulting ACL2 world. |
| Mizar | Verifies the target in the accommodated article against the selected environment. |
| PVS | Replays ProofLite with oracles disabled. Requires the named target, declared obligations and complete native totals. Include generated TCC names in `obligations` when the task specifically requires them. |

Only Lean, Rocq and Metamath in this table enforce a target-level allowlist of transitive assumptions. The other profiles record the reviewed context and apply their own checks. PVS supports multiple named obligations. The other built-in profiles require a single named target.

For a separately authored Lean challenge and solution, stable Lean 4.36 provides `lake comparator` in a project with a trusted `comparator.json`. It compares the target statements, checks permitted axioms and replays the proof. `lake comparator --paranoid` also runs the bundled external checkers. These are separate Lake commands. [Lean 4.36 comparator reference](https://github.com/leanprover/lean4/blob/v4.36.0/src/lake/Lake/CLI/Help.lean#L416-L514)

In a 4.36.0 CPU-node test, Comparator accepted a valid theorem and rejected both a changed proposition and a proof relying on an extra axiom. The cluster's original Bubblewrap lacked `--clearenv`. We used Bubblewrap 0.11.2 and a standard filesystem layout with a real `/home` directory to exercise Lake's sandbox. With the standard three permitted axioms (`propext`, `Quot.sound`, `Classical.choice`), paranoid replay passed. With an empty allowlist, ordinary Comparator accepted the same axiom-free theorem, while paranoid replay failed because the bundled Nanoda checker reported a missing `propext` declaration. Record the exact policy and checker diagnostic alongside the verdict.

```python
# Load the fixed target and evaluate only the proposed edit.
from pathlib import Path
from itpeval.backends.projects import build_task
from itpeval.environments import load_project
from itpeval.verification.service import verify

def check_fragment(lock_path: Path, candidate: str):
    prepared = load_project(lock_path)
    task = build_task(prepared)
    return verify(task, candidate, prepared=prepared).to_dict()
```

`curated_task(prover, environment_id)` provides a small packaged benchmark with reviewed target witnesses. `build_task(prepared, manifest_path)` builds the project's own target. The returned records share the same verification, session, scheduling and reward interfaces. Artifact and statement checks report checker acceptance separately from proof completion.

Prepare a resolved toolchain and library configuration with `itpeval --prefix PREFIX prepare --manifest ENVIRONMENT.json --cache CACHE`. The manifest supplies the prover, project, libraries, imports and options. Alternatively, `itpeval --prefix PREFIX prepare PROVER --project DIR --cache CACHE` freezes a local project directly. Both commands print the path to the resulting lock. `verify-task --lock LOCK --candidate FRAGMENT` checks the project's default completion manifest.

For Metamath, PVS, Isabelle's single-proposition lemma profile, Agda, ACL2 and Mizar, copy the complete statement from its declaration. The builder checks the full source-delimited statement, including internal whitespace. Isabelle accepts the content of a quoted proposition. Lean, Rocq, HOL4 and HOL Light instead use native type or term comparison for their target observers.


## Submitting a document revision

`verify_document(task, document, prepared=prepared)` accepts a UTF-8 string or bytes containing the complete entrypoint. The service supplies its locked siblings. To submit the entire file set, pass `Artifact.from_files(entrypoint, files)`, where `files` maps project-relative names to bytes. Each sibling, the entrypoint path, and the bytes before and after the proof slot must match the reviewed task. Both the original project source and the instrumented source produced by `assemble` are supported.

The service extracts the submitted proof from its slot and checks it with the same native target witness used by `verify`. Evidence includes `submitted_artifact:<id>` in `evidence_references`. For a native check, `artifact_id` identifies the assembled checker input. A changed target, missing declaration, added assumption, or changed sibling gets `not_run`, `policy_rejected`, and `target_preservation="violated"`, with the submitted artifact's ID. An authorized empty slot gets `incomplete`.

`DocumentSession.submit_document(handle, document)` records each whole-document submission as a revision, including policy rejections. Calling `finalize(handle)` verifies that exact revision again. `replay_documents(documents)` resets the session and returns each revision’s observation in submission order. A subsequent `submit(handle, candidate)` switches back to fragment input. The CLI exposes both document forms through `verify-task --document-file FILE` and `verify-task --artifact-json BUNDLE.json`.
