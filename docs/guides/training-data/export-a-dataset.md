# Export a training dataset

Run from the checkout with Metamath installed. For Parquet, install ITPEval with `python -m pip install -e '.[parquet]'`. [Extract your own project](../extract-and-build-a-dataset/extract-a-library.md#extract-your-own-project)

```bash
# Export the library and read the path to the resulting bundle.
bundle=$(itpeval dataset metamath --output build/training-inputs |
    python -c 'import json, sys; print(json.load(sys.stdin)["bundle"])')
# Record a failed proof attempt and its successful revision.
python -m itpeval.learning.example --prover metamath --show-attempts \
  --cache build/training-cache --output build/training-inputs/metamath-episode

# Write training datasets from the library and the proof episode.
itpeval training-data native --bundle "$bundle" \
  --episodes build/training-inputs/metamath-episode/episodes.jsonl \
  --output build/training-native --format both
```

Use `--format jsonl` for a standard-library-only export. Repeat `--bundle` and `--episodes` to combine inputs from different provers. Use `--style chat` for conversational fine-tuning, preferences, and prompt-only data. Choose a fresh output directory for each export.

Use `--catalog libraries.json` for multiple bundles. Add `--episodes` or `--lock` to include proof-training inputs. [Combine libraries across provers](../extract-and-build-a-dataset/combine-libraries.md)

To train on multiple provers together, pass the output directories from your Fleet runs. You can copy those directories to a training machine and merge them offline. The exporter reads the recorded library bundles and proof episodes, deduplicates overlapping sources, and keeps the prover and environment on each observation. For live rewards, run the verifier where it can reopen the recorded environment locks and toolchains.

```bash
itpeval training-data native --collection build/lean-training build/metamath-training \
  --output build/mixed-training --format parquet
```

[Collect the inputs on Slurm](../../runtime/slurm.md#collect-training-data)

Retrieval labels use resolved, in-scope premises observed in the proof. An accepted first attempt can supply a fine-tuning row. Repair and preference rows also need a failed attempt. The manifest counts rows for every view.

## Train a whole-proof generator

All ten built-in provers can produce `full_proofs.jsonl` or `full_proofs.parquet` from supported library declarations. Feed the model `prompt` and train it to generate `completion` in one go. Every answer is the complete authored proof unit copied from the locked project. The prompt shows the declaration with `<PROOF>` in the gap. For ACL2, HOL Light and PVS, it gives the name and native statement, since the proof is a whole event, a theorem-valued expression, or a strategy stored separately.

`metadata` gives the name, native statement, imports, context ID, checking status, and completion kind. To retrieve the exact answer, read the bytes at `[proof_start_byte, proof_end_byte)` from `proof_source_path` and verify the file against `proof_source_sha256`. The declaration has its own file, hash and range. The exporter deduplicates declarations within a locked environment and honors a source-hash holdout on either file. Keep proof-derived metadata out of the model prompt when measuring generation accuracy.

| Prover | What the model generates | Evidence available alongside it |
|---|---|---|
| Lean 4 | A term, tactic block or equation proof | Kernel type, axioms and referenced constants. The exporter skips `sorryAx` dependencies. Optional infoview gives goals before and after tactics. |
| Rocq | The sentences of a named proof through `Qed.` or `Defined.` | Compiler locations, `Print Assumptions` and RocqIDE goals by sentence, including shelved goals. The export requires closure under the global context. |
| Isabelle/HOL | A named Isar proof, such as `using … by …` or `proof … qed` | Checked fact, hypotheses and theorem dependencies. Skipped proofs and facts with oracle dependencies are excluded. |
| HOL4 | The tactic expression between `Proof` and `QED` in a named `Theorem` declaration | Exported theorem, hypotheses, axiom and oracle tags. |
| HOL Light | The OCaml right-hand side of a single named theorem binding | Compiler binding and closed kernel theorem value. |
| Agda | Consecutive top-level defining clauses for a theorem returning built-in equality | Safe-mode recheck, module goals and constraints. The collector currently handles direct clauses and skips `with` and `rewrite` forms. |
| ACL2 | The original top-level `defthm` or `defthmd` event, including any hints | Event replay with proof checking enabled, used runes and a reference to the enabled theory in the bundle. |
| Metamath | The original compressed or uncompressed label sequence of a `$p` proof | Database verification and a reconstructed stack trace, mandatory hypotheses and disjoint-variable pairs. |
| Mizar | An explicit `proof … end`, `by` or `from` justification | Checked article and references from the verifier's justification tree. |
| PVS | An inline ProofLite block, a named block in a `.prl`, or the strategy from an unambiguous saved `.prf` | Fresh replay with external oracles disabled. The named formula and the theory's generated type-correctness conditions must close. |

For the nine provers beyond Lean, decode `metadata.native_evidence_json` to read the fields in the last column. They are attached automatically. For example, the bundled Metamath theorem `pair-rule` has the prompt `pair-rule $p |- pair x y $= <PROOF> $.` and completion `( pair-dv ) ABC`. Its stack trace ends with `|- pair x y`. A library declaration can still supply source or retrieval data when its proof form has no supported boundary.

With Fleet's `--infoview`, `metadata.infoview` lists observed tactics, their source spans, and Lean's goals before and after. Nested rewrites can have their own observations. The field is `null` if tracing was off and an empty list if the tracer recorded no goal changes inside the proof. Goal text includes local hypotheses when Lean reports them. [Collect on Slurm](../../runtime/slurm.md#collect-complete-lean-proofs)

For example, these fields come from the FloatLib theorem that identifies a bit shift with exponentiation. The entire answer is one Lean expression. [FloatLib source](https://github.com/lean-dojo/FloatLib/blob/7835e85cafd3cc9af7ebfe194fa36c51f5e7a97c/FloatLib/Numerics/Packed/Basic.lean#L250-L251)

```json
{
  "prompt": "/-- `pow2` is a power of two. -/\ntheorem pow2_eq (k : Nat) : pow2 k = 2 ^ k := <PROOF>",
  "completion": "by simp [pow2, Nat.shiftLeft_eq]",
  "metadata": {
    "name": "FloatLib.Numerics.Packed.pow2_eq",
    "infoview": [{
      "tactic": "simp [pow2, Nat.shiftLeft_eq]",
      "before": "k : Nat\n⊢ pow2 k = 2 ^ k",
      "after": "no goals",
      "start_byte": 12693,
      "end_byte": 12722
    }]
  }
}
```

## Export native goal and action data

Pass a goal/action episode from a [native agent run](../verification-and-learning/search-with-an-agent.md#use-native-goals-in-an-agent) to `--native-episodes`. Repeat the option to combine provers. You can also include library bundles or document-level proof episodes in the same export.

```bash
# Export one row per native action, including actions the prover declined.
itpeval training-data native --native-episodes build/rocq-native-episodes.jsonl \
  --output build/native-steps --split train --format both
```

Each `proof_steps` row includes the prior committed state, the attempted action, its feedback, and whether that action advanced the session. Decode `before.native_json` and `feedback.native_json` to read the prover-specific fields. The last row keeps the checker evidence when final verification ran. Rewards attach to verified proof candidates. A separately checked PVS strategy appears with `final_match="same_locked_target"` and a null action reward.

`atp_json` keeps the suggestion, proof revision, solver output, and any checker evidence for an applied action. A HOL episode can record a search for each closed subgoal. An unresolved final search goes in `unapplied_atp_json`, or in the episode file when there are no actions. [Search during a proof](../automated-proving/search-a-proof-state.md)

Native candidate trials remain in the search receipt. For example, a Metamath row can record a checked completion plan while awarding credit only to the final executed proof. A Mizar row keeps rejected justifications alongside the accepted edit. [Search with native actions](../automated-proving/native-actions.md#search-with-native-actions)

For a portfolio, call `replay_portfolio()` and write its winning episode as one JSONL record for `--native-episodes`. Keep the portfolio itself for unsuccessful branches. [Explore alternate proof branches](../automated-proving/branch-and-replay.md#explore-alternate-proof-branches)

Load the resulting files with [Hugging Face Datasets](load-datasets.md).
