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

For Lean 4, use `full_proofs.jsonl` or `full_proofs.parquet`. Feed the model `prompt`, the original declaration with its proof replaced by `<PROOF>`. Train on `completion`, the complete original proof text. This includes single-term proofs, tactic blocks, and proofs by equations. Rows come from kernel-checked theorems with a complete native source range. The exporter skips declarations that depend on `sorryAx` and deduplicates repeated declarations in the same locked environment.

`metadata` keeps the qualified name, printed type, module imports, source path and SHA-256, UTF-8 byte offsets, context ID, axioms, and constants used by the proof. Use the environment and source prefix to recover surrounding namespaces and local notation when replaying a theorem. Keep the metadata separate from the model input when evaluating proof generation.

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
