# Export a training dataset

We’ll use a proof from a library and a pair of attempts at another theorem. The first attempt fails and the second fixes it. Run the example from the checkout with Metamath installed. To write Parquet as well as JSONL, run `python -m pip install -e '.[parquet]'`. [Use your own library](../extract-and-build-a-dataset/extract-a-library.md#extract-your-own-project)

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

Choose a fresh output directory. JSONL needs only the Python standard library. Add `--style chat` for conversational rows. Repeat `--bundle` and `--episodes` to combine inputs, or use `--catalog libraries.json` for a library collection. Add `--lock` for live verifier tasks. [Library catalogs](../extract-and-build-a-dataset/combine-libraries.md)

For [Slurm collections](../../runtime/slurm.md#collect-training-data), copy the run directories to your training machine and merge them offline. Live rewards need access to the recorded locks and toolchains.

```bash
itpeval training-data native --collection build/lean-training build/metamath-training \
  --output build/mixed-training --format parquet
```

`manifest.json` counts rows by view. Pretraining writes identical source text once and keeps its origins. Whole-proof rows are unique per declaration in a locked environment. Retrieval uses in-scope premises observed in the proof. An accepted attempt supplies a fine-tuning row. Repair and preference pairs also need a failed attempt.

## Train a whole-proof generator

Open `full_proofs.jsonl` and look at one row. What would your model see? Usually `prompt` is the declaration with a `<PROOF>` gap. For ACL2, HOL Light and PVS it’s the theorem name and native statement. In all ten provers, `completion` is the whole proof as the author wrote it. The table below lists the forms you can collect in JSONL or Parquet.

`metadata` records the type, imports, context ID, checking status and completion kind. Read `[proof_start_byte, proof_end_byte)` from `proof_source_path` and check the file against `proof_source_sha256` to recover the proof text. The declaration has its own file, hash and range. Excluding either file by source hash excludes the row. Keep proof-derived metadata out of evaluation prompts.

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

For the nine provers beyond Lean, decode `metadata.native_evidence_json` to read the fields in the last column. They are attached automatically. For example, the bundled Metamath theorem `pair-rule` has the prompt `pair-rule $p |- pair x y $= <PROOF> $.` and completion `( pair-dv ) ABC`. Its stack trace ends with `|- pair x y`. A library declaration can still supply source or retrieval data when the extractor cannot identify its proof boundaries.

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

Native candidate trials remain in the search receipt. For example, a Metamath row can record a checked completion plan while assigning the reward only to the final executed proof. A Mizar row keeps rejected justifications alongside the accepted edit. [Search with native actions](../automated-proving/native-actions.md#search-with-native-actions)

For a portfolio, call `replay_portfolio()` and write its winning episode as one JSONL record for `--native-episodes`. Keep the portfolio itself for unsuccessful branches. [Explore alternate proof branches](../automated-proving/branch-and-replay.md#explore-alternate-proof-branches)

Load the resulting files with [Hugging Face Datasets](load-datasets.md).
