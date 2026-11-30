# Features

If you have a proof open, start with that file. If you’re trying ITPEval for the first time, the quickstart gives you a theorem and shows exactly what Lean prints. [Quickstart](quickstart.md) · [What’s tested for each prover](../reference/capabilities.md)

## Check and write proofs

- [Check a file](../guides/work-with-a-library.md#check-a-file-you-already-have) with its project imports.
- [Repair and replay a proof](../guides/verification-and-learning/check-and-replay.md) against a fixed theorem and allowed assumptions.
- [Run a proof agent](../guides/verification-and-learning/search-with-an-agent.md#use-native-goals-in-an-agent) that reads goals and submits native actions.

## Search, branch, and replay

- [Run E or Vampire on a TPTP problem](../guides/automated-proving/run-a-solver.md).
- [Use a prover bridge](../guides/automated-proving/prover-bridges.md) to discharge a supported goal inside a proof.
- [Branch from a checkpoint](../guides/automated-proving/branch-and-replay.md) and replay a successful proof.

## Extract libraries and train models

- [Extract declarations and premises](../guides/extract-and-build-a-dataset/extract-a-library.md) or [combine libraries across provers](../guides/extract-and-build-a-dataset/combine-libraries.md).
- [Choose training data](../guides/training-data/choose-a-view.md) for whole-proof generation, proof repair, retrieval or reinforcement learning.
- [Score model outputs](../guides/verification-and-learning/verifier-rewards.md) with the native verifier.

## Formalize, explain, and translate

- [Formalize English claims or explain formal statements](../guides/formalization-and-translation.md).
- [Port a theorem](../guides/formalization-and-translation.md#translate-your-own-theorem) to one or all other supported provers. [Translation benchmark](../benchmarks/translation.md#dataset-scope)
- [Compare two Lean statements](../guides/formalization-and-translation.md#semantic-equivalence-in-lean) by proving each direction.

## Run larger jobs and add a prover

- [Build and check on Slurm](../runtime/slurm.md) or [schedule a batch of independent checks](../runtime/execution/scheduling.md).
- [Reuse verdicts, imports and warm workers](../runtime/execution/cache.md).
- [Add a prover backend](../reference/extending-a-backend.md) or [give your coding agent a prover skill](../agents/index.md).
