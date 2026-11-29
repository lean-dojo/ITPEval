# Execution and caching

Prepare a project once, then use its lock to check proofs, explore revisions, or schedule a batch.

- <span id="reuse-work-across-checks"></span><span id="reuse-compiled-hol4-dependencies"></span><span id="fixed-metamath-databases-and-acl2-events"></span>[Reuse check and dependency results](execution/cache.md) — Reuse evidence for identical submissions or compiled imports for changed proofs.
- <span id="manage-document-revisions"></span><span id="fork-and-save-a-document"></span>[Document revisions](execution/document-revisions.md) — Check edits, fork an alternate version, or save a revision for another worker.
- <span id="check-several-candidates-in-parallel"></span><span id="time-and-memory-limits"></span>[Schedule proof checks](execution/scheduling.md) — Stream a batch with per-prover concurrency caps and resource limits.
- [Slurm builds and proof checks](slurm.md) — Build one Lean project or distribute native checks across allocated CPU nodes.
- <span id="native-interaction"></span>[Native proof sessions](execution/native-interaction.md) — Inspect goals, apply actions, and save or fork a proof session.
- <span id="measure-your-workload"></span><span id="library-dependent-runtime-protocol"></span><span id="startup-and-negative-cases"></span>[Benchmark a workload](execution/benchmark-workloads.md) — Measure startup, checking, and rejection behavior on your machine.
- <span id="optional-lean-tools"></span><span id="reproduce-the-optional-native-interfaces"></span>[Optional native interfaces](execution/optional-interfaces.md) — Install and reproduce the additional Lean and Rocq interfaces.
