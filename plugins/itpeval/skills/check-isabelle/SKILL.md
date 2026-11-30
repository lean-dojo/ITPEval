---
name: check-isabelle
description: Check an Isabelle/HOL port in its named session and inspect exported facts, locales, skipped proofs and oracle dependencies.
---

# Check an Isabelle/HOL proof

Build the session declared in `ROOT` with `isabelle build -D .` and keep `quick_and_dirty` disabled. Look up the fully qualified exported fact with `thm`. For a locale result, check the premises after export or interpretation. A local assumption can become a prerequisite of the exported theorem.

Inspect `thm_oracles NAME` for oracle dependencies, including skipped proofs, and use `thm_deps NAME` to inspect named theorem dependencies when available. Examine new `axiomatization` commands and imported theory assumptions separately. `oops` abandons a proof and does not produce the claimed theorem. [Isabelle/Isar reference](https://isabelle.in.tum.de/doc/isar-ref.pdf) · [Isabelle implementation manual](https://isabelle.in.tum.de/doc/implementation.pdf)

The port audit checks the main theory and scans target sources. The locked Isabelle proof profile additionally checks the named fact for skipped proofs. Record any broader oracle or axiom investigation separately.
