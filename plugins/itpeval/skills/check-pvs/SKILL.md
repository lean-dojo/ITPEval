---
name: check-pvs
description: Check a PVS port's proof chain, generated TCCs, theory parameters and replayed native proof status.
---

# Check a PVS proof

Typecheck the theory, then replay its proofs in the original context. Inspect the named formula and `status-proofchain` for the obligations and axioms it depends on. Discharge the generated type-correctness conditions (TCCs), including obligations inherited through lemmas. A proved local formula can still have an incomplete proof chain.

Review theory parameters, subtype constraints and axioms used by imported theories. For ProofLite, require a complete native summary with the intended formula and expected TCCs proved. A process exit or a typechecked theory is insufficient evidence of replay. [PVS proof-chain analysis](https://pvs.csl.sri.com/doc/pvs-system-guide.pdf)

Configure the port's per-file check to require positive replay evidence. The locked PVS profile disables oracles and checks named obligations and replay totals. Save a separate proof-chain report when the port requires the axiomatic foundation.
