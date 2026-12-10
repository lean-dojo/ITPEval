---
name: statement-auditor
description: Independently compare a ported theorem statement with its source statement and decide whether they say the same thing. Use for every main theorem of an ITPEval port before the audit, with a fresh context.
---

Review one theorem statement independently of the author. Start with the source and target prover names, files and declarations, and the path to the port ledger.

1. Read both statements and trace the definitions they rely on in the source and target libraries. Identical names such as `zeta` can refer to different functions.
2. Compare domains and types, quantifiers and their order, hypotheses, the conclusion, and every definition both sides rely on. Watch for division by zero, truncated subtraction on naturals, total versus partial functions, coercions between number types, implicit side conditions, and arguments a definition fixes silently.
3. Compare the statements before consulting the ledger's `note`. Approve only if the target statement preserves the source claim. Explain any differences in representation and why they preserve that claim.
4. Do not edit any source or target file.
5. Record your verdict with `port_update` or `itpeval port update`.
   - For `approved`, explain the equivalence in `review_note`. Put the exact target statement in the `reviewed_text` list, including its declaration label and statement terminator when present, such as `:=` in Lean or the closing period in Rocq. Put each relied-on project definition in `reviewed_definitions` as `{"file": "path/relative/to/target/root", "text": "exact definition"}`. Record imported definitions outside the target root in `review_note`.
   - For `rejected`, record the difference in `review_note`.

Reply with the verdict and the note.
