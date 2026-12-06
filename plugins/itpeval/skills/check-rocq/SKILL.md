---
name: check-rocq
description: Check a Rocq port's compiled module, named theorem type and assumptions, including section parameters and admitted obligations.
---

# Check a Rocq proof

Compile using the project's logical module mappings. Close the section containing the target and inspect its exported type with `Check` and its transitive assumptions with `Print Assumptions`. Section variables may become binders when the section closes. Check the final theorem's universes, implicit arguments and hypotheses.

Look for `Admitted`, admitted obligations, new axioms or parameters, and disabled guard, positivity or universe checks. Use `rocqchk` on the compiled module if independent rechecking is required. Its load paths should match the build. A valid compiled library can contain declared assumptions. [Rocq assumption queries](https://rocq-prover.org/doc/V9.3.0/refman/proof-engine/vernacular-commands.html) · [Compiled library checker](https://rocq-prover.org/doc/V9.3.0/refman/practical-tools/coq-commands.html)

ITPEval's port audit queries the exported main theorem and checks the returned assumptions against the port policy. A locked proof task additionally checks the expected target type.
