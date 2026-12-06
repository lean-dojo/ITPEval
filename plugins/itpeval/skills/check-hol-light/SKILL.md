---
name: check-hol-light
description: Check a HOL Light port by loading its OCaml driver and inspecting theorem bindings, hypotheses and the global axiom base.
---

# Check a HOL Light proof

Load the project through its normal driver in a fresh HOL Light session. Inspect the actual theorem binding with `concl th` and `hyp th`. For a closed theorem the latter should be empty. Compare the conclusion as a typed HOL term. OCaml successfully loading a file alone does not establish that the intended theorem was bound.

Run upstream's `check_axioms ()` after loading the development to compare the session's axiom set to the standard core. Examine uses of `new_axiom` and unchecked OCaml primitives. `axioms ()` reports a session-wide set. It does not identify which of the core axioms one individual theorem uses. [HOL Light core axiom check](https://github.com/jrh13/hol-light/blob/master/hol_lib.ml) · [HOL Light tutorial](https://hol-light.github.io/)

ITPEval's port audit inspects the loaded axiom count and the main bindings' hypotheses. Its locked proof profile also compares the conclusion with the reviewed target.
