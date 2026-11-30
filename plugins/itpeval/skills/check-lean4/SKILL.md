---
name: check-lean4
description: Check a Lean 4 port with Lake, review the theorem type and its axiom closure, and compare a solution to a fixed challenge.
---

# Check a Lean 4 proof

Build in the project's pinned stable Lean 4.36 environment with `lake build`. Inspect the fully qualified target with `#check` and `#print axioms`. Compare its binders, typeclass arguments and conclusion with the source. Record the axiom policy for the development. A dependency on `sorryAx` represents an unfinished proof, including when it arrives through an import.

When you have a trusted Lean challenge and a candidate Lean solution, use `lake comparator` with the project's `comparator.json`. It compares the named target types and enforces the configured permitted axioms. Use `--paranoid` when the project calls for external kernel replay. Keep the challenge imports, configuration and dependency versions fixed. Translating a theorem from a different logic still requires reviewing the Lean challenge itself. [Stable Lake command reference](https://github.com/leanprover/lean4/blob/v4.36.0/src/lake/Lake/CLI/Help.lean) · [Comparator project](https://github.com/leanprover/comparator)

The ITPEval port audit probes each main theorem with `#print axioms`. Comparator is a separate run. Record its output when you use it.
