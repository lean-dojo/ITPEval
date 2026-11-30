---
name: check-metamath
description: Check a Metamath port's proof labels, disjoint-variable conditions, axioms and database assumptions.
---

# Check a Metamath proof

Load the exact root database, run `verify proof *`, then run `show trace_back LABEL /axioms` for the target. Expand the assertion's mandatory hypotheses and disjoint-variable pairs. Adding a disjointness requirement can weaken a translation even when its displayed conclusion looks identical. Preserve the database revision and include order.

The final result should be a proved `$p` statement with no incomplete `?` steps. Inspect newly introduced `$a` statements against the project's foundations. Some databases use `$a` for syntax and definitions as well as logical axioms. Review the actual label and statement. [Metamath program and language manual](https://us.metamath.org/downloads/metamath.pdf)

The port's native check verifies the database. The locked proof profile additionally compares the target's transitive axiom labels with its allowlist.
