---
name: check-hol4
description: Check a HOL4 theory port with Holmake and inspect the exported theorem's conclusion, hypotheses and tags.
---

# Check a HOL4 proof

Build the edited `NameScript.sml` with `Holmake`. Load the exported theory and fetch the theorem from its namespace, for example with `DB.fetch "Name" "lemma"`. Inspect `Thm.concl th` and `Thm.hyp th`. For a closed result the hypothesis list should be empty. Compare any hypotheses in the original development with the premises encoded in the target conclusion.

Inspect `Thm.tag th` using the installed release's Tag interface. Follow any oracle tags to their source. Review new axioms, `cheat` and calls that manufacture theorems. A closed conclusion can still depend on such a construction. [HOL4 oracle tags](https://hol-theorem-prover.org/docs/trindemossen-2/Reference/Thm.mk_oracle_thm) · [HOL4 reference](https://hol-theorem-prover.org/)

The port audit builds and scans the theory. The locked proof profile checks the exported conclusion and local hypotheses. Record a native tag inspection separately.
