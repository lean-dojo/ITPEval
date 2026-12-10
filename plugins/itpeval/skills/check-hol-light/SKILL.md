---
name: check-hol-light
description: Check a HOL Light port by loading its OCaml driver and inspecting theorem bindings, hypotheses and the global axiom base. Also gives the conventions the HOL Light distribution expects of library code: forbidden constructs, layout, names, documentation, reuse and proof style.
---

# Check a HOL Light proof

Load the project through its normal driver in a fresh HOL Light session. Inspect the actual theorem binding with `concl th` and `hyp th`. For a closed theorem the latter should be empty. Compare the conclusion as a typed HOL term. OCaml successfully loading a file alone does not establish that the intended theorem was bound.

Run upstream's `check_axioms ()` after loading the development to compare the session's axiom set to the standard core. Examine uses of `new_axiom` and unchecked OCaml primitives. `axioms ()` reports a session-wide set. It does not identify which of the core axioms one individual theorem uses. [HOL Light core axiom check](https://github.com/jrh13/hol-light/blob/master/hol_lib.ml) · [HOL Light tutorial](https://hol-light.github.io/)

ITPEval's port audit inspects the loaded axiom count and the main bindings' hypotheses. Its locked proof profile also compares the conclusion with the reviewed target.

## Write code the HOL Light community would accept

**Never in a finished development**

- Never use `new_axiom`, `mk_thm` or `CHEAT_TAC` (which calls `mk_thm`), directly or through a wrapper such as `NewAxiom` in `RichterHilbertAxiomGeometry/readable.ml`, whose callers a grep for `new_axiom` misses. Each asserts its theorem as an axiom, so every use shows up in `axioms ()`. [mk_thm](https://raw.githubusercontent.com/jrh13/hol-light/master/Help/mk_thm.hlp) · [readable.ml](https://raw.githubusercontent.com/jrh13/hol-light/master/RichterHilbertAxiomGeometry/readable.ml)
- Never declare a constant with `new_constant` or a type with `new_type`. Both postulate a constant or type with no definition. Use `new_definition`, `define`, `new_type_definition` or `define_type` instead. Grep for `new_constant` and for `new_type` calls other than `new_type_definition` and `new_type_abbrev`, and inspect `types ()`. [new_constant](https://hol-light.github.io/references/HTML/new_constant.html) · [new_type](https://hol-light.github.io/references/HTML/new_type.html) · [new_axiom.hlp](https://raw.githubusercontent.com/jrh13/hol-light/master/Help/new_axiom.hlp)
- Never export a theorem made by `mk_fthm`, which carries the hypothesis `_FALSITY_`. `TAC_PROOF` or a top-level `ASSUME` can also bind a theorem that still has hypotheses. Prove exported theorems with `prove`, which rejects extra assumptions, and grep for `mk_fthm`, `TAC_PROOF` and top-level `ASSUME`. [mk_fthm](https://hol-light.github.io/references/HTML/mk_fthm.html) · [CHANGES, 27 Jul 2022](https://raw.githubusercontent.com/jrh13/hol-light/master/CHANGES)
- Derive every theorem by inference. Use an external SAT solver, CAS or LP solver only to find a certificate that inference replays, as `Cadical/cadical.ml` replays LRAT proofs, and inspect every `Sys.command` and other external call. Never use OCaml's `Obj` module, since `Obj.magic` could build a `thm` without inference. Grep for `Obj.` in every `.ml` file of the development. [Tutorial](https://hol-light.github.io/tutorial/tutorial.pdf) · [OCaml Obj](https://ocaml.org/manual/latest/api/Obj.html)
- Never set `type_invention_warning := false`, and never hide constants or override interfaces around headline statements. That setting hides the warning that HOL Light invented type variables, which can leave a statement more polymorphic than intended. `hide_constant` and interface overrides can make a statement mean something other than it appears to. Grep for `hide_constant`, `override_interface`, `overload_interface`, `reduce_interface`, `remove_interface`, `parse_as_infix` and `type_invention_warning`, and read headline statements with `type_invention_error := true`. [hide_constant](https://hol-light.github.io/references/HTML/hide_constant.html) · [type_invention_warning](https://hol-light.github.io/references/HTML/type_invention_warning.html)

**Layout**

- Start each file with a `needs` line for every library it relies on. Load a standard library file with `loads` where a local file of the same name could be picked up instead. [Tutorial](https://hol-light.github.io/tutorial/tutorial.pdf)
- Organize material the way the distribution does: basic facts in the core, reusable theories in `Library/`, analysis and topology in `Multivariate/`. Promote a lemma when it turns out to be basic. [CHANGES, 12 Feb 2014](https://raw.githubusercontent.com/jrh13/hol-light/master/CHANGES)
- Give a large development its own directory with a `make.ml` that loads its files in dependency order, with a one-line comment on what each provides. Put miscellaneous results formalized entirely autonomously by AI in `Autoformalization/`. [Multivariate/make.ml](https://raw.githubusercontent.com/jrh13/hol-light/master/Multivariate/make.ml) · [CHANGES, 8 Aug 2026](https://raw.githubusercontent.com/jrh13/hol-light/master/CHANGES)

**Names**

- Name theorems in upper case with underscores, built from the constants and shape of the statement, as in `CLOSED_IN_UNION`. Bind each definition to the lower-case name of the constant it defines, as in `let topspace = new_definition ...`. [metric.ml](https://raw.githubusercontent.com/jrh13/hol-light/master/Multivariate/metric.ml)
- Give the plain name to the most general or strongest form and a suffix such as `_EUCLIDEAN` to special cases. Keep names parallel across number systems (`INT_DIVISION_SIMP` beside `DIVISION_SIMP`), and rename a theorem whose name suggests the wrong concept. [CHANGES, 19 Feb 2026, 30 Aug 2019, 26 Mar 2020](https://raw.githubusercontent.com/jrh13/hol-light/master/CHANGES)
- Keep theorem names unique, and never rebind the name of an unrelated theorem or tactic from another file. Check a candidate with `search [name "..."]` first. [4CT README](https://raw.githubusercontent.com/jrh13/hol-light/master/4CT/README.md) · [CHANGES, 27 Oct 2026, 14 Mar 2022](https://raw.githubusercontent.com/jrh13/hol-light/master/CHANGES)
- Name tools by kind: `_CONV` for a conversion, `_TAC` for a tactic or theorem-tactic, `_THEN` for a variant that passes its theorem to a theorem-tactic, and `_RULE` for a rule form. `ASM_` adds the assumptions, `ONCE_` makes one non-recursive pass, and `PURE_` leaves out the built-in rewrites. [Tutorial](https://hol-light.github.io/tutorial/HTML/tutorial.html) · [REWRITE_TAC](https://hol-light.github.io/references/HTML/REWRITE_TAC.html)

**Documentation**

- Open each file with a banner comment that gives a one-line title, names the mathematical source and lists the main results by theorem name, then the `needs` lines. Describe groups of theorems in dashed section banners with a one-line description, since theorems have no docstrings of their own. [iterate.ml](https://raw.githubusercontent.com/jrh13/hol-light/master/iterate.ml) · [three_squares.ml](https://raw.githubusercontent.com/jrh13/hol-light/master/Autoformalization/three_squares.ml)
- Keep sources in 7-bit ASCII with lines of at most 79 columns. [4CT README](https://raw.githubusercontent.com/jrh13/hol-light/master/4CT/README.md)
- For a port, ship a definition-alignment table (source name, HOL Light name and location, verdict, note on any divergence) and a theorem-alignment table that gives every source lemma a status, such as `SAME`, `REFORMULATED` or `MISSING`, and its HOL Light counterpart. [Definition alignment](https://raw.githubusercontent.com/jrh13/hol-light/master/4CT/DEFINITION_ALIGNMENT.md) · [Theorem alignment](https://raw.githubusercontent.com/jrh13/hol-light/master/4CT/THEOREM_ALIGNMENT.md)
- Document each new rule, tactic or conversion in a `NAME.hlp` entry with `\DOC`, `\TYPE`, `\SYNOPSIS`, `\DESCRIBE`, `\FAILURE`, `\EXAMPLE`, `\SEEALSO` and `\ENDDOC`. A library outside the core adds its help directory to `help_path`. [Reference manual](https://hol-light.github.io/references/reference.pdf) · [new_axiom.hlp](https://raw.githubusercontent.com/jrh13/hol-light/master/Help/new_axiom.hlp) · [help.hlp](https://raw.githubusercontent.com/jrh13/hol-light/master/Help/help.hlp)

**Reuse and generality**

- Run `search` (term patterns, `name`, `omit`, `exactly`) before you prove anything. It covers the theorem database of the main system, so a lemma or name it does not find may still exist. Build on existing `Library/` and `Multivariate/` files, as `4CT/make.ml` does, instead of rebuilding their foundations. [Tutorial](https://hol-light.github.io/tutorial/tutorial.pdf) · [4CT/make.ml](https://raw.githubusercontent.com/jrh13/hol-light/master/4CT/make.ml)
- Use the library's structures with explicit carrier sets, such as `(A)group` and `(A)ring`, rather than new encodings. Replace a local copy of a library concept with a bridge lemma to the library definition. [ringtheory.ml](https://raw.githubusercontent.com/jrh13/hol-light/master/Library/ringtheory.ml) · [CHANGES, 23 Apr 2026](https://raw.githubusercontent.com/jrh13/hol-light/master/CHANGES)
- State results for a general dimension or index type and get specific sizes by type instantiation. Prove the general variant first, derive the special ones from it, and drop hypotheses the library's conventions make unnecessary, such as nonzeroness once `n DIV 0 = 0`. [Harrison 2013](https://www.cl.cam.ac.uk/~jrh13/papers/neworleans.pdf) · [CHANGES, 15 Jul 2018](https://raw.githubusercontent.com/jrh13/hol-light/master/CHANGES)
- Once the development works, streamline it without changing its main results. Delete unused lemmas, merge duplicates of library or earlier lemmas into one theorem with one name, and give general forms the plain names. [CHANGES, 12 Oct 2026, 18 Jul 2023](https://raw.githubusercontent.com/jrh13/hol-light/master/CHANGES)

**Proofs**

- Store each finished proof as ``let NAME = prove(`goal`, TACTIC);;``, not as a goalstack transcript of `g`, `e` and `top_thm`. [Tutorial](https://hol-light.github.io/tutorial/tutorial.pdf)
- Select assumptions by shape, as in `FIRST_X_ASSUM(MP_TAC o check (is_imp o concl))`, not by their order, and choose bound-variable names yourself with `X_GEN_TAC`. [Tutorial](https://hol-light.github.io/tutorial/tutorial.pdf)
- Keep tight control over the lemmas a proof uses and keep proofs fairly explicit. Give automation only the lemmas it needs, in alphabetical order, and prove a fact that keeps recurring inside proofs once, as a named lemma. [Harrison 2013](https://www.cl.cam.ac.uk/~jrh13/papers/neworleans.pdf) · [CHANGES, 2 Dec 2026](https://raw.githubusercontent.com/jrh13/hol-light/master/CHANGES)
- Prefer explicit types in statements, above all headline ones, to relying on `prioritize_real ()` and similar defaults, which can make proofs context-dependent. [prioritize_real](https://raw.githubusercontent.com/jrh13/hol-light/master/Help/prioritize_real.hlp)

**Before you finish**

- Load each file in a session of its own with `use_file_raise_failure := true`, so that loading stops at the first error instead of carrying on past a failed proof and leaving its theorem unbound. Grep the logs as `holtest_parallel` suggests, with `egrep -i '###|error in|not.found'`. [Tutorial](https://hol-light.github.io/tutorial/tutorial.pdf) · [holtest_parallel](https://raw.githubusercontent.com/jrh13/hol-light/master/holtest_parallel)
- End the top-level script with `check_axioms ()`, which fails and lists any axiom beyond `INFINITY_AX`, `SELECT_AX` and `ETA_AX`. [check_axioms](https://raw.githubusercontent.com/jrh13/hol-light/master/Help/check_axioms.hlp)
- End `make.ml` by printing each headline theorem with its hypothesis count, as `4CT/make.ml` does, or ship a `check.ml` that prints the headline theorems, their hypotheses and the axioms. [Poincare](https://github.com/hol-light-family/Poincare)
- Pin the HOL Light commit that checks the development in CI and in a README that also gives the headline statements, the load command, the OCaml version, and the time and memory needed. [s2n-bignum](https://raw.githubusercontent.com/awslabs/s2n-bignum/main/.github/actions/setup-hol-light/action.yml) · [4CT README](https://raw.githubusercontent.com/jrh13/hol-light/master/4CT/README.md)
- For extra assurance, export the proofs and recheck them outside HOL Light, for example by translating them to Lambdapi or Rocq with hol2dk. The distribution's `ProofTrace` and `Proofrecording` also record proof steps. [hol2dk](https://github.com/Deducteam/hol2dk) · [Tutorial](https://hol-light.github.io/tutorial/tutorial.pdf)

Raise design questions with the maintainer, on hol-info or on the HOL Light Zulip before a large submission, since the repository has no CONTRIBUTING guide. [No CONTRIBUTING guide](https://github.com/jrh13/hol-light/tree/master/.github)
