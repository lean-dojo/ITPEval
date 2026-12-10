---
name: check-pvs
description: Check a PVS port's proof chain, generated TCCs, theory parameters and replayed native proof status. Also gives the conventions NASALib expects of library code: forbidden constructs, layout, names, documentation, reuse and proof style.
---

# Check a PVS proof

Typecheck the theory, then replay its proofs in the original context. Inspect the named formula and `status-proofchain` for the obligations and axioms it depends on. Discharge the generated type-correctness conditions (TCCs), including obligations inherited through lemmas. A proved local formula can still have an incomplete proof chain.

Review theory parameters, subtype constraints and axioms used by imported theories. For ProofLite, require a complete native summary with the intended formula and expected TCCs proved. A process exit or a typechecked theory is insufficient evidence of replay. [PVS proof-chain analysis](https://pvs.csl.sri.com/doc/pvs-system-guide.pdf)

Configure the port's per-file check to require positive replay evidence. The locked PVS profile disables oracles and checks named obligations and replay totals. Save a separate proof-chain report when the port requires the axiomatic foundation.

## Write code the PVS community would accept

**Never in a finished development.**

- A stored proof that ends in `(POSTPONE)` leaves its goal open like `sorry`, and the formula reports `unfinished`. This includes TCC proofs that are only `(SUBTYPE-TCC) (POSTPONE)`. Grep the default proofs in the `.prf` files for `(POSTPONE)`. [NASALib proof-repair skill](https://raw.githubusercontent.com/nasa/pvslib/master/.claude/skills/nasalib-proof-repair/SKILL.md)
- `just-install-proof` installs an edited proof without checking it, and `checkpoint` relies on it, so PVS marks the formula `unfinished`. A `(lisp ...)` step evaluates arbitrary Lisp inside the prover. Grep the stored proofs (`.prf` files and `%|-` scripts) case-insensitively for all three. [PVS prover rules](https://raw.githubusercontent.com/SRI-CSL/PVS/master/src/prover/rules.lisp)
- Add no `AXIOM` or `POSTULATE` of your own. They need no proof and do not make a proof chain incomplete, so `proved - complete` can rest on them. One contradictory axiom makes the theory inconsistent. Reserved words ignore case, so grep your `.pvs` files case-insensitively for `: AXIOM` and `: POSTULATE`, skipping the `*_adt.pvs` files that PVS generates for datatypes. Then read the axiom list that `status-proofchain` prints for each main theorem. Allow only prelude axioms, the axioms that DATATYPE and INDUCTIVE declarations generate and those of a declared axiomatic library such as `complex_ax`. [PVS Language Reference](https://pvs.csl.sri.com/doc/pvs-language-reference.pdf) · [PVS status commands](https://raw.githubusercontent.com/SRI-CSL/PVS/master/src/status-cmds.lisp)
- Define no oracle with `deforacle` and call no `trust!` or `trust-branch!`. They close goals without a PVS proof. Grep your `pvs-strategies` and `*.lisp` files for all three. Read the `Trusted Oracles:` line of the `proveit` summary, which lists the enabled oracles, and rerun with `--disable-oracles` to check that nothing new fails. The internal oracles `eval-formula`, `eval-expr`, `tccs-expression`, `tccs-formula*` and `tccs-step` ignore `--disable-oracles` and are missing from that line, so grep the stored proofs case-insensitively for them and state whether the development accepts them. [Extrategies oracles](https://raw.githubusercontent.com/SRI-CSL/PVS/master/src/Field/extrategies.lisp) · [ProofLite proveit](https://raw.githubusercontent.com/SRI-CSL/PVS/master/src/ProofLite/proveit-init.lisp)
- `metit` trusts the external MetiTarski prover on real-valued goals, and its proofs fail under `--disable-oracles`. `yices`, `yices-with-rewrites` and `ygrind` hand the sequent to the external Yices SMT solver, so a proof that uses them rests on Yices. Grep the stored proofs case-insensitively for all of them. [MetiTarski oracle](https://shemesh.larc.nasa.gov/fm/pvs/MetiTarski/) · [PVS release notes](https://pvs.csl.sri.com/doc/pvs-release-notes.pdf)

**Layout.**

- Each NASALib library is a directory with its own line in `nasalib.all`. Name the directory after the library, keep its theories on one topic and give it a `top.pvs` that imports every theory, directly or indirectly. Put each theory in its own `.pvs` file named exactly like the theory, capitalization included. [NASALib contributing guide](https://raw.githubusercontent.com/nasa/pvslib/master/CONTRIBUTING.md)
- Import other libraries as `lib@theory` through `PVS_LIBRARY_PATH`, as in `finite_sets@finite_sets[nat]`, rather than with LIBRARY declarations and hard-coded paths. Leave out EXPORTING clauses unless you have a reason, so that everything stays visible up the import chain. [PVS Language Reference](https://pvs.csl.sri.com/doc/pvs-language-reference.pdf)

**Names.**

- NASALib enforces no single naming convention but encourages coherence, so follow an existing theory's naming when you extend it and use one convention throughout a new library. Name libraries in lower case except acronyms and proper names (`CCG`, `Bernstein`), and never use `-` in a library or theory name. [NASALib contributing guide](https://raw.githubusercontent.com/nasa/pvslib/master/CONTRIBUTING.md)
- Start a lemma name with the function it is about and add a suffix from NASALib's developer guide: `_def` for the defining property, `_rew` for a useful rewrite, `_lem` for an alternate form, or a property such as `_0`, `_plus`, `_comm` or `_gt_0`, as in `sqrt_def` and `cos_plus`. End predicate names with `?`, as in `bounded_below?`. [NASALib developer guide](https://raw.githubusercontent.com/nasa/pvslib/master/docs/DEVEL-GUIDE.md) · [NASALib analysis library](https://raw.githubusercontent.com/nasa/pvslib/master/analysis/top.pvs)

**Documentation.**

- Open each library's `top.pvs` with the comment tags `@library`, `@description`, `@author`, `@poc`, `@date` and `@copyleft`, and give the library a README.md with a "Highlights" section and a "Major theorems" table. Remove typos and commented-out code. [NASALib contributing guide](https://raw.githubusercontent.com/nasa/pvslib/master/CONTRIBUTING.md)
- Start `top.pvs` and each important theory file with a `%` comment block that lists the contents and authors and keeps a dated history of design changes, such as renames and removed duplicates. [NASALib analysis library](https://raw.githubusercontent.com/nasa/pvslib/master/analysis/top.pvs)

**Reuse and generality.**

- Before you define a basic notion, check the prelude, and before you add a lemma, search NASALib with the `find-all` script or VSCode-PVS's "Search NASALib". Import what exists, and move general-purpose lemmas to the library where they belong. [PVS Prover Guide](https://pvs.csl.sri.com/doc/pvs-prover-guide.pdf) · [NASALib contributing guide](https://raw.githubusercontent.com/nasa/pvslib/master/CONTRIBUTING.md)
- Model generic structures such as monoids and groups as theories with parameters and an ASSUMING section, not as uninterpreted types with AXIOMs, so that every instantiation must prove the assumptions. Instantiate such a theory with actual parameters and prove the assuming TCCs this generates, since a generic IMPORTING discharges nothing. [NASALib PVS language manual](https://raw.githubusercontent.com/nasa/pvslib/master/docs/mcp-manuals/pvs-language-1-main-features.md) · [PVS Language Reference](https://pvs.csl.sri.com/doc/pvs-language-reference.pdf)
- State a definition over the widest domain the mathematics supports, with the domain conditions as an ASSUMPTION on a type parameter, as `derivatives_def[T: TYPE FROM real]` does. State closure and subtype facts once as JUDGEMENTs instead of overloaded variants of an operator. [NASALib derivatives](https://raw.githubusercontent.com/nasa/pvslib/master/analysis/derivatives_def.pvs) · [PVS Language Reference](https://pvs.csl.sri.com/doc/pvs-language-reference.pdf)

**Proofs.**

- Write PVS terms in proof commands as strings, `(typepred "x")` and not `(typepred x)`, because PVS 8.1 under SBCL upcases a symbol and can pick the wrong term. Never cite a TCC such as `foo_TCC3` in another proof, since TCC numbers change. Extract the fact as a lemma, prove the TCC with it and cite the lemma. [PVS 8.1 release notes](https://raw.githubusercontent.com/SRI-CSL/PVS/master/doc/release-notes/pvs8.1-release-notes.texi)
- Refer to sequent formulas by label or by the `-`, `+` and `*` selectors, not by number, since numbers shift when steps such as `case` add hypotheses. Prefer rules such as `prop` to their strategy forms such as `prop$`, and try `grind` first on goals that need no induction and `induct-and-simplify` on those that do. [PVS Prover Guide](https://pvs.csl.sri.com/doc/pvs-prover-guide.pdf)
- Never store a `(grind)` that takes more than a minute. Fix a type-instance mismatch where the term or lemma is instantiated, not with a bridge lemma that equates `f[T1]` and `f[T2]` at the same argument, and edit a ProofLite proof in its `%|-` script, not in the generated `.prf`. [NASALib proof-repair skill](https://raw.githubusercontent.com/nasa/pvslib/master/.claude/skills/nasalib-proof-repair/SKILL.md)

**Before you finish.**

- After the last edit, re-prove from a clean state, since an edit demotes every proof in that file and in the theories that depend on it to `unchecked`. NASALib's `prove-all` removes `.pvscontext` and the `pvsbin` binaries first, and `proveit -c` does the same for a development outside NASALib. [NASALib prove-all](https://raw.githubusercontent.com/nasa/pvslib/master/prove-all) · [PVS System Guide](https://pvs.csl.sri.com/doc/pvs-system-guide.pdf) · [proveit options](https://raw.githubusercontent.com/SRI-CSL/PVS/master/proveit.in)
- Run `typecheck-prove` and review every TCC it leaves unproved and every conversion the typechecker inserted (`show-theory-conversions`). A TCC that looks unprovable usually signals a specification error, and a conversion can make a statement typecheck with a meaning you did not intend. Finish only when every formula, TCCs included, reports `proved - complete`. Treat `untried`, `unfinished`, `unchecked` and `proved - incomplete` as not done. Run `status-proofchain` on each main theorem to confirm that its proof chain is complete and not circular. [PVS System Guide](https://pvs.csl.sri.com/doc/pvs-system-guide.pdf)
- Review each file you add or change that PVS loads automatically: `pvs-strategies` files, `pvs-lib.lisp`, the files on the `lisploads` line of `.pvslib`, `pvs-patches/` and `~/.pvs.lisp`. They can define oracles, redefine defined rules or patch PVS. Never set PVS globals such as `*generate-tccs*` from them, since that can suppress obligations. [PVS release notes](https://pvs.csl.sri.com/doc/pvs-release-notes.pdf) · [PVS globals](https://raw.githubusercontent.com/SRI-CSL/PVS/master/src/globals.lisp)
- Rerun finished proofs with only primitive rules, using `(rerun ... :recheck? t)`, to guard against bugs in strategies. Do not present Personoj as an independent check: it translates PVS specifications to Lambdapi and emits the formulas as admitted. [PVS Prover Guide](https://pvs.csl.sri.com/doc/pvs-prover-guide.pdf) · [Personoj README](https://raw.githubusercontent.com/Deducteam/personoj/master/README.md)

Draft questions for a person to send to the pvs-help@csl.sri.com mailing list or the PVS Google Group, both listed on the [PVS support page](https://sri-fm.github.io/pvs/support.html).
