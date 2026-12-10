---
name: check-metamath
description: Check a Metamath port's proof labels, disjoint-variable conditions, axioms and database assumptions. Also gives the conventions set.mm expects of library code: forbidden constructs, layout, names, documentation, reuse and proof style.
---

# Check a Metamath proof

Load the exact root database, run `verify proof *`, then run `show trace_back LABEL /axioms` for the target. Expand the assertion's mandatory hypotheses and disjoint-variable pairs. Adding a disjointness requirement can weaken a translation even when its displayed conclusion looks identical. Preserve the database revision and include order.

The final result should be a proved `$p` statement with no incomplete `?` steps. Inspect newly introduced `$a` statements against the project's foundations. Some databases use `$a` for syntax and definitions as well as logical axioms. Review the actual label and statement. [Metamath program and language manual](https://us.metamath.org/downloads/metamath.pdf)

The port's check verifies the database. The locked proof profile additionally compares the target's transitive axiom labels with its allowlist.

## Write code the Metamath community would accept

**Never in a finished development**

- Leave no `?` step, including one inside a compressed proof, and never put an axiom in its place. A temporary `ax-` axiom marked `Temporarily provided as axiom` belongs only in an unfinished mathbox. A catch-all axiom such as `|- ph` proves anything, and `MINIMIZE_WITH` with `/ ALLOW_NEW_AXIOMS`, or `IMPROVE`, will pick it up. [set.mm conventions](https://us.metamath.org/mpeuni/conventions.html)
- Add no `$a |-` statement except a conservative, eliminable `df-` definition that passes mmj2's `definitionCheck`, and add syntax only in forms that pass its LRParser grammar check. The set.mm CI exempts only `ax-*,df-bi,df-clab,df-cleq,df-clel` from the definition check, so a definition with an `ax-` label or on that list is never checked. `show trace_back LABEL /axioms` lists definitions as well as axioms, so under the locked proof profile a target that uses a new `df-` fails unless it is on the allowlist. [mmj2 definition check](https://raw.githubusercontent.com/digama0/mmj2/master/mmj2jar/macros/definitionCheck.js) · [set.mm conventions](https://us.metamath.org/mpeuni/conventions.html) · [Metamath book](https://us.metamath.org/downloads/metamath.pdf)
- Keep every `$e` inside a `${ ... $}` block. An active `$e` is a hypothesis of every later assertion in its scope, so a top-level one silently conditions everything after it. The metamath-knife verifier reports it as an error. [metamath-knife diagnostics](https://raw.githubusercontent.com/metamath/metamath-knife/main/metamath-rs/src/diag.rs)
- Depend on no mathbox axiom unless that is the stated intent. Mathbox axioms include postulated literature results and `ax-riotaBAD`, whose comment says it makes set.mm inconsistent. A port that includes all of set.mm can reach them, so flag any axiom in a trace-back that comes after the `mathbox` placeholder theorem. [ax-riotaBAD in set.mm](https://us.metamath.org/mpeuni/ax-riotaBAD.html)
- Use no statement tagged `(New usage is discouraged.)`, such as an `*OLD` or `*ALT` version or a construction lemma, and never get around the tag with `/ OVERRIDE` or by deleting it. Each new use shows up in the `discouraged` list, which set.mm's CI regenerates and compares with the committed file. [CONTRIBUTING.md](https://github.com/metamath/set.mm/blob/develop/CONTRIBUTING.md)

**Layout**

- The main library, set.mm, is one ordered file in parts, from classical first-order logic in Part 1 to the users' mathboxes in Part 21. Section your work as it does, with 79-character decoration lines of `####`, `#*#*`, `=-=-` and `-.-.` for the four levels and two blank lines between sections and nowhere else. [Comment conventions](https://us.metamath.org/mpeuni/conventions-comments.html)
- New contributors to set.mm generally work in a mathbox of their own. In a port, lay out the new work like a mathbox. Because the port must preserve the database revision and include order, put that work in the port's own files after the set.mm include and leave set.mm itself unchanged. Cite no statement from another user's mathbox. [Contributing guidelines for AI](https://github.com/metamath/set.mm/wiki/Contributing-guidelines-for-AI) · [Mathbox guidelines](https://us.metamath.org/mpeuni/mathbox.html)

**Names**

- Build a theorem label from the syntax label fragments of the important part of its conclusion, so the theorem (A ∖ B) ⊆ A is labeled `difss`, from `dif` and `ss`. Keep labels short, reuse existing abbreviations, and explain a new abbreviation in the comment where it first appears. [Label conventions](https://us.metamath.org/mpeuni/conventions-labels.html)
- Put the form suffix `i` (inference), `d` (deduction) or `g` (closed form) before any other suffix, as in `vtocldf`. The suffix `t` also marks a closed form. Use lower case apart from the `OLD`, `ALT` and `ALTV` suffixes, no underscore, `.` only in hypothesis labels such as `rgen.1`, and no label that starts with `mm`. [Label conventions](https://us.metamath.org/mpeuni/conventions-labels.html) · [set.mm conventions](https://us.metamath.org/mpeuni/conventions.html)
- Introduce a function as a `$c` constant with class syntax `cNAME` and definition `df-NAME`, then prove `NAMEcl`, `NAMEval` and a simple value such as `cos0`. Name a lemma `thmlem`, or `thmlem1`, `thmlem2` and so on when there are several, begin its comment with `Lemma for ~ thm`, and place it before `thm`. [set.mm conventions](https://us.metamath.org/mpeuni/conventions.html)

**Documentation**

- End the description comment before each `$p` and `$a` statement with `(Contributed by NAME, dd-Mmm-yyyy.)`. Keep the source ASCII, with no tabs, two-space indentation, lines of at most 79 characters and two spaces after a sentence-ending period, and write American English with the serial comma. [Comment conventions](https://us.metamath.org/mpeuni/conventions-comments.html)
- Credit the human contributor in that tag, as the wiki's guidelines for AI-assisted work ask. Their proposed `(Generated by AI Name.)` tag is not established yet. Keep italics rare, since humans use them much less than AI does. [Contributing guidelines for AI](https://github.com/metamath/set.mm/wiki/Contributing-guidelines-for-AI)
- Cite outside sources in the form `Theorem 3.1 of [Monk1] p. 22`, always with a page number. Link related statements with `~ label` and say how they relate, and link each definition to proven examples of its use. When you contribute inside set.mm itself, give each new token `htmldef`, `althtmldef` and `latexdef` entries in the `$t` typesetting comment. A port that leaves set.mm unchanged cannot add them, so it should avoid new tokens where set.mm already has notation. [set.mm conventions](https://us.metamath.org/mpeuni/conventions.html)

**Reuse and generality**

- Search set.mm before you prove a small fact. A propositional fact with at most three connectives is probably proved already, and the search gives its label. [Label conventions](https://us.metamath.org/mpeuni/conventions-labels.html)
- Add a definition only when it clearly reduces symbols or shortens proofs, since each one brings its own theorems and elimination steps. Define a recursive function with a recursion constructor such as `df-rdg` or `df-seq`, then derive the textbook equations as theorems. [set.mm conventions](https://us.metamath.org/mpeuni/conventions.html)
- Minimize hypotheses, but keep those that state the intended domain, such as A ∈ ℝ, even when a junk-value proof could drop them. State algebraic results over the extensible-structure hierarchy of `df-struct`, so that a theorem about groups also serves rings. [set.mm conventions](https://us.metamath.org/mpeuni/conventions.html)

**Proofs**

- Write theorems in deduction form, with the shared antecedent φ (written `ph`) in every hypothesis and step. Keep proofs to at most about 200 essential steps, and generally no more than 500, by splitting out reusable lemmas. Leave a long autogenerated proof whole when splitting would not help. Store proofs compressed, and prefer a longer proof that uses fewer or weaker axioms to a shorter one. [set.mm conventions](https://us.metamath.org/mpeuni/conventions.html)
- Minimize each new proof with `MINIMIZE_WITH * / ALLOW_NEW_AXIOMS * / NO_NEW_AXIOMS_FROM ax-*`, the form recommended for set.mm, so that shortening never adds an `ax-` axiom to its dependencies. [metamath.exe command help](https://raw.githubusercontent.com/metamath/metamath-exe/master/src/mmhlpb.c)
- Expect pushback on oversized AI-generated work. In December 2026, a 291-assertion, roughly 581 KB AI-assisted formalization of Descartes' rule of signs drew the reply on the mailing list that proper definitions and helper theorems could shrink it by about half. [Descartes' rule of signs thread](https://groups.google.com/g/metamath/c/qNf7HV3IfwM)

**Before you finish**

- Run `verify markup */file_skip/top_date_skip` in metamath.exe as CONTRIBUTING.md does, and add no other skip qualifier. Treat every warning as a failure. Do not run the `write source` steps from CONTRIBUTING.md on a port that includes set.mm. With `/ SPLIT` they rewrite each included file, and without it they merge all of them into one. [CONTRIBUTING.md](https://github.com/metamath/set.mm/blob/develop/CONTRIBUTING.md) · [set.mm header](https://raw.githubusercontent.com/metamath/set.mm/develop/set.mm) · [metamath.exe command help](https://raw.githubusercontent.com/metamath/metamath-exe/master/src/mmhlpb.c) · [scripts/verify](https://raw.githubusercontent.com/metamath/set.mm/develop/scripts/verify)
- Pass the six verifiers that set.mm's CI runs (checkmm, metamath.exe, smetamath-rs, metamath-knife, mmj2 and mmverify.py) and its markup, tab, TeX, date and case-collision checks. Treat every warning from them as a failure. In CI, the metamath.exe job fails on any `?Error` or `?Warning` line, the smetamath-rs job on any `:Error:` or `:Warning:` line, and the checkmm job on a failure exit code. The case-collision check rejects labels that differ only in case. CI builds metamath.exe from the metamath-exe master branch, and ITPEval checks with 0.198. [set.mm CI workflow](https://raw.githubusercontent.com/metamath/set.mm/develop/.github/workflows/verifiers.yml) · [scripts/verify](https://raw.githubusercontent.com/metamath/set.mm/develop/scripts/verify)
- Before a larger contribution, a person should join the Metamath mailing list, as CONTRIBUTING.md advises. [CONTRIBUTING.md](https://github.com/metamath/set.mm/blob/develop/CONTRIBUTING.md)
