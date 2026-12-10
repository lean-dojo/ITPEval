---
name: check-mizar
description: Check a Mizar port in its accommodated article and verify the MML environment, theorem references and proof obligations. Also gives the conventions the Mizar Mathematical Library expects of library code: forbidden constructs, layout, names, documentation, reuse and proof style.
---

# Check a Mizar proof

Keep the article's environment directives and its Mizar/MML release together. Run `mizf` or the project's equivalent accommodation and full verification sequence. Check the verifier's diagnostics and the article's error file when the driver produces one. Parser-only and analyzer-only passes stop before proof checking.

Compare the target statement with its source, including types, mode qualifications and any `given` assumptions. Inspect registrations and imported theorems that make the proof go through implicitly. Inspect proof suppression directives such as `@proof` and `::$P-` before accepting a result. [Mizar article workflow](https://mizar.uwb.edu.pl/system/index.html) · [Mizar Verifier](https://mizar.uwb.edu.pl/system/verifier.html)

Configure the port checker for the article's environment. The locked Mizar profile checks the reviewed statement in the accommodated article. ITPEval does not report a transitive axiom list for an arbitrary Mizar theorem.

## Write code the Mizar community would accept

**Never in a finished development**

- Write no `axiom` items or `.axm` files, and never pass `-x` to `verifier` or `mizf`. An `.axm` file or `-x` turns on axiomatic mode, which accepts axioms, tolerates missing correctness conditions and allows definitions without a definiens. Find them with `sed 's/::.*//' text/ARTICLE.miz | grep -nw axiom`, `find . -name '*.axm'` and a search of build and CI scripts for `-x`. [mconsole.pas](https://raw.githubusercontent.com/MizarProject/system/main/base/mconsole.pas)
- Delete every `@proof` and every `::$P-`, `::$V-`, `::$S-` and `::$EOF` pragma before you call an article finished. `::$P-` skips proofs, `::$V-` stops the checker, `::$S-` stops the schematizer and `::$EOF` ends the file early. Find them with `grep -nE '^::\$(P|V|S)[-+]|^::\$EOF|@proof' text/*.miz`. [Naumowicz, mizar-forum 2011](http://mizar.uwb.edu.pl/forum/archive/1102/msg00003.html) · [Mizar in a Nutshell](https://jfr.unibo.it/article/download/1980/1356)
- Import only verified articles. `miz2prel` fills `prel/` without calling the verifier, so theorems taken from an unverified article enter unchecked. Before the final check, empty `prel/` and confirm that every article named in the environ is listed in `$MIZFILES/mml.lar`. Re-verify, with no pragmas, each source article whose `prel` files you used. [miz2prel](https://raw.githubusercontent.com/MizarProject/system/main/scripts/POSIX/miz2prel) · [MML submission rules](https://mizar.uwb.edu.pl/library/submit.html)
- Verify against an unmodified `MIZFILES` from the official release, for example by comparing checksums with a clean 8.1.15_5.106.1517 install. Its axiomatic and initial files (`hidden.*`, `tarski_0.*`, `tarski_a.*`, `*.dre`) are supplied, not verified, and the rest of the database is generated from them, so an altered or added file brings statements in unchecked. [Naumowicz, mizar-forum 2024](http://mizar.uwb.edu.pl/forum/archive/2412/msg00002.html)

**Layout**

- Keep articles in `text/`, vocabularies in `dict/` and any local database in `prel/`, with `MIZFILES` pointing at the installed MML. [Wiedijk, nine easy steps](https://www.cs.ru.nl/~freek/mizar/mizman.pdf)
- Write each article as one `.miz` file: an `environ` part with its directives (`vocabularies`, `notations`, `constructors`, `registrations`, `requirements`, `definitions`, `equalities`, `expansions`, `theorems`, `schemes`), then the text proper in one or more `begin` sections. [Mizar syntax](http://mizar.uwb.edu.pl/version/current/doc/syntax.txt)
- Aim for about 1200 to 5000 lines per article, since articles under 1000 lines may be rejected, and split a large development into a series of linked articles. [Mizar in a Nutshell](https://jfr.unibo.it/article/download/1980/1356)
- Keep material that needs no structures free of them. In the MML the concrete part (sets, relations, functions, arithmetic) comes before `STRUCT_0` and may be used by the abstract part, but not the other way round. [Bancerek et al., JAR 2018](https://pmc.ncbi.nlm.nih.gov/articles/PMC6044251/)

**Names**

- Name the article with 5 to 8 characters (8 preferred) from letters, digits and `_`, starting with a letter other than `x`, which is reserved for encyclopaedic files. Make it unique in the MML and match it to the title. Use no one-letter symbols, whitespace or extended ASCII in new symbols, and declare none you do not use. [MML submission rules](https://mizar.uwb.edu.pl/library/submit.html)
- Name the vocabulary after the article with `.voc`. Each line is a kind letter (`R` predicate, `O` functor, `M` mode, `G` structure, `U` selector, `V` attribute, `K` and `L` left and right functor brackets) followed by the symbol. [Mizar vocabularies](https://mizar.uwb.edu.pl/language/vocabularies.html)
- Follow the MML label convention that `renthlab` applies: `Def`, `Th`, `Lm` and `A` plus a number (`Th1`, `A3`) for definitions, theorems, top-level lemmas and labels inside proofs. [renthlab](https://raw.githubusercontent.com/MizarProject/system/main/libtools/renthlab.dpr)
- Give the MML version when you cite an MML item outside Mizar, for example in the port ledger, because theorem numbers are positional and can change in revisions. [Urban, mizar-forum, 30 Jul 2008](http://mizar.uwb.edu.pl/forum/archive/0807/msg00027.html)

**Documentation**

- Open the file with the MML header: the title, the authors after `by`, the `Received` date, the copyright line and the licence note (GPL-3.0-or-later or CC BY-SA 4.0-or-later, subject to `COPYING.interpretation`). Title each section in a comment, as in `begin :: Preliminaries`. [ACKERMAN](http://mizar.uwb.edu.pl/version/current/mml/ackerman.miz)
- Ship `ARTICLE.bib` in English, named after the article and based on `doc/example.bib`. Put the authors in `AUTHOR`, thanks in `ACKNOWLEDGEMENT` and funding in `NOTE`, write the `SUMMARY`, and cite at least one external (non-Mizar) work. [example.bib](http://mizar.uwb.edu.pl/version/current/doc/example.bib)
- List only humans as authors. Under the December 2026 AI Use Policy of Formalized Mathematics, the journal edition of MML articles, review AI-generated proofs thoroughly and disclose substantial AI use, such as generating proofs, in the acknowledgements. [FM editorial policy](https://fm.mizar.org/editorial_policy.pdf)

**Reuse and generality**

- Formalize only what the MML lacks, and never add a second formalization of a concept it has. Search first: grep `$MIZFILES/abstr/*.abs`, since results often sit in unexpected articles. [Wiedijk, nine easy steps](https://www.cs.ru.nl/~freek/mizar/mizman.pdf)
- When an MML theorem or definition is a special case of what you need, propose its generalization to the Library Committee as an authored revision, with the articles that depend on it, instead of adding a parallel version. Only the Committee changes the MML, so keep verifying against the unmodified installed copy. [MML revisions](https://mizar.uwb.edu.pl/library/revisions/) · [Naumowicz, mizar-forum 2024](http://mizar.uwb.edu.pl/forum/archive/2412/msg00002.html)
- Keep definitions short and free of unnecessary properties, and reuse the MML's generalized structure hierarchies instead of defining parallel ones. Check each generalized definition by hand: if `odd` means not even and the integer type is dropped, pi is odd. [Bancerek et al., JAR 2018](https://pmc.ncbi.nlm.nih.gov/articles/PMC6044251/)
- Export results as theorems rather than local lemmas, unless a lemma serves only a clearly stronger result. Unexported lemmas cause duplication across the library. [Urban, mizar-forum, 29 Jul 2008](http://mizar.uwb.edu.pl/forum/archive/0807/msg00024.html)

**Proofs**

- Write declarative skeleton proofs with `let`, `assume`, `take`, `thus` and `hence`. Link the previous step with `then`, write calculations as iterative equalities (`.=`), close with `hence thesis`, and prove conjuncts in the order the thesis gives them. Fix variable types with `reserve` at the top of a section. [Wiedijk, nine easy steps](https://www.cs.ru.nl/~freek/mizar/mizman.pdf)
- Mizar has no user tactics, so size each step for the weak `by` prover, which instantiates a universal quantifier in only one premise per step. Turn facts that should apply automatically into registrations (clusters), reductions or properties. [Wiedijk, nine easy steps](https://www.cs.ru.nl/~freek/mizar/mizman.pdf) · [Bancerek et al., JAR 2018](https://pmc.ncbi.nlm.nih.gov/articles/PMC6044251/)
- Get built-in facts through `requirements` directives such as `requirements BOOLE`, and do not cite the theorems of the requirements articles. [BOOLE](http://mizar.uwb.edu.pl/version/current/mml/boole.miz)
- Prefer an iterative equality with a few references per step over one long `by` with many references. [Trybulec, mizar-forum 2008](http://mizar.uwb.edu.pl/forum/archive/0801/msg00000.html)

**Before you finish**

- Run the enhancers in the distribution's order, `relprem`, `relinfer`, `reliters`, `chklab`, `inacc` and `trivdemo`, each with `revf TOOL ARTICLE`. Then run `irrvoc` and `irrths` on the environment and `checkvoc` on the vocabulary. [mizar.el](http://mizar.uwb.edu.pl/version/current/mizar.el)
- Fix what `relprem` and `relinfer` flag by hand, not with automatic removal tools, and keep a flagged step only for a reason you can state, such as a step a reader needs or a reference whose removal makes checking an order of magnitude slower. [Trybulec, mizar-forum 2008](http://mizar.uwb.edu.pl/forum/archive/0801/msg00000.html) · [Wiedijk, nine easy steps](https://www.cs.ru.nl/~freek/mizar/mizman.pdf)
- Keep every line within 80 characters and never pass `-l`. The verifier tests only the code part of a line, which limits code to 79 columns and leaves comments unchecked, so also run `awk 'length > 80' text/*.miz`. [scanner.pas](https://raw.githubusercontent.com/MizarProject/system/main/base/scanner.pas)
- Record the exact verifier build and cross-check high-assurance work with an independent checker. The pinned 8.1.15_5.106.1517 distribution, whose README is dated 2026-11-06, lacks the soundness fixes for the schematizer, integer division and LCM(0,0) merged on 2026-11-29. [MizarProject/system PR #7](https://github.com/MizarProject/system/pull/7)
- When you cross-check with mizar-rs, the experimental independent checker, also run it with `--legacy-flex-handling=false`, because its README calls that default flag unsound. Its script fetches Mizar 8.1.14 with MML 5.78.1462, older than the pinned pair. [mizar-rs README](https://raw.githubusercontent.com/digama0/mizar-rs/master/README.md)

Ask questions about formalization, error messages and submissions at the Mizar User Service (mus@mizar.uwb.edu.pl), which normally answers within 48 hours. [Mizar User Service](https://mizar.uwb.edu.pl/mus/)
