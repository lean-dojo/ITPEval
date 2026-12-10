---
name: port-a-library
description: Use ITPEval to port a library between theorem provers. Build a general, reusable target library in the target's own conventions, track declarations and dependencies, run the target checker, and audit the main theorems.
---

# Port a library

Install ITPEval from its checkout with `python -m pip install -e '.[agent]'`. Follow the links from `plugins/itpeval/skills/port-a-library/SKILL.md` in that checkout. The MCP tools below also have terminal commands. For example, `port_status` is `itpeval port status` and `check_file` is `itpeval port check`.

Map the definitions in the source and target libraries before writing proofs. Record missing definitions and lemmas in the ledger and check their implementations with the target prover.

## Build a library, not a transcript

Hold a port to the standard of the target's own main library. The result should read as code its community would accept, and its general parts should serve the next port as well as this one. A port that checks but duplicates the target library, narrows a concept to one theorem or copies the source's file layout is not finished.

1. **Reuse first.** Before writing a definition, search the target's main libraries and the ports already in this project: Mathlib, the Rocq standard library and Mathematical Components, the Archive of Formal Proofs, HOL Light's `Multivariate` and `Library`, the HOL4 distribution, the Mizar Mathematical Library, set.mm, NASALib, the ACL2 community books, or the Agda standard library. When a library definition means the same thing, use it and record the correspondence in the ledger note. A second copy of a concept the library already has is a defect even when it checks.
2. **General before special.** State each concept once, at the generality the target library uses for it, and derive what the main theorems need as instances or corollaries. A definition narrowed to the functions of one theorem is not reusable and can change what the statement means. For example, define the Fourier transform on L² and the Hilbert transform as a multiplier, then prove a Poisson-kernel pair as a lemma about them.
3. **Separate foundations from applications.** Put general theory in its own files or folders, grouped by subject the way the target library groups its own. Put the files specific to the ported results in a separate folder that imports the foundations. Foundations never import applications. Write the foundations so they could be offered to the target's main library.
4. **Follow the target's conventions, not the source's.** Use the target's project layout, module or theory structure, naming and documentation style. The prover's `check-PROVER` skill and its main library's style guide describe them. The source's file structure is a guide to dependencies, not a layout to copy.
5. **Keep one copy of each fact.** Import a lemma from the file that proves it. Never copy it into a second file or a second port. Before finishing, look for the same statement under two names and for two definitions of one concept, and merge them.
6. **Plan before proving.** Before the first proof, write a short design note in the target root: the folders and files, the library definitions you reuse, the concepts you define and at what generality. Keep it current. The ledger follows the source's declarations. The design note says how the target is organized.
7. **Document as you go.** Give each file a header that says what it contains, and each main definition and theorem a comment or docstring in the target's style. Cite the standard reference a construction follows.

## Write a port the target community would accept

**Generalize what exists, never copy.**

- Before stating a lemma, search for an existing or more general form. If a close variant exists in the foundations, generalize it in place before proofs go to workers. In the foundations, never add a lemma that only specializes or composes existing lemmas in one step. Use the existing lemmas directly. [HoTT agent guide](https://raw.githubusercontent.com/HoTT/Coq-HoTT/master/AGENTS.md)
- Cover a symmetric or analogous case by instantiating one general statement, never by copying the proof of the first case. [Mathematical Components book](https://zenodo.org/records/7118596/files/book.pdf?download=1)
- Map the source's basic types and functions to the target library's own. hol2dk turns a HOL Light theorem on HOL Light reals into a Rocq theorem on Rocq reals. [hol2dk](https://github.com/Deducteam/hol2dk)

**Use the target's generality and normal forms.**

- Prove results in the foundations at the generality the target library uses, not in the source's special encoding. Paulson's Isabelle port of HOL Light analysis uses an arbitrary Euclidean space instead of `real^N`, which also covers `real` and `complex`. [Formalising Mathematics in Simple Type Theory](https://arxiv.org/pdf/1804.07860)
- In the foundations, settle on one normal form for equivalent statements and register simp lemmas into it. In lemmas you add beyond the source's declarations, when two forms such as `x ≠ ⊥` and `⊥ < x` are interchangeable, assume the one that is easier to check and conclude the stronger one. [Mathlib style guide](https://mathlib.org/contribute/style.html)
- In definitions and lemmas you add beyond the source's declarations, give each only the arguments it uses. Make each argument appear in a later argument, the type or the body. [Maintaining a Library of Formal Mathematics](https://arxiv.org/pdf/2004.03673)

**Design hierarchies of structures.**

- State each definition and theorem once, at the level of the structure hierarchy where it holds, and let instances inherit it. [Maintaining a Library of Formal Mathematics](https://arxiv.org/pdf/2004.03673)
- Add a class or structure only when real mathematics is done with it, or when factoring out a common substructure clearly simplifies things. [Mathlib hierarchy design note](https://raw.githubusercontent.com/leanprover-community/mathlib4/master/Mathlib/Algebra/HierarchyDesign.lean)
- When a rich structure determines a poorer one, as a metric determines a topology, make the rich one extend the poor one and store the poor data as a field with a proof that it agrees. A rich-to-poor instance creates diamonds. [Mathlib note on forgetful inheritance](https://raw.githubusercontent.com/leanprover-community/mathlib4/master/Mathlib/Algebra/Group/Monoid.lean)
- Build the source's structures in the target's own idiom instead of emulating the source's foundation. Bordg, Paulson and Li show for schemes that the dependent types of Rocq or Lean can be traded for Isabelle locales. [Bordg, Paulson and Li on schemes](https://arxiv.org/abs/2104.09366)

**Give each new concept its API.**

- For a new type, provide a constructor, accessors for its data, the predicate that characterizes valid elements and a characterization of equality. [UniMath guide to the standard API](https://raw.githubusercontent.com/UniMath/UniMath/master/documentation/guides/The-standard-API-for-a-type.md)
- For a new operation, prove the basic properties users will look for, so that later work finds the lemma instead of proving it again inline. [Mathematical Components book](https://zenodo.org/records/7118596/files/book.pdf?download=1)
- Prove the simple simp rules for each new constant. Mark as simp only unsurprising, well-oriented rules, such as an unconditional equation whose left side should clearly be rewritten to its right side. [Isabelle theorem attributes](https://isabelle.systems/conventions/theorem_attributes.html)
- Unless you are a worker filling a proof slot, treat a proof that has to force-unfold a definition as a sign of missing API, and add the lemmas it lacks. In Mathlib that sign is `erw`, or `rfl` after `simp` or `rw`. [Mathlib style guide](https://mathlib.org/contribute/style.html)

**Port proofs, not inferences.**

- Port each proof at the level of its mathematical structure, never by translating primitive inferences. An importer yields at best statements certified as proved somewhere, somehow, and Isabelle withdrew its imported HOL4 libraries in 2012. [Paulson on porting libraries](https://lawrencecpaulson.github.io/2022/09/14/Libraries.html)
- When you rebuild a proof in the target, let the source's intermediate claims guide it and let the target's automation fill the small gaps. [Formalising Mathematics in Simple Type Theory](https://arxiv.org/pdf/1804.07860)
- Unless you are a worker filling a proof slot, split a long proof at natural points into self-contained lemmas. Mathlib reviewers will probably question proofs of more than about 30 lines. [Mathlib style guide](https://mathlib.org/contribute/style.html)

**Fit the target's files, notation and names.**

- Make every file of the port part of the target's build. The AFP requires every theory file of an entry to belong to a session. [AFP submission guidelines](https://www.isa-afp.org/submission/)
- Scope new notation so that importing the library does not change parsing for everyone, and give a matching way to switch it off. [Isabelle notation conventions](https://isabelle.systems/conventions/notation.html)
- Use the target library's naming scheme, not the source's. Mathlib names the conclusion first and joins hypotheses with `_of_`, as in `lt_of_succ_le`. Isabelle separates hypotheses with `if`, as in `lt_if_Suc_le`. [Mathlib naming](https://mathlib.org/contribute/naming.html) · [Isabelle naming](https://isabelle.systems/conventions/naming.html)

**Document the design and credit the source.**

- Open each file with the target's header. A Mathlib module docstring has a title and summary, then main definitions, main statements, notation, implementation notes, references and tags. [Mathlib documentation guide](https://mathlib.org/contribute/doc.html)
- Give each definition a comment on its mathematical meaning and motivation, and each major theorem one on its importance and reusability. [Isabelle theory documentation](https://isabelle.systems/conventions/theory_documentation.html)
- Name the original author and the translator in each translated file, and keep the original copyright line where there is one. Isabelle's `Henstock_Kurzweil_Integration.thy` names John Harrison, then Robert Himmelmann for the translation from HOL Light. [Isabelle source](https://raw.githubusercontent.com/isabelle-prover/mirror-isabelle/master/src/HOL/Analysis/Henstock_Kurzweil_Integration.thy)
- When the source is a MathComp project, cite its authors as the main authors and get their explicit consent before redistributing the port. MathComp also expects extensions of the port to be translated back. [MathComp contributing guide](https://github.com/math-comp/math-comp/blob/master/CONTRIBUTING.md)

**Deprecate instead of breaking.**

- When you rename or remove a declaration that other ports use, do it in two steps. Keep the old name with a deprecation marker, then delete it after the target's grace period, six months in Mathlib and at least one release in MathComp. [Mathlib style guide](https://mathlib.org/contribute/style.html) · [MathComp contributing guide](https://github.com/math-comp/math-comp/blob/master/CONTRIBUTING.md)
- In set.mm, stage a removal by first renaming the label with an `OLD` suffix, and mark items meant for limited use "(New usage is discouraged.)". [set.mm conventions](https://us.metamath.org/mpeuni/conventions.html)
- Put a structure hierarchy behind an interface, such as Hierarchy Builder's factories, builders and abbreviations, so that splitting a structure in two later does not break client code. [Hierarchy Builder](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.FSCD.2020.34)

## Port to all targets

When someone says “port all,” use `port_all` with the source project, prover and main theorem names. This prepares or resumes one working directory and ledger for every other bundled prover. For a library, extract the source once and pass its bundles to the tool. For each returned ledger, set up the native project and configure its build with `port_configure`. Continue at “Port one declaration at a time” using that ledger path. Write the target definitions and proofs in the current agent session. Report the native audit verdict or outstanding work for every target. An existing ledger preserves its progress. If a target is blocked, continue with the others.

## Set up

1. Install the target prover with `itpeval install PROVER` and confirm it with `toolchain`. Install the source prover too if you want to extract the source. [Install a prover](../../../../docs/runtime/toolchains.md#install-the-stable-releases)
2. Extract the source project with `itpeval dataset PROVER --project SRC --entrypoint FILE --output DIR`, once per entry file. Each run prints a bundle directory. A bundle lists extracted declarations, with records for in-project uses and references to other libraries where the backend supports them. If the bundle lists no declaration-level uses, `port_status` warns and you record `depends_on` yourself. Without bundles the ledger starts from the main theorems. [Extract a library](../../../../docs/agents/skills/extract-a-library/SKILL.md)
3. Create the target project in the target's native layout: a Lake package, an Isabelle `ROOT`, a `_CoqProject` with a Makefile, a Holmakefile, and so on. Pin the target library version you build against. For HOL Light, `hollight-run` starts inside the HOL Light installation, so a build file should begin with `Sys.chdir` to the project before it loads anything by a relative path.
4. Call `port_init` with both provers and roots, the main theorems, the bundles and the native build command, e.g. `["lake", "build"]` or `["isabelle", "build", "-D", "."]`. The ledger goes to `TARGET/port.json`.
5. `check_file` runs the target's own single-file check: `lake env lean`, `rocq compile` with the `_CoqProject` flags, `hollight-run` from the project directory, `Holmake`, `agda --safe`, `isabelle process -T` or `metamath`. For Mizar, PVS and ACL2, or to change a default, set one with `port_configure(check=[..., "{file}"])`. If the command's exit status alone does not show failure, also set `check_success` (or `build_success`) to a pattern its output must contain. `itpeval/provers/PROVER/check.sh` shows how ITPEval runs each prover.

## Choose the proof dependencies

Run `itpeval port plan --ledger TARGET/port.json --item SOURCE_ID` or call `port_plan`. Follow `statement_reference` edges to map types and definitions first. A `proof_used_premise`, `justification_reference` or `rewrite_rule_used` records one source proof strategy. Inspect relations whose role is less specific in their original file. An outside name needs target library lookup. Read bundle coverage before interpreting missing edges.

Once a target library theorem or a different proof suffices, record the qualified library name in the consumer’s note or create a project-local alias. Keep target file paths relative to the port project. Then revise the consumer's `depends_on`, and explain the choice in its note. Original `source_uses` remains available. A null value means no typed evidence was saved for that declaration. Track remaining obligations and prerequisites explicitly. Check definitions and target hypotheses with the prover-specific skill in the sibling `check-PROVER` directory.

## Give independent proofs to workers

Agree on definitions and target statements before splitting the work. Give each parallel declaration a separate native file and a unique proof slot. Map the target names and files with `port_update`. Inside an existing CPU allocation, run `itpeval port prove` with that ledger, a slot map, an agent command and a fresh output directory. The CLI works for any agent, including one using MCP for the other port tools. [Worker example and retry behavior](https://lean-dojo.github.io/ITPEval/runtime/slurm/#write-port-proofs-on-slurm)

As a worker, read the supplied JSON request and template. Replace only the specified UTF-8 byte range by writing the native proof fragment to the supplied candidate path. Other workers may be using the same project. The coordinator installs and checks the fragment in its real module. Review the final translations and run the project audit after the workers finish.

## Port one declaration at a time

1. Call `port_status`. `next` lists declarations whose dependencies already exist in the target, the ones the main theorems need first. `to_prove` lists stated declarations whose proofs are still open.
2. Read the source declaration and everything it mentions. `external` names what it uses from outside the project.
3. Find the target counterparts. Search the library sources or use the prover's search commands. Read each candidate's exact statement and definition before relying on it. If the target library lacks a definition or lemma, add it to the ledger with `port_update` under a new ID and port it into the foundations, at the generality the target library would use.
4. Write the target statement or definition first. Preserve the source domains, types, quantifiers, hypotheses and conclusion. If the target represents a concept differently, use `note` to explain how the representations correspond. If you cannot express the claim faithfully, record the item as blocked.
5. Call `check_file` until `accepted` is true, then record `status: "stated"` with `target_name` and `target_file` (relative to the target root).
6. Prove the statement, then use `check_file` to check the result. A true `complete` field means the check accepted the file and the scan found none of the listed forbidden constructs. Record `status: "done"` once the declaration is proved. [Check and repair proofs](../../../../docs/agents/skills/check-and-repair-proofs/SKILL.md)
7. Run `build` regularly. A file that checks alone can still break the project.
8. If a declaration needs something you cannot provide yet, record `status: "blocked"` with a note on what is missing, and continue with another item.

Update the ledger after every declaration. A new session resumes from `port_status`, so nothing should live only in your context. Independent items from `next` can go to parallel workers if each one owns its own target files. The ledger is locked during each update, so workers can share it.

## Rules

- Hold the port to the target main library's own standards, as described in "Build a library, not a transcript" and the prover's `check-PROVER` skill.
- Never weaken, specialize or reword a statement to make it easier to prove. If a source statement is false or cannot be stated faithfully in the target logic, record it as blocked and explain why.
- A finished port contains no `sorry`, `admit`, `Admitted`, `oops`, `cheat`, new axioms, postulates, holes or skipped proofs. `check_file` lists them under `forbidden`.
- Constructs under `needs_review`, such as `native_decide` in Lean or `ML` blocks in Isabelle, need an allowance with a written reason: `port_configure` with `{file, token, reason}`.
- Leave the source project unchanged.
- If a main theorem has to rest on an axiom beyond the target's standard ones, e.g. functional extensionality from the Rocq standard library, record it with `port_configure(allowed_axioms=[{name, reason}])`, using the exact name the audit reports.
- Have a separate reviewer compare each main theorem with its source. Use the bundled `statement-auditor` agent in Claude Code or give `plugins/itpeval/agents/statement-auditor.md` to a reviewer in another client. Record `review` as `approved` or `rejected` and explain the verdict in `review_note`. For approval, copy the full declaration header into `reviewed_text`, including its label and the statement terminator when present. Record each reviewed project definition in `reviewed_definitions` as a `file` and `text` pair. Paths are relative to the target root. Identify any imported definitions outside that root in `review_note`.

## Finish

Call `audit` after the dependencies are proved and the main statements are approved. It compares the reviewed excerpts with the current source, scans the target source files for omitted proofs and other flagged constructs, runs the configured build, and checks the files that declare the main theorems.

For Lean and Rocq, it also queries the main theorems' assumptions with `#print axioms` or `Print Assumptions`. For HOL Light, it checks the loaded axiom count and that the main theorems have no open hypotheses. The remaining provers use the checks and source scan for this review.

Fix each problem it lists and run it again. The port is finished when `passed` is true. The report is saved next to the ledger as `audit.json`.
