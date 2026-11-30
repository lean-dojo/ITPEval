---
name: port-a-library
description: Use ITPEval to port a library between theorem provers. Track declarations and dependencies, run the target checker, and audit the main theorems.
---

# Port a library

Install ITPEval from its checkout with `python -m pip install -e '.[agent]'`. Follow the links from `plugins/itpeval/skills/port-a-library/SKILL.md` in that checkout. The MCP tools below also have terminal commands. For example, `port_status` is `itpeval port status` and `check_file` is `itpeval port check`.

Map the definitions in the source and target libraries before writing proofs. Record missing definitions and lemmas in the ledger and check their implementations with the target prover.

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
3. Find the target counterparts. Search the library sources or use the prover's search commands. Read each candidate's exact statement and definition before relying on it. If the target library lacks a definition or lemma, add it to the ledger with `port_update` under a new ID and port it.
4. Write the target statement or definition first. Preserve the source domains, types, quantifiers, hypotheses and conclusion. If the target represents a concept differently, use `note` to explain how the representations correspond. If you cannot express the claim faithfully, record the item as blocked.
5. Call `check_file` until `accepted` is true, then record `status: "stated"` with `target_name` and `target_file` (relative to the target root).
6. Prove the statement, then use `check_file` to check the result. A true `complete` field means the native check accepted the file and the scan found none of the listed forbidden constructs. Record `status: "done"` once the declaration is proved. [Check and repair proofs](../../../../docs/agents/skills/check-and-repair-proofs/SKILL.md)
7. Run `build` regularly. A file that checks alone can still break the project.
8. If a declaration needs something you cannot provide yet, record `status: "blocked"` with a note on what is missing, and continue with another item.

Update the ledger after every declaration. A new session resumes from `port_status`, so nothing should live only in your context. Independent items from `next` can go to parallel workers if each one owns its own target files. The ledger is locked during each update, so workers can share it.

## Rules

- Never weaken, specialize or reword a statement to make it easier to prove. If a source statement is false or cannot be stated faithfully in the target logic, record it as blocked and explain why.
- A finished port contains no `sorry`, `admit`, `Admitted`, `oops`, `cheat`, new axioms, postulates, holes or skipped proofs. `check_file` lists them under `forbidden`.
- Constructs under `needs_review`, such as `native_decide` in Lean or `ML` blocks in Isabelle, need an allowance with a written reason: `port_configure` with `{file, token, reason}`.
- Leave the source project unchanged.
- If a main theorem has to rest on an axiom beyond the target's standard ones, e.g. functional extensionality from the Rocq standard library, record it with `port_configure(allowed_axioms=[{name, reason}])`, using the exact name the audit reports.
- Have a separate reviewer compare each main theorem with its source. Use the bundled `statement-auditor` agent in Claude Code or give `plugins/itpeval/agents/statement-auditor.md` to a reviewer in another client. Record `review` as `approved` or `rejected` and explain the verdict in `review_note`. For approval, copy the full declaration header into `reviewed_text`, including its label and the statement terminator when present. Record each reviewed project definition in `reviewed_definitions` as a `file` and `text` pair. Paths are relative to the target root. Identify any imported definitions outside that root in `review_note`.

## Finish

Call `audit` after the dependencies are proved and the main statements are approved. It compares the reviewed excerpts with the current source, scans the target source files for omitted proofs and other flagged constructs, runs the configured build, and checks the files that declare the main theorems.

For Lean and Rocq, it also queries the main theorems' assumptions with `#print axioms` or `Print Assumptions`. For HOL Light, it checks the loaded axiom count and that the main theorems have no open hypotheses. The remaining provers use the native checks and source scan for this review.

Fix each problem it lists and run it again. The port is finished when `passed` is true. The report is saved next to the ledger as `audit.json`.
