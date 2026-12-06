# What counts as a checked proof?

A port makes two claims. The target prover can check that a proof establishes its formal statement. Someone who knows both libraries must also check that the target statement means what the source theorem says. A stronger hypothesis, a narrower domain or a different definition can make the translated theorem easier to prove.

Run the port audit after reviewing the main statements and configuring the check and build.

```bash
itpeval port audit --ledger target/port.json
```

Read `passed`, `problems`, `closure_check` and the entries under `main` in `audit.json`. `closure_check` names the available assumption probe; inspect each theorem's `axioms` entry and `problems` for its result. For a fixed proof exercise, `itpeval verify-task` uses the task's own reviewed target and checking policy. [Task manifests and prover receipts](../reference/task-manifests.md)

## Evidence by prover

Each guide doubles as a skill that a coding agent can read directly. It explains how to check a result in the native system, what ITPEval runs, and which additional checks require a separate command.

| Prover skill | What to inspect before accepting the proof |
| --- | --- |
| [Lean 4](skills/check-lean4/SKILL.md) | Exported type and `#print axioms`. Use Lake Comparator for a fixed Lean challenge and solution. |
| [Rocq](skills/check-rocq/SKILL.md) | Exported type after closing sections and `Print Assumptions`. Recheck compiled libraries with `rocqchk` when needed. |
| [Isabelle/HOL](skills/check-isabelle/SKILL.md) | Exported fact, locale premises, skipped proofs and oracle dependencies. |
| [HOL4](skills/check-hol4/SKILL.md) | Kernel conclusion, hypotheses and theorem tags in the built theory. |
| [HOL Light](skills/check-hol-light/SKILL.md) | Bound theorem, local hypotheses and the session’s axiom base after loading the project. |
| [Agda](skills/check-agda/SKILL.md) | Named witness and its imported modules under `--safe`. |
| [ACL2](skills/check-acl2/SKILL.md) | The named event in the certified world, certification flags and trust tags. |
| [Metamath](skills/check-metamath/SKILL.md) | Proof verification, axiom labels, mandatory hypotheses and disjoint-variable conditions. |
| [Mizar](skills/check-mizar/SKILL.md) | Full verification of the accommodated article against the intended MML environment. |
| [PVS](skills/check-pvs/SKILL.md) | Replayed formula, generated TCCs, imported assumptions and the proof-chain report. |

The port audit runs dedicated assumption probes for Lean, Rocq and HOL Light. A HOL Light probe describes the loaded session. Locked Lean, Rocq and Metamath tasks can enforce a *per-target* transitive axiom allowlist. The other checks give different evidence, described in the corresponding guide. [Port audit implementation](../../itpeval/port/audit.py)

In a Lean-to-Rocq port of a natural-number theorem, Rocq compiled the main module while its imported helper statements were still admitted. After the helpers were proved, the native assumption query reported a closed result. An independent reviewer checked the quantifier, the three conjuncts and the natural-number operations against Lean before the port audit passed.
