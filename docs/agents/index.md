# Agent skills

Give your agent the skill that matches the task. For a new prover, start with a native file checker. [Sprig example](sprig.md)

| Task | Skill |
|---|---|
| Connect a checker for a new proof language | [Integrate a prover](skills/integrate-a-prover/SKILL.md) |
| Convert between English and formal mathematics, or between two provers | [Formalize and translate](skills/formalize-and-translate/SKILL.md) |
| Check a file, repair a locked theorem, or try automated proof search | [Check and repair proofs](skills/check-and-repair-proofs/SKILL.md) |
| Extract declarations, premises, or training inputs from libraries | [Extract a library](skills/extract-a-library/SKILL.md) |
| Port a library or development to another prover, through its main theorems | [Port a library](../../plugins/itpeval/skills/port-a-library/SKILL.md) |
| Collect and replay proof episodes or train with verifier rewards | [Train a proof agent](skills/train-a-proof-agent/SKILL.md) |

In an ITPEval checkout, ask the agent to read `docs/agents/skills/<skill-name>/SKILL.md` and run its commands from the repository root. Clients that discover `.agents/skills` can load the same files there.

To install the downloadable skills in another location, unpack the folders into your agent client's skills directory. The archive includes the six task skills above and ten prover-specific skills. Work from the ITPEval checkout and use the linked guides from the checkout's copy of each skill. [Download the skills](../assets/itpeval-agent-skills.zip) · [Agent Skills specification](https://agentskills.io/specification)

## Prover-specific skills

[Proof checking in ten provers](proof-checks.md) links to each checking skill. The plugin ships all ten alongside [Port a library](skills/port-a-library/SKILL.md). An agent with a shell can read the corresponding `plugins/itpeval/skills/check-PROVER/SKILL.md` from its checkout and use the same CLI.

## Install the plugin

The plugin adds the port skill and ITPEval's local MCP tools to Claude Code and Codex. It also supplies a statement-auditor subagent for Claude Code. In Codex, give the statement-auditor instructions to a separate reviewer. The same workflow is available from the terminal through `itpeval port --help`. [Statement-auditor instructions](../../plugins/itpeval/agents/statement-auditor.md)

From the ITPEval checkout, install the Python package with the agent extra. Launch your client from an environment where `itpeval-port-mcp` is on `PATH`.

```bash
python -m pip install -e '.[agent]'
```

For Claude Code, register the checkout and install the plugin.

```bash
claude plugin marketplace add .
claude plugin install itpeval@itpeval
```

For Codex, use its marketplace and plugin commands.

```bash
codex plugin marketplace add .
codex plugin add itpeval@itpeval
```

Install the target prover and the libraries the port imports. For example, ask the agent to “Port the Lean 4 development in `../my-library` to Isabelle/HOL, starting from the dependencies of `my_theorem`.” In Claude Code, `/itpeval:port-a-library` loads the skill directly. [Port a library](../../plugins/itpeval/skills/port-a-library/SKILL.md)

For “port this theorem to every prover,” the plugin's `port_all` tool opens nine target workspaces. Give the agent the source theorem name and let it work through each ledger. It uses its own model session. The standalone CLI can also send a single declaration to a local chat server. [One target or all nine](../guides/formalization-and-translation.md#port-to-all-nine-targets)

For ports built on a Slurm allocation, set the ledger’s target build command to the corresponding Fleet builder. The same audit runs from the plugin, CLI, or Python. [Use Fleet for a library port](../runtime/slurm.md#use-fleet-for-a-library-port)

ITPEval terminates a native command when it times out or the tool call is cancelled. On Linux, the process supervisor also tracks detached child processes and stops them if the supervising process dies.
