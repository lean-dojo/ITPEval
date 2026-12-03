# Architecture

This contributor guide maps the modules behind native verification, library extraction and proof-agent workflows. Adapters run the native provers and return evidence in a common format. [Backend capabilities](../reference/capabilities.md)

## What happens when you submit an edit

The [checking guide](../guides/work-with-a-library.md) covers preparing a project, defining a task and checking a candidate. The [record guide](../concepts/records.md) explains the inputs and evidence exchanged between the modules below.

## Python modules

**`itpeval.core`**
:   Versioned records for environments, artifacts, tasks, declaration occurrences, observations and evidence.

**`itpeval.environments`**
:   Freeze project inputs, identify installed native builds and validate environment locks.

**`itpeval.backends`**
:   Enumerate provers, capabilities, reviewed task templates and editable proof regions.

**`itpeval.runtime`**
:   Supervise native checks, manage workspaces, and reuse initialized prover state where supported.

**`itpeval.verification`**
:   Assemble candidates and check the fixed task. Exact repeats can reuse evidence from the result cache.

**`itpeval.atp`**
:   Run E or Vampire on TPTP input or through a bridge for a supported native goal. [Search and replay](../guides/automated-proving.md)

**`itpeval.extraction`, `corpus`, `retrieval`**
:   Store declaration and context records, exact source bytes, dependency edges and local search indexes.

**`itpeval.learning`**
:   Bind generation settings to an environment and task, retain each action and observation, export attempts and replay.

**`itpeval.semantics`**
:   Optional bidirectional checks on extracted Lean propositions.

**`itpeval.port`**
:   Library-port ledgers, native file and build checks, and final audits shared by the CLI and agent tools.

**`itpeval/fixtures/projects/`**
:   Bundled source projects used by public examples, runtime operations and tests. These files are included in the Python package.

**`itpeval.qualification`**
:   Native extraction, target-policy and integration probes run by the release harness. Unit and regression tests live separately in `itpeval/tests/`.

The translation benchmark in `paper/eval/` uses the verification infrastructure and adds datasets, prompts, provider clients and historical protocols such as the original Logipedia convention. Changes to the file and snippet staging code contribute to the benchmark’s checkpoint identity.

## Add a prover

Start with a file checker. Add a reviewed proof target for training or an extraction driver for library declarations. [Backend integration guide](add-backend.md)
