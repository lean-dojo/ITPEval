# Slurm builds, proof checks and training data

## Collect training data

Each Slurm worker can extract a library entrypoint or check a sequence of model-generated proofs against one reviewed theorem. Fleet locks the project once, assigns independent units to the selected CPU nodes, and passes their results to the same exporter as `itpeval training-data native`. Choose any of the ten built-in provers. The toolchain, inputs and output directory must be visible on each node.

From an ITPEval checkout with Metamath installed, submit a two-node example.

```bash
sbatch --nodes=2 --ntasks-per-node=1 --cpus-per-task=1 --time=00:15:00 \
  --wrap='itpeval fleet collect metamath --project itpeval/tests/fixtures/projects/metamath/library --entrypoint base.mm client.mm --output build/mm-training'
```

The two entrypoints share a source file. Their native extractors may revisit that dependency on both nodes. The export records both origins and writes its text once. Read `build/mm-training/data/pretraining.jsonl` for source text and `retrieval.jsonl` for premise pairs when the prover observed proof dependencies. The manifest gives the count for each view. For a whole source tree, pass a quoted pattern such as `--entrypoint 'src/**/*.v'` for Rocq. Fleet expands it relative to the project and schedules each matching file once. A single entrypoint occupies one worker. Use `--lock PATH` for projects with prepared dependencies. Place the output outside the source project.

Open `build/mm-training/data/full_proofs.jsonl` for one row per supported, verified proof. Both entrypoints see `base.mm`, so each of its theorems occurs once in this view. The same command works with another prover name, project and native entrypoints. For example, use `fleet collect rocq` with `--entrypoint 'src/**/*.v'`. The supported proof syntax and the evidence available for each of the ten provers are listed in the [whole-proof dataset guide](../guides/training-data/export-a-dataset.md#train-a-whole-proof-generator).

### Collect complete Lean proofs

Inside a CPU allocation, select independent entrypoints. This example uses two FloatLib modules on stable Lean 4.36.0. Their local imports are collected automatically.

```bash
itpeval fleet collect lean4 --project FloatLib \
  --entrypoint FloatLib/Numerics/Kernel/Q.lean FloatLib/Numerics/Packed/Basic.lean \
  --nodes 2 --ntasks-per-node 1 --cpus-per-task 1 --output build/floatlib
```

Open `build/floatlib/data/full_proofs.jsonl`. Each row pairs the theorem declaration with its entire checked proof, including multi-line tactic blocks and equation branches. Add `--infoview` to attach the local hypotheses and goals Lean displays before and after tactics. Fleet re-elaborates each visited module using the installed Lean compiler and the options in the lock. For external imports, use `--lock` with the matching compiled libraries. [Fields in a full-proof example](../guides/training-data/export-a-dataset.md#train-a-whole-proof-generator)

### Collect feedback on model outputs

Create `attempts.jsonl` on shared storage. Each line names a project-relative completion manifest and lists proof fragments in the order your model tried them. The manifest defaults to `completion.json`. These two lines use the bundled Metamath completion exercise and illustrate a successful repair and a separate rejected attempt. [Define a proof task for your own theorem](../reference/task-manifests.md)

```jsonl
{"model":"my-model","candidates":["vx vx distinct","vx vy distinct"]}
{"model":"my-model","candidates":["vx vx distinct"]}
```

Inside your CPU allocation, run the following from the checkout.

```bash
itpeval fleet collect metamath \
  --project itpeval/tests/fixtures/projects/metamath/completion \
  --attempts attempts.jsonl --output build/proof-training
```

Different sequences can run on different nodes. Each worker keeps one sequence in order and stops at the first accepted proof or a checker error. A rejected proof contributes a negative example. An unavailable checker leaves a diagnostic and prevents publication of an incomplete dataset. `fleet/report.json` under the output directory records worker placement and status. Each worker keeps its native episode or extraction bundle for reuse.

Use both `--entrypoint` and `--attempts` to combine library and proof data in one run. The `data/` directory contains the supported views, including accepted proofs for fine-tuning, repair and preference pairs, trajectories, and prompts with lock bindings for live rewards. Add `--format parquet` with the Parquet extra installed or `--style chat` for conversational examples. Select `--split train` only for inputs you have assigned to training. Model generation and optimizer steps run in your own training stack. [Combine runs across provers](../guides/training-data/export-a-dataset.md) · [Load the datasets](../guides/training-data/load-datasets.md)

## One command per prover

Submit from a project on shared storage. Run Fleet in the batch script on a CPU node. In this example Slurm grants two nodes with 30 CPUs each, and Fleet can use 30 single-CPU tasks on each node.

```bash
sbatch --nodes=2 --ntasks-per-node=30 --cpus-per-task=1 --time=00:30:00 \
  --wrap='itpeval fleet lean-build --nodes=2 --ntasks-per-node=30 --cpus-per-task=1 --trace'
```

Use the same command from a Rocq project with `rocq-build`, or from a PVS project with `pvs-build`. Each command defaults to the current project directory. All accept `--project DIR`, `--trace` and optional positional native targets. `--nodes` selects how many allocated hosts to use. `--ntasks-per-node` limits concurrent tasks on each selected host. `--cpus-per-task` reserves CPUs for each task. With no resource flags, each builder uses all allocated hosts and fills the smallest selected host's CPU count with single-CPU tasks. The allocation must cover the requested shape. [Slurm task options](https://slurm.schedmd.com/srun.html#OPT_ntasks-per-node)

| Command after `itpeval fleet` | Default project work | Unit that can run on another node |
| --- | --- | --- |
| `lean-build` | Lake project pinned to stable Lean 4.36.0 | A ready `lean` or `leanir` compiler action |
| `rocq-build` | A Rocq-generated Makefile or project descriptor | A ready module compilation |
| `metamath-build` | Self-contained root `.mm` databases | A contiguous range of proof labels within one database |
| `mizar-build` | Articles in the project root or `text/` | A whole article with its accommodation environment |
| `pvs-build` | Root `.pvs` files with ProofLite proofs | A theory file replayed in its own copy of the context, including reported TCCs |
| `agda-build` | Root `.agda` or `.lagda.md` entrypoints, or modules under `src/` when the root has none | One entrypoint and its imports, checked with interface writes disabled |
| `acl2-build` | Root `.lisp` books, or root `.lsp` proof scripts | A certification graph runs together under `cert.pl`. Independent proof scripts run separately. |
| `hol-light-build` | The sole root `.ml` file or `load.ml`. With multiple drivers, pass the desired files. | An independent HOL Light driver |
| `hol4-build` | A Holmake project | A whole Holmake invocation with up to the requested CPUs per task |
| `isabelle-build` | Sessions in `ROOT` or `ROOTS` | A native Isabelle build with the requested thread count |

A single Holmake project, Isabelle build, or ACL2 certification graph uses one host by default. To distribute several independent build roots or an explicit dependency graph, put a trusted `itpeval-fleet.json` in the project directory. The same ten commands discover this file. Set `prover` to the ITPEval backend ID (`lean4` for Lean, otherwise the command name without `-build`). Paths are relative to the file. For example, `itpeval fleet hol4-build` can run two independent Holmake projects on separate nodes and wait for both before building a dependent project.

```json
{
  "prover": "hol4",
  "units": [
    {"id": "algebra", "kind": "build", "cwd": "algebra", "argv": ["Holmake"]},
    {"id": "logic", "kind": "build", "cwd": "logic", "argv": ["Holmake"]},
    {"id": "application", "kind": "build", "cwd": "application", "argv": ["Holmake"], "needs": ["algebra", "logic"]}
  ]
}
```

Make the native tools, project and dependencies available at the same paths on every selected node. Concurrent commands need independent writable outputs. Named builds using project units print the path to their `report.json`. It lives under `$XDG_CACHE_HOME/itpeval/fleet/` or `~/.cache/itpeval/fleet/`. Choose a cache on shared storage. Each receipt records the actual checking host and outcome. Named builds use the allocation wall time by default. Add a per-unit `timeout` in seconds to a project plan for a shorter limit. The Lean and Rocq graph drivers stream their native build output and worker trace.

## Use Fleet for a library port

The port ledger stores a target build command. From an allocated CPU node, point an existing ledger at Fleet and run the audit. The target checkout, toolchains, and ITPEval installation must be accessible on the workers. This example requests one compiler task on each of two allocated nodes.

```bash
itpeval port configure --ledger target/port.json \
  --build 'itpeval fleet rocq-build --nodes=2 --ntasks-per-node=1 --cpus-per-task=1'
itpeval port audit --ledger target/port.json
```

The plugin's `port_configure` tool accepts the same command as a list of arguments. Its `build` and `audit` tools and the Python functions in `itpeval.port.api` all use the same ledger. When the plugin launches Fleet, its MCP server must have the Slurm allocation environment. A terminal on an allocated node can also run the commands above against the same ledger.

Use the source declaration's exact name from the extraction bundle when initializing the port, including its module qualifier. Fleet distributes the target build. The audit also checks the recorded statement review, scans target sources, checks the main files with the native prover, and runs the assumption checks available for that target. A locked candidate can be checked independently with `verify-task` or a Fleet `verify` unit. [Port a library](../agents/index.md#install-the-plugin) · [Locked proof checks](../reference/task-manifests.md)

In Slurm job 8874330, the plugin's `build` tool ran all ten native builders on sample projects in a two-node allocation. The Lean, Rocq and Metamath fixtures had work for both hosts. For Lean 4.36.0 and Rocq 9.3, the test also ran the port workflow in both directions. It extracted the source declaration, opened the ledger from the plugin, read it from Python and the CLI, and audited the target. Both valid ports passed with empty axiom lists. Changing the Lean proof to `sorry` or the Rocq proof to `Admitted` made the audit fail even though the configured build succeeded.

## Build a Lean project across nodes

Run this from a project that pins `leanprover/lean4:v4.36.0` in `lean-toolchain`. Install that stable toolchain and ITPEval at paths every compute node can reach. The nodes need a shared checkout, shared dependency and build directories, and connectivity between the workers and the first node.

```bash
sbatch --nodes=2 --ntasks-per-node=1 --cpus-per-task=4 --time=00:30:00 \
  --wrap='itpeval fleet lean-build --ntasks-per-node=2 --cpus-per-task=2 --trace'
```

Each node runs two compiler processes with two threads apiece. Omitting `--ntasks-per-node` fills the allocated CPUs on the smallest selected node at the requested thread count. One Lake process owns the import graph, determines which modules need rebuilding and sends ready `lean` and `leanir` actions to those processes. Native linking and custom Lake jobs run on the coordinator. A dependency chain limits parallelism even when more CPUs are available. Stock Lake can reuse the resulting build directory.

Earlier Lean invocations using `--jobs-per-node`, `--cpus-per-job` or `--threads-per-job` continue to work. Use `--nodes N` to select a subset of an allocation, `--project DIR` to select a checkout, and `--toolchain DIR` to select an installed distribution explicitly. Append a target such as `-- MyLibrary`. With `--pipeline-imports`, the bundled 4.36 driver overlaps eligible import and module work. A compiler or worker failure propagates through the Slurm step. Running the command again lets Lake use completed artifacts.

ITPEval bundles the MIT-licensed driver and workers from Lev at revision `29e4e9de`. For a Lean-only installation, Lev also offers memory-based admission, step retries, build analysis and independent kernel checks. [Upstream runtime](https://github.com/Robertboy18/lev/tree/29e4e9de6495004b008568719d90efbf75feb82b/lean/lakefleet) · [Lev](https://github.com/Robertboy18/lev)

## Build a Rocq project across nodes

Use the same resource flags as Slurm. This submits a job with 30 single-CPU compiler tasks on each of two nodes. Run this from the project directory on shared storage.

```bash
sbatch --nodes=2 --ntasks-per-node=30 --cpus-per-task=1 --time=00:30:00 \
  --wrap='itpeval fleet rocq-build --trace'
```

Inside an existing allocation, the explicit command is `itpeval fleet rocq-build --nodes=2 --ntasks-per-node=30 --cpus-per-task=1`. Each task compiles one ready `.v` file. At most 60 can run at once. Increasing `--cpus-per-task` reserves more CPUs for each invocation. The project needs enough independent modules to fill the slots. Ensure the installed Rocq toolchain, dependencies and checkout are visible at the same paths on all selected nodes. [Slurm task options](https://slurm.schedmd.com/srun.html#OPT_ntasks-per-node)

The coordinator uses `RocqMakefile` or `CoqMakefile` if present. Otherwise, `rocq makefile` generates one from `_RocqProject` or `_CoqProject`. GNU Make and `rocq dep` order the imports and track which artifacts are current. Ready compiler invocations each use a Slurm job step on a selected node. This introduces step-launch overhead for very short modules. A compiler failure propagates back to Make and the calling command. Fix the source and rerun to use completed artifacts.

Use `--project DIR` for another checkout, `--makefile FILE` for an existing Rocq-generated Makefile, or append a target such as `theories/Analysis.vo` to build its prerequisites and the target. Projects with custom plugin builds need their normal plugin toolchain on the coordinator. Dune projects can use the trusted `build` units below for independently buildable workspaces. [Rocq project build guide](https://rocq-prover.org/doc/V9.3.0/refman/practical-tools/utilities.html)

## Check a proof batch or a project graph

From the ITPEval checkout, install the Metamath, Mizar and PVS toolchains into your shared ITPEval prefix. The bundled example checks one database, one article, and one theory. Supply a fresh output directory on shared storage for each run.

```bash
sbatch --nodes=2 --ntasks-per-node=1 --cpus-per-task=2 --time=00:30:00 \
  --wrap='itpeval fleet run examples/fleet/plan.json --ntasks-per-node=2 --output runs/example-1'
```

Use a trusted JSON plan. Each unit has a unique `id`, a `kind`, and optional `needs` listing prerequisite IDs. Paths are relative to the plan file. Nodes need access to the same ITPEval installation, native tools, input files and output directory at the same paths. Keep inputs fixed during a run. Add your site's account, partition and memory settings to the allocation.

| Kind | What one unit checks |
| --- | --- |
| `verify` | A candidate against an existing ITPEval environment lock on any of the ten backends or a registered detached-certificate adapter. For an external adapter, make its directory available to every worker through `ITPEVAL_ADAPTER_DIR`. Supply `lock` and a text `candidate` or `candidate_file`. Optional `manifest` selects a completion manifest inside the locked project. The report includes the normal native verification evidence. |
| `metamath` | A self-contained `.mm` database. Supply `database` and an optional `shards` count. Every shard reads the same snapshot, with its scopes and assumptions intact. ITPEval assigns contiguous ranges of `$p` labels, checks the count against the native parser, and compares each native range receipt with the complete list of labels assigned to that worker. Downstream units wait for every shard. Expand `$[ … $]` includes before using this mode. |
| `mizar` | An entire article. Supply a `project` directory and relative `.miz` `entrypoint`. The native driver accommodates and verifies a private copy against the installed MML or the supplied project environment. Build any required local `prel` or `dict` first. |
| `pvs` | A ProofLite theory file. Supply `project`, a relative `.pvs` `entrypoint`, and the expected `obligations`, including relevant TCC names. With `"obligations": "all"`, require the native summary to report at least one proof and complete success on all reported proofs. The worker replays proofs in a private context with oracles disabled and requires complete totals and named completions. |
| `build` | A project maintainer's native command, supplied as an `argv` array and `cwd`. Success records the command's exit status. Prerequisites can produce artifacts for successors in the shared workspace. Give concurrent jobs separate writable outputs. |

For example, two Rocq modules can compile in order on the shared filesystem. Add a third independent module with no prerequisites to use another worker. Specify imports, logical load paths and project flags as for a normal local build.

```json
{
  "units": [
    {"id": "a", "kind": "build", "cwd": "rocq", "argv": ["rocq", "compile", "A.v"]},
    {"id": "b", "kind": "build", "cwd": "rocq", "argv": ["rocq", "compile", "B.v"], "needs": ["a"]}
  ]
}
```

The same mechanism can run a project’s standalone ACL2 book certifications, HOL4 theory builds, Agda module checks, Isabelle sessions, or independent HOL Light driver scripts. The plan author specifies the dependencies and each tool’s output ownership. The dedicated `lean-build` and `rocq-build` commands use the native project graphs automatically. The generic scheduler uses one Slurm step per unit, so group very short build commands into coarser targets. Concurrent steps reserve distinct CPUs and share the node memory granted to the allocation. [Slurm step memory](https://slurm.schedmd.com/srun.html#OPT_mem)

For a batch of model-generated candidate proofs, use one `verify` unit per candidate. This invokes the same checker used locally, including each task's editable-region, target and assumption policy. Ten-prover runtime support describes which environments can check a candidate. The available benchmark proof items still depend on the corpus. [Task manifests](../reference/task-manifests.md)

```json
{
  "units": [
    {"id": "attempt-1", "kind": "verify", "lock": "locks/ENV/DIGEST.json", "candidate_file": "attempt-1.txt"},
    {"id": "attempt-2", "kind": "verify", "lock": "locks/ENV/DIGEST.json", "candidate_file": "attempt-2.txt"}
  ]
}
```

The coordinator releases a unit after every prerequisite passes. A rejection, missing worker receipt or failed step blocks descendants. Independent branches continue within the existing allocation. Completed workers leave individual receipts, and `report.json` lists outcomes in plan order with the checking host. An exit code of 0 means every unit passed, 1 means a check or build failed, and 2 means an execution or configuration error. `build`, `metamath`, `mizar` and `pvs` accept per-unit `timeout` in seconds (default 600). Locked `verify` tasks use their own budgets. Their SQLite validation indexes use node-local job scratch (`SLURM_TMPDIR`) when available, with a private temporary cache per check as the fallback. The workers validate the original locked project and toolchain in both cases.

From the checkout, reproduce the ten-prover positive and negative controls in the same allocation with `python -m benchmarks.runtime.slurm_controls --prefix "$ITPEVAL_PREFIX" --output runs/controls`. Use `--provers metamath mizar pvs` for a smaller run. The benchmark checks each verdict against its reviewed expectation, including the negative controls.

## Two-node validation

In Slurm job 8896677, two CPU nodes collected training data from a small completion project for each of the ten provers. Each project supplied one rejected attempt and a two-attempt repair. The combined JSONL and Parquet exports agreed on 30 checked attempts, 10 supervised examples, 10 preference pairs, and 10 prompts with live verifier bindings. A separate Metamath library test combined overlapping entrypoints into three unique source texts and nine premise pairs.

To run the collection test with all ten toolchains installed, point `ITPEVAL_TEST_SLURM_PROJECTS` at a writable shared directory inside a two-node allocation and run `python -m unittest itpeval.tests.test_fleet_projects.NativeFleetProjects.test_training_collection_shares_a_lock_across_cpu_nodes`.

Each of the ten named builders ran from its own sample project using exactly `--nodes=2 --ntasks-per-node=1 --cpus-per-task=1 --trace`. All ten passed from the checkout (job 8867028) and from an installed wheel (job 8869106). The installed Metamath command split a two-proof database across both hosts. The installed Rocq command built a three-module import graph on both hosts, produced byte-identical `.vo` files to stock Make, dispatched zero compiles on a warm build, and rebuilt the affected chain after a proof failure and repair. A one-unit project can use only one worker. To reproduce the test, set `ITPEVAL_TEST_SLURM_PROJECTS` to a writable shared directory inside a two-node CPU allocation with the ten toolchains installed and run `python -m unittest itpeval.tests.test_fleet_projects`.

On November 29, 2026, one Slurm allocation supplied two CPU nodes with two CPUs and 12 GiB per node. Across Lean 4, Rocq, Isabelle, HOL4, HOL Light, Agda, ACL2, Metamath, Mizar and PVS, the native checkers accepted all ten positive controls and rejected all ten negative controls. A dependent command stayed blocked after its prerequisite failed. In a separate Rocq build the nodes compiled independent modules A and C, then B imported both compiled outputs.

A 13-module Lean 4.36.0 build produced 26 byte-identical compiled Lean and generated C artifacts in stock Lake and both distributed build modes. Both nodes performed compiler work during cold builds. Warm builds dispatched zero compiler actions and a broken theorem failed the build. To exercise this from an installed package, set `ITPEVAL_TEST_SLURM_DIR` to a writable shared directory inside a two-node allocation and run `python -m unittest itpeval.tests.test_slurm_lean`.

Metamath 0.198 verified all 48,443 proofs in the pinned `set.mm` database. Two workers checked ranges of 24,222 and 24,221 labels against the same snapshot (SHA-256 `9c4bcad276eab5f8b17b231a4543cfe185c19c95cfb7940780dd1de265610c12`). [Database revision](https://github.com/metamath/set.mm/blob/806509385370b29fe8b1723804777ac21b1ce194/set.mm)

| End-to-end check | Trial 1 | Trial 2 |
| --- | ---: | ---: |
| Stock Metamath, 1 node × 1 CPU | 8.86 s | 7.84 s |
| ITPEval, 1 node × 1 CPU | 12.11 s | 12.06 s |
| ITPEval, 2 nodes × 1 CPU | 7.90 s | 10.42 s |

The trials ran in opposite orders in the same allocation. Stock ran `read set.mm` and `verify proof *` in a Slurm step. Fleet times include snapshot creation, label enumeration, step launch, native checks and coverage reporting. The two-node run improved on one-node Fleet in both trials. Its wall time fell on either side of stock across the two trials.

## Scaling the same workload from one to four nodes

On November 29, 2026, Slurm job 8871585 used subsets of one four-node CPU allocation. Each task had one CPU. The Lean 4.36.0 and Rocq 9.3.0 projects each contained 24 independent modules and one module importing all 24. Each cold build started with its compiled outputs removed. Metamath 0.198 checked the same 48,443-proof `set.mm` revision listed above, with one proof range per task.

| Nodes × tasks per node | Lean cold build | Rocq cold build | Metamath, trial 1 | Metamath, trial 2 |
| --- | ---: | ---: | ---: | ---: |
| 1 × 1 | — | — | 10.59 s | 10.35 s |
| 1 × 2 | 33.41 s | 12.15 s | 7.85 s | 8.63 s |
| 2 × 1 | 24.18 s | 12.31 s | 11.32 s | 10.49 s |
| 4 × 1 | 18.07 s | 7.73 s | 6.56 s | 6.58 s |
| 4 × 2 | 12.58 s | 7.10 s | 6.08 s | 5.90 s |

All selected hosts performed native work. Every Lean build matched 125 stock Lake artifacts byte for byte. Every Rocq build matched 25 stock Make `.vo` files. All eight warm builds dispatched zero compiler actions. The second Metamath trial reversed the order of configurations. Stock Metamath took 8.89 and 8.53 seconds in one single-CPU Slurm step per trial. The four-node checks were faster in these runs. At two total CPUs, Metamath finished sooner when both tasks shared a host. Lean and Rocq times are single cold runs on small projects.

On a separate allocation with 30 single-CPU compiler slots per node (job 8866005), Rocq compiled 60 independent modules and their one dependent module. The two hosts compiled 31 and 30 modules. The outputs matched stock Make. A warm build skipped all 61 compiles, and after repairing a failed module only that module and its dependent rebuilt. To run this test inside the same-sized allocation, set `ITPEVAL_TEST_ROCQ_CPUS=30` and `ITPEVAL_TEST_SLURM_DIR` to a writable shared directory, then run `python -m unittest itpeval.tests.test_slurm_rocq`.

All ten named project builders also passed with `--nodes=4 --ntasks-per-node=1 --cpus-per-task=1` from their native sample projects. Metamath used all four hosts on a four-proof fixture.

The same job submitted one reviewed good proof and one bad proof for each of the ten provers through `fleet run`. One node with two tasks took 335 s, two nodes with one task each took 305 s, and four nodes with two tasks each took 151 s. All 60 native verdicts matched their expected outcomes. In every layout, the scheduler marked the dependent of a rejected proof as blocked. These times include per-candidate environment validation, native prover startup and Slurm step launch.

## Write port proofs on Slurm

For a Lean → Rocq port, first ask the coding agent to map the source definitions and write the Rocq theorem statements in the target project. Inspect the source evidence and the agent's chosen target prerequisites.

```bash
itpeval port plan --ledger target/port.json --item Source.main
```

`source_uses` retains the recorded native relation and whether the name resolved within the source extraction. `depends_on` is the current plan for the translation. If a Rocq library result replaces a chain of Lean lemmas, the agent can update that plan and record the reason. Bundle coverage tells you which kinds of evidence the extractor collected. Missing references can need manual investigation. [Extraction evidence by prover](../guides/extract-and-build-a-dataset/native-evidence.md)

Suppose `Source.main` needs two new lemmas. Give each its own target file with a fixed statement and a proof slot. In the ledger, record the source IDs, prerequisites, target names and paths. In this Rocq example each file contains one `Admitted.` to replace with a full `Proof. … Qed.` block. A repeated slot needs an enclosing `anchor` that occurs exactly once in the file.

```json
{
  "Source.left": {"slot": "Admitted."},
  "Source.right": {"slot": "Admitted."},
  "Source.main": {"slot": "Admitted."}
}
```

Save this as `slots.json`. From an allocated CPU node with the project, ITPEval and target toolchain available on each host, start the workers. This example uses a local chat server that is reachable from every worker and serves the model selected by `ITPEVAL_MODEL`. Set `ITPEVAL_BASE_URL` to its API base URL.

```bash
itpeval port prove --ledger target/port.json --tasks slots.json \
  --agent 'python -m itpeval.port.model_worker' --output runs/first \
  --nodes 2 --ntasks-per-node 1 --cpus-per-task 1
itpeval port audit --ledger target/port.json
```

To use a coding agent, replace `--agent` with its wrapper command. Fleet appends two absolute paths to the argument list. The first is a JSON request with the source declaration, its original excerpt when the extracted source hash matches, prerequisite mappings, target project, template path and half-open UTF-8 proof interval. The second is where the agent writes the replacement proof fragment. Run a trusted wrapper on the compute node and have it edit only its candidate file. Fleet checks the proposed proof in the assigned native file. Configure the target checker to build any compiler artifacts that downstream modules import. Each parallel check needs independent writable build outputs.

When a prerequisite fails, its dependent proofs stay blocked and independent branches continue. A rejected proof restores the original target source. See the worker receipt and candidate in the run directory. Repair the agent or target plan, then rerun with a new output directory. Completed ledger entries are skipped. The final audit handles statement review, whole-project checks and the available axiom probes. [Prover-specific evidence](../agents/proof-checks.md)


In Slurm job 8889883, two Rocq workers attempted independent lemmas on different CPU nodes. One proof failed native checking. Fleet restored that file, kept the other lemma and blocked their dependent. On the next run only the repaired lemma and the dependent ran, and both passed. The trial used deterministic proof fragments to test scheduling and recovery.

Each of the ten built-in provers also accepted a replacement proof in its bundled native example on a CPU node. The Isabelle example used a file-specific allowance for its existing ML block, which checks the exported theorem for skipped proofs. The Metamath example used its fixed database axioms. These runs exercised the native worker path with known proof fragments. They measure neither model accuracy nor scaling speedup.
