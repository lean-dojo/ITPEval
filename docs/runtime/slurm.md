# Slurm builds and proof checks

## Build a Lean project across nodes

Run this from a project that pins `leanprover/lean4:v4.36.0` in `lean-toolchain`. Install that stable toolchain and ITPEval at paths every compute node can reach. The nodes need a shared checkout, shared dependency and build directories, and connectivity between the workers and the first node.

```bash
sbatch --nodes=2 --ntasks-per-node=1 --cpus-per-task=4 --time=00:30:00 \
  --wrap='itpeval fleet lean-build --jobs-per-node 2 --cpus-per-job 2 --trace'
```

Each node runs two compiler processes with two threads apiece. Omitting `--jobs-per-node` fills the allocated CPUs on the smallest selected node at the requested thread count. One Lake process owns the import graph, determines which modules need rebuilding and sends ready `lean` and `leanir` actions to those processes. Native linking and custom Lake jobs run on the coordinator. A dependency chain limits parallelism even when more CPUs are available. Stock Lake can reuse the resulting build directory.

Use `--nodes N` to use a subset of an allocation, `--project DIR` to select a checkout, and `--toolchain DIR` to select an installed distribution explicitly. Append a target such as `-- MyLibrary`. With `--pipeline-imports`, the bundled 4.36 driver overlaps eligible import and module work. A compiler or worker failure propagates through the Slurm step. Running the command again lets Lake use completed artifacts.

ITPEval bundles the MIT-licensed driver and workers from Lev at revision `29e4e9de`. For a Lean-only installation, Lev also offers memory-based admission, step retries, build analysis and independent kernel checks. [Upstream runtime](https://github.com/Robertboy18/lev/tree/29e4e9de6495004b008568719d90efbf75feb82b/lean/lakefleet) · [Lev](https://github.com/Robertboy18/lev)

## Check a proof batch or a project graph

From the ITPEval checkout, install the Metamath, Mizar and PVS toolchains into your shared ITPEval prefix. The bundled example checks one database, one article, and one theory. Supply a fresh output directory on shared storage for each run.

```bash
sbatch --nodes=2 --ntasks-per-node=1 --cpus-per-task=2 --time=00:30:00 \
  --wrap='itpeval fleet run examples/fleet/plan.json --jobs-per-node 2 --output runs/example-1'
```

Use a trusted JSON plan. Each unit has a unique `id`, a `kind`, and optional `needs` listing prerequisite IDs. Paths are relative to the plan file. Nodes need access to the same ITPEval installation, native tools, input files and output directory at the same paths. Keep inputs fixed during a run. Add your site's account, partition and memory settings to the allocation.

| Kind | What one unit checks |
| --- | --- |
| `verify` | A candidate against an existing ITPEval environment lock on any of the ten backends. Supply `lock` and a text `candidate` or `candidate_file`. Optional `manifest` selects a completion manifest inside the locked project. The report includes the normal native verification evidence. |
| `metamath` | A self-contained `.mm` database. Supply `database` and an optional `shards` count. Every shard reads the same snapshot, with its scopes and assumptions intact. ITPEval assigns contiguous ranges of `$p` labels, checks the count against the native parser, and compares each native range receipt with the complete list of labels assigned to that worker. Downstream units wait for every shard. Expand `$[ … $]` includes before using this mode. |
| `mizar` | An entire article. Supply a `project` directory and relative `.miz` `entrypoint`. The native driver accommodates and verifies a private copy against the installed MML or the supplied project environment. Build any required local `prel` or `dict` first. |
| `pvs` | A ProofLite theory file. Supply `project`, a relative `.pvs` `entrypoint`, and the expected `obligations`, including relevant TCC names. The worker replays proofs in a private context with oracles disabled and requires complete totals and named completions. |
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

The same mechanism can run a project’s standalone ACL2 book certifications, HOL4 theory builds, Agda module checks, Isabelle sessions, or independent HOL Light driver scripts. The plan author specifies the dependencies and each tool’s output ownership. ITPEval discovers Lake’s graph automatically for `lean-build`. The generic scheduler uses one Slurm step per unit, so group very short build commands into coarser targets. Concurrent steps reserve distinct CPUs and share the node memory granted to the allocation. [Slurm step memory](https://slurm.schedmd.com/srun.html#OPT_mem)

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

On November 29, 2026, one Slurm allocation supplied two CPU nodes with two CPUs and 12 GiB per node. Across Lean 4, Rocq, Isabelle, HOL4, HOL Light, Agda, ACL2, Metamath, Mizar and PVS, the native checkers accepted all ten positive controls and rejected all ten negative controls. A dependent command stayed blocked after its prerequisite failed. In a separate Rocq build the nodes compiled independent modules A and C, then B imported both compiled outputs.

A 13-module Lean 4.36.0 build produced 26 byte-identical compiled Lean and generated C artifacts in stock Lake and both distributed build modes. Both nodes performed compiler work during cold builds. Warm builds dispatched zero compiler actions and a broken theorem failed the build. To exercise this from an installed package, set `ITPEVAL_TEST_SLURM_DIR` to a writable shared directory inside a two-node allocation and run `python -m unittest itpeval.tests.test_slurm_lean`.

Metamath 0.198 verified all 48,443 proofs in the pinned `set.mm` database. Two workers checked ranges of 24,222 and 24,221 labels against the same snapshot (SHA-256 `9c4bcad276eab5f8b17b231a4543cfe185c19c95cfb7940780dd1de265610c12`). [Database revision](https://github.com/metamath/set.mm/blob/806509385370b29fe8b1723804777ac21b1ce194/set.mm)

| End-to-end check | Trial 1 | Trial 2 |
| --- | ---: | ---: |
| Stock Metamath, 1 node × 1 CPU | 8.86 s | 7.84 s |
| ITPEval, 1 node × 1 CPU | 12.11 s | 12.06 s |
| ITPEval, 2 nodes × 1 CPU | 7.90 s | 10.42 s |

The trials ran in opposite orders in the same allocation. Stock ran `read set.mm` and `verify proof *` in a Slurm step. Fleet times include snapshot creation, label enumeration, step launch, native checks and coverage reporting. The two-node run improved on one-node Fleet in both trials. Its wall time fell on either side of stock across the two trials.
