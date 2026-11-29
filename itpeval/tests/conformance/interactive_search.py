"""Qualify native proof search and action checkpoints with an independent replay."""

import argparse
from pathlib import Path

from itpeval.backends.registry import curated_project, get_backend
from itpeval.environments import prepare_project
from itpeval.environments.cache import write_json
from itpeval.learning.native_proofs import SearchWithATP
from itpeval.learning.portfolio import ProofPortfolio, replay_portfolio, search_portfolio
from itpeval.learning.qualification import _record
from itpeval.runtime.proof_driver import NativeProofAction, NativeProofCheckpoint, NativeProofDriver


# Each reviewed fixture has a native search and an independently checkable proof.
FIXTURES = {"acl2": "automation", "agda": "auto", "metamath": "completion",
            "mizar": "justifications", "pvs": "grind"}


def _opening(prover):
    if prover == "acl2":
        return (NativeProofAction("command", "promote"),), NativeProofAction("command", "s"), None
    if prover == "agda":
        return (), NativeProofAction("term", "x"), None
    if prover == "metamath":
        prefix = (NativeProofAction("assign", "distinct", step_index=1),
                  NativeProofAction("assign", "vx", step_index=1))
        return prefix, NativeProofAction("assign", "vx", step_index=2), None
    if prover == "mizar":
        return (), NativeProofAction("edit_document", "by TARSKI:2"), None
    prefix = (NativeProofAction("command", "(skosimp)"), NativeProofAction("command", "(split)"))
    return prefix, NativeProofAction("command", "(skip)"), "(then (skosimp) (split) (grind))"


def qualify(prover, prefix, cache, output, report):
    project = curated_project(prover).parent / FIXTURES[prover]
    prepared = prepare_project(prover, project, prefix=prefix, cache=cache)
    task = get_backend(prover).build_task(prepared)
    driver = NativeProofDriver(task, prepared)
    prefix_actions, alternate, proof_fragment = _opening(prover)
    for action in prefix_actions:
        if not driver.advance(action).committed:
            raise ValueError(f"{prover} could not open the reviewed automation goal")

    def propose(_task, _state, history):
        return (SearchWithATP(),) if history else (alternate, SearchWithATP())

    start = driver.checkpoint()
    portfolio = search_portfolio(driver, propose, policy_id=f"qualification-{prover}",
                                 max_depth=4, max_trials=8, timeout_s=task.budgets.timeout_s,
                                 proof_fragment=proof_fragment)
    if (portfolio.outcome != "accepted" or driver.checkpoint() != start
            or portfolio.observation.status != "open" or not portfolio.observation.native):
        raise ValueError(f"{prover} did not produce an independent native portfolio: {portfolio.outcome}")
    replay = replay_portfolio(ProofPortfolio.from_dict(portfolio.to_dict()), task=task, prepared=prepared)
    if replay.finalization.evidence.task_success is not True or replay.atp is None:
        raise ValueError(f"{prover} portfolio did not finish with a checked native search")

    # Single-edit proofs still have a valid nonempty checkpoint at the ready state.
    steps = replay.transitions[:-1] or replay.transitions
    if not steps or any(not step.committed for step in replay.transitions):
        raise ValueError(f"{prover} portfolio did not produce a checkpointable native proof")
    checkpoint = NativeProofCheckpoint(task.task_id, prepared.environment_id,
                                       tuple(step.action for step in steps),
                                       (replay.initial.state_id, *(step.observation.state_id for step in steps)))
    restored = NativeProofDriver.from_checkpoint(task, prepared, checkpoint)
    observed = restored.observe()
    expected = steps[-1].observation
    # The state identity excludes native diagnostics tied to temporary workspaces.
    if (restored.checkpoint() != checkpoint
            or (observed.status, observed.state_id) != (expected.status, expected.state_id)):
        raise ValueError(f"{prover} native checkpoint restored a different proof state")

    operations = dict.fromkeys(("atp_from_state", "automated_search", "checkpoint_actions",
                                "proof_portfolio"), True)
    native = {"portfolio": portfolio.to_dict(), "replay": replay.to_dict(),
              "checkpoint": checkpoint.to_dict(), "restored": observed.to_dict()}
    if prover in {"acl2", "metamath"}:
        operations.update(inspect_goals=True, step_proof=True)
    if prover == "mizar":
        rejected = driver.advance(alternate)
        corrected = driver.advance(replay.transitions[-1].action)
        checked = driver.finalize()
        if (not rejected.committed or rejected.observation.status != "rejected"
                or not corrected.committed or corrected.observation.status != "ready"
                or checked.evidence.task_success is not True):
            raise ValueError("Mizar did not trace rejection, repair and verification of the same article")
        operations.update(inspect_goals=True, action_traces=True)
        native["action_trace"] = {"rejected": rejected.to_dict(), "corrected": corrected.to_dict(),
                                  "finalization": checked.to_dict()}
    identity = {"prover": prover, "environment_id": prepared.environment_id,
                "prover_build": prepared.spec.prover_build}
    receipt = output / prover / "interactive-search.json"
    write_json(receipt, {**identity, "operations": operations, "native": native})
    _record(report, [{**identity, "operation": operation, "status": "implemented/tested",
                      "evidence_path": str(receipt.relative_to(report.parent))} for operation in operations])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prover", required=True, choices=FIXTURES)
    for option in ("prefix", "cache", "output", "report"):
        parser.add_argument(f"--{option}", required=True, type=Path)
    args = parser.parse_args()
    qualify(args.prover, args.prefix, args.cache, args.output, args.report)


if __name__ == "__main__":
    main()
