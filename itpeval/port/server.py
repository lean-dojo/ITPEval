"""Tools for coding agents that port a library between provers, served over stdio.

Install with `pip install 'itpeval[agent]'`. The server speaks MCP on standard
input and output and opens no network port.
"""
from __future__ import annotations

import asyncio
import threading
from typing import Any

from . import api


async def _offload(function, **kwargs):
    """Run a long native job in a worker thread so the server keeps answering, and stop it if the call is cancelled."""
    cancel = threading.Event()
    try:
        return await asyncio.to_thread(function, cancel=cancel, **kwargs)
    except asyncio.CancelledError:
        cancel.set()
        raise


def build_server():
    try:
        from mcp.server.fastmcp import FastMCP
    except ImportError as exc:  # pragma: no cover - depends on the optional extra
        raise SystemExit("the port tools need the MCP SDK: pip install 'itpeval[agent]'") from exc

    server = FastMCP("itpeval", instructions=(
        "ITPEval checks files with each prover's own tools. Start one port with port_init or every other target with port_all. Use port_plan to inspect source evidence and target prerequisites. Read port_status "
        "for the next declarations, record progress with port_update, check files with check_file or the "
        "target build with build, and finish with audit. Follow the port-a-library skill."))

    @server.tool()
    def port_init(source_prover: str, source_root: str, target_prover: str, target_root: str, main: list[str],
                  build: list[str] | None = None, bundles: list[str] | None = None,
                  ledger: str | None = None) -> dict[str, Any]:
        """Start a port and write its ledger (default TARGET_ROOT/port.json).

        main: names of the source theorems the port must deliver. bundles: extraction bundle directories from
        `itpeval dataset` on the source project; they seed every declaration with its dependencies.
        build: the target project's native build command as an argument list, e.g. ["lake", "build"].
        """
        return api.init(source_prover=source_prover, source_root=source_root, target_prover=target_prover,
                        target_root=target_root, main=main, build=build, bundles=bundles, ledger=ledger)

    @server.tool()
    def port_all(source_prover: str, source_root: str, main: list[str], target_root: str | None = None,
                 bundles: list[str] | None = None) -> dict[str, Any]:
        """Create or resume a ledger per target. Write each target in this agent session and audit it separately."""
        from .all_targets import port_all as prepare_ports
        return prepare_ports(source_prover=source_prover, source_root=source_root, main=main,
                             target_root=target_root, bundles=bundles)

    @server.tool()
    def port_status(ledger: str | None = None, limit: int = 20) -> dict[str, Any]:
        """Counts by status, the main theorems, the next declarations whose dependencies already exist,
        stated declarations still to prove, and warnings about incomplete dependency data."""
        return api.status(ledger=ledger, limit=limit)

    @server.tool()
    def port_plan(ledger: str | None = None, item: str | None = None) -> dict[str, Any]:
        """Inspect the source evidence and the selected target prerequisites for a declaration."""
        return api.plan(ledger=ledger, item=item)

    @server.tool()
    def port_update(changes: list[dict[str, Any]], ledger: str | None = None) -> dict[str, Any]:
        """Record progress. Each change has an id and any of: status (todo, stated, done, blocked, skipped),
        target_name, target_file (relative to the target root), note, review (approved, rejected),
        review_note, reviewed_text (the exact statement in target_file), reviewed_definitions (a list
        of {file, text} entries for supporting definition excerpts under the target root), depends_on,
        kind, name, source_path, and statement. An unknown id adds a new item.
        blocked and skipped need a note. Changing a statement, its source, its target, or its reviewed
        evidence requires a fresh approval."""
        return api.update(changes=changes, ledger=ledger)

    @server.tool()
    def port_configure(ledger: str | None = None, build: list[str] | None = None, check: list[str] | None = None,
                       check_success: str | None = None, build_success: str | None = None,
                       allowances: list[dict[str, str]] | None = None,
                       allowed_axioms: list[dict[str, str]] | None = None,
                       module_root: str | None = None) -> dict[str, Any]:
        """Set the target build command; the single-file check command (an argument list using {file}, {rel},
        {dir}, {root} or {stem}); regular expressions the check or build output must match to count as success;
        allowances ({file or "*", token, reason}) for constructs the audit flags for review; axioms the main
        theorems may rest on ({name, reason}); or the Lean module root (the Lake library's source directory)."""
        return api.configure(ledger=ledger, build=build, check=check, check_success=check_success,
                             build_success=build_success, allowances=allowances, allowed_axioms=allowed_axioms,
                             module_root=module_root)

    @server.tool()
    async def check_file(file: str, ledger: str | None = None, prover: str | None = None,
                         project_dir: str | None = None, timeout_s: int = 600) -> dict[str, Any]:
        """Check one file with the prover's own tools. Without prover, use the port ledger's target prover, root
        and check command. accepted is the prover's verdict; complete also requires that the file uses no
        forbidden construct such as sorry or a new axiom."""
        return await _offload(api.check, file=file, ledger=ledger, prover=prover, project_dir=project_dir,
                              timeout_s=timeout_s)

    @server.tool()
    async def build(ledger: str | None = None, timeout_s: int = 3600) -> dict[str, Any]:
        """Run the target project's native build command with a deadline that stops every child process."""
        return await _offload(api.build, ledger=ledger, timeout_s=timeout_s)

    @server.tool()
    async def audit(ledger: str | None = None, timeout_s: int = 7200) -> dict[str, Any]:
        """Final gate: every declaration the main theorems need is done, each main statement was approved and its
        reviewed text is still in the target, no forbidden or unexplained construct remains, the build and the
        main files check, and for Lean, Rocq and HOL Light the main theorems rest only on allowed axioms."""
        return await _offload(api.audit, ledger=ledger, timeout_s=timeout_s)

    @server.tool()
    def toolchain(prover: str) -> dict[str, Any]:
        """Where the prover's native tools are installed, for writing build commands."""
        return api.toolchain(prover=prover)

    return server


def main() -> None:
    build_server().run("stdio")


if __name__ == "__main__":
    main()
