"""The MCP tool `prove` of GAI-MUA Math 1.0 (RELEASE-PLAN.md E5): listed only with a prover, answered from it."""

from __future__ import annotations

import json
from typing import Any

import pytest

from gaimua.api.mcp_server import PROVE_TOOL, TOOLS, McpServer


def _kernel(_m: str, _p: dict[str, Any]) -> dict[str, Any]:
    return {"outcome": {"tag": "Success"}}


def _call(srv: McpServer, args: dict[str, Any]) -> dict[str, Any]:
    out = srv.handle(
        {"jsonrpc": "2.0", "id": 9, "method": "tools/call", "params": {"name": "prove", "arguments": args}}
    )
    assert out is not None
    return out


@pytest.mark.requirement("GM-PRP-001", "GM-MAT-005")
def test_prove_listed_only_with_a_prover() -> None:
    plain = McpServer(_kernel)
    listed = plain.handle({"jsonrpc": "2.0", "id": 1, "method": "tools/list"})
    assert listed is not None
    assert [t["name"] for t in listed["result"]["tools"]] == [t["name"] for t in TOOLS]
    srv = McpServer(_kernel, prove=lambda _a: {"proved": True})
    listed = srv.handle({"jsonrpc": "2.0", "id": 2, "method": "tools/list"})
    assert listed is not None
    assert listed["result"]["tools"][-1] == PROVE_TOOL


@pytest.mark.requirement("GM-PRP-001", "GM-MAT-005")
def test_prove_answers_from_the_prover_and_is_recorded() -> None:
    recorded: list[dict[str, Any]] = []
    seen: list[dict[str, Any]] = []

    def prover(a: dict[str, Any]) -> dict[str, Any]:
        seen.append(a)
        return {"proved": a["statement"] == "True", "statement_sha256": "s", "proof": "by trivial"}

    srv = McpServer(_kernel, recorded.append, prove=prover)
    ok = _call(srv, {"statement": "True"})
    bad = _call(srv, {"statement": "False"})
    assert ok["result"]["isError"] is False
    assert json.loads(ok["result"]["content"][0]["text"])["proof"] == "by trivial"
    assert bad["result"]["isError"] is True
    assert [r["outcome"] for r in recorded] == ["Success", "Open"]
    assert seen[0] == {"statement": "True"}
    missing = _call(srv, {})
    assert missing["error"]["code"] == -32602


@pytest.mark.requirement("GM-PRP-001", "GM-MAT-005")
def test_prove_without_a_prover_is_not_a_tool() -> None:
    srv = McpServer(_kernel)
    with pytest.raises(KeyError):
        srv._tool("prove", {"statement": "True"})
