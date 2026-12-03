"""The MCP server (M3.5-2; D40 layer three, the server direction): outside models drive the Lean kernel.

A Model Context Protocol client — an outside frontier model, for M5 (D43 item 4) — reaches the engine over standard
input and output (JSON-RPC 2.0, one message per line) and may call four tools: check a statement and a proof, run one
tactic step, resolve names the library does not have, retrieve premises. Every answer is the kernel's or ring R2's
reply as JSON text; a check is accepted only when the kernel accepted it. The server holds a kernel pool and nothing
else: no store writer and no signing key, so an outside model can test any idea against the kernel but can admit,
sign or promote nothing. Each call may be recorded in an append-only ledger by the digests of its arguments and of
the reply, so what an outside model tried can be replayed.

Run: `gaimua mcp-serve` (stdio). Only the server direction is implemented; the client direction (the engine calling
an outside model through MCP) is reserved and off (D40).

GAI-MUA Math 1.0 (RELEASE-PLAN.md E5, D93) adds a fifth tool, `prove`, when the server is given a prover: the
statement is routed through Topos-MoE (`discover/moe.py`) and the answer is the proof the kernel accepted, with the
expert of every goal and the kernel's verdicts on the run's records, or the obstruction where the run stopped. The
invariant is unchanged: `prove` returns a proof and records; it admits, signs and promotes nothing.
"""

from __future__ import annotations

import hashlib
import json
import sys
from collections.abc import Callable
from dataclasses import dataclass, field
from typing import Any, TextIO, cast

from gaimua.canon import jcs
from gaimua.trace import implements

PROTOCOLS = ("2025-11-25", "2025-06-18", "2025-03-26")
SERVER = {"name": "gaimua-kernel", "version": "1.0.0"}
HEARTBEATS = 400000

Call = Callable[[str, dict[str, Any]], dict[str, Any]]
Prove = Callable[[dict[str, Any]], dict[str, Any]]


def _digest(v: Any) -> str:
    return hashlib.sha256(jcs.canonical_bytes(v)).hexdigest()


def _schema(props: dict[str, Any], required: list[str]) -> dict[str, Any]:
    return {"type": "object", "properties": props, "required": required, "additionalProperties": False}


_STMT = {"type": "string", "description": "a Lean 4 proposition, one term"}
_OPENS = {"type": "array", "items": {"type": "string"}, "description": "namespaces to open, e.g. Nat, Real"}

TOOLS: list[dict[str, Any]] = [
    {
        "name": "lean_check",
        "description": "Check a proof of a statement with the Lean kernel (Lean v4.36.0-rc2, Mathlib b7fb16a940e9). "
        "Accepted only if the kernel replays it and its axioms are propext, Classical.choice and Quot.sound.",
        "inputSchema": _schema(
            {"statement": _STMT, "proof": {"type": "string"}, "opens": _OPENS}, ["statement", "proof"]
        ),
    },
    {
        "name": "lean_step",
        "description": "Run a tactic prefix on a statement and report the goals that remain, that none remains, or "
        "Lean's error. Concludes nothing; a proof is judged by lean_check.",
        "inputSchema": _schema(
            {"statement": _STMT, "tactics": {"type": "array", "items": {"type": "string"}}, "opens": _OPENS},
            ["statement", "tactics"],
        ),
    },
    {
        "name": "lean_resolve",
        "description": "Current names in this Mathlib for names it does not have (renamed or deprecated lemmas).",
        "inputSchema": _schema({"names": {"type": "array", "items": {"type": "string"}}}, ["names"]),
    },
    {
        "name": "lean_premises",
        "description": "The theorems of this Mathlib most relevant to a statement, with their signatures.",
        "inputSchema": _schema({"statement": _STMT, "opens": _OPENS, "k": {"type": "integer"}}, ["statement"]),
    },
]

PROVE_TOOL: dict[str, Any] = {
    "name": "prove",
    "description": "Prove a statement with GAI-MUA Math 1.0 (Topos-MoE): the closers, the whole-proof expert "
    "(Goedel-Prover-V2-8B) and the step expert (BFS-Prover-V2-7B), routed by coverage and glued by the Lean kernel. "
    "Returns the proof the kernel accepted with the expert of every goal and the kernel's verdicts on the run's "
    "records, or the obstruction where the run stopped. Minutes per statement on a single GPU.",
    "inputSchema": _schema(
        {"statement": _STMT, "opens": _OPENS, "use_models": {"type": "boolean", "description": "default true"}},
        ["statement"],
    ),
}


def _params(name: str, a: dict[str, Any]) -> tuple[str, dict[str, Any]]:
    opens = [str(x) for x in cast(list[Any], a.get("opens") or [])]
    if name == "lean_check":
        return "check", {
            "statement": str(a["statement"]),
            "proof": str(a["proof"]),
            "heartbeats": HEARTBEATS,
            "opens": opens,
        }
    if name == "lean_step":
        return "tactic.step", {
            "statement": str(a["statement"]),
            "heartbeats": HEARTBEATS,
            "opens": opens,
            "tactics": [str(t) for t in cast(list[Any], a.get("tactics") or [])],
        }
    if name == "lean_resolve":
        return "index.resolve", {"names": [str(n) for n in cast(list[Any], a.get("names") or [])]}
    if name == "lean_premises":
        return "index.premises", {"statement": str(a["statement"]), "opens": opens, "k": int(a.get("k") or 16)}
    raise KeyError(name)


@implements("GM-PRP-001", "GM-MAT-005")
@dataclass(slots=True)
class McpServer:
    """The protocol state of one connection; `call` reaches the kernel (`KernelPool.call` wrapped)."""

    call: Call
    record: Callable[[dict[str, Any]], None] | None = None
    prove: Prove | None = None
    initialized: bool = False
    log: list[str] = field(default_factory=list[str])

    def handle(self, msg: dict[str, Any]) -> dict[str, Any] | None:
        """One JSON-RPC message in, its response out (None for a notification)."""
        mid, method = msg.get("id"), str(msg.get("method") or "")
        params = cast(dict[str, Any], msg.get("params") or {})
        if mid is None:  # a notification: nothing is answered
            self.initialized = self.initialized or method == "notifications/initialized"
            return None
        try:
            result = self._dispatch(method, params)
        except KeyError as e:
            return {"jsonrpc": "2.0", "id": mid, "error": {"code": -32602, "message": f"invalid params: {e}"}}
        if result is None:
            return {"jsonrpc": "2.0", "id": mid, "error": {"code": -32601, "message": f"unknown method {method}"}}
        return {"jsonrpc": "2.0", "id": mid, "result": result}

    def _dispatch(self, method: str, params: dict[str, Any]) -> dict[str, Any] | None:
        if method == "initialize":
            asked = str(params.get("protocolVersion") or "")
            return {
                "protocolVersion": asked if asked in PROTOCOLS else PROTOCOLS[0],
                "capabilities": {"tools": {"listChanged": False}},
                "serverInfo": SERVER,
                "instructions": "Every answer comes from the Lean kernel or concludes nothing; only "
                "lean_check accepts a proof.",
            }
        if method == "ping":
            return {}
        if method == "tools/list":
            return {"tools": TOOLS + ([PROVE_TOOL] if self.prove is not None else [])}
        if method == "tools/call":
            return self._tool(str(params["name"]), cast(dict[str, Any], params.get("arguments") or {}))
        return None

    def _tool(self, name: str, args: dict[str, Any]) -> dict[str, Any]:
        if name == "prove" and self.prove is not None:
            if "statement" not in args:
                raise KeyError("statement")
            res = self.prove(args)
            if self.record is not None:
                self.record(
                    {
                        "tool": name,
                        "arguments_sha256": _digest(args),
                        "statement_sha256": str(res.get("statement_sha256", "")),
                        "outcome": "Success" if res.get("proved") else "Open",
                    }
                )
            text = json.dumps(res, ensure_ascii=False, sort_keys=True)
            return {"content": [{"type": "text", "text": text}], "isError": not res.get("proved")}
        rpc, p = _params(name, args)
        reply = self.call(rpc, p)
        outcome = cast(dict[str, Any], reply.get("outcome") or {})
        text = jcs.canonical(reply)
        if self.record is not None:
            self.record(
                {
                    "tool": name,
                    "arguments_sha256": _digest(args),
                    "reply_sha256": _digest(reply),
                    "outcome": str(outcome.get("tag", "")),
                }
            )
        bad = outcome.get("tag") not in ("Success",)
        return {"content": [{"type": "text", "text": text}], "isError": bad}


def serve(server: McpServer, stdin: TextIO = sys.stdin, stdout: TextIO = sys.stdout) -> None:
    """Serve one connection until standard input closes."""
    for raw in stdin:
        line = raw.strip()
        if not line:
            continue
        try:
            msg = cast(dict[str, Any], json.loads(line))
        except json.JSONDecodeError:
            out: dict[str, Any] | None = {
                "jsonrpc": "2.0",
                "id": None,
                "error": {"code": -32700, "message": "parse error"},
            }
        else:
            out = server.handle(msg)
        if out is not None:
            stdout.write(json.dumps(out, ensure_ascii=False) + "\n")
            stdout.flush()
