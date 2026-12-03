"""A minimal MCP client of GAI-MUA Math: start the server on stdio, list its tools, ask it to prove a statement.

  uv run python examples/mcp_client.py ["STATEMENT"] [--no-models]

A language model that speaks MCP does the same through its host (examples/mcp-claude-desktop.json,
examples/mcp-cursor.json); this script shows the exchange itself.
"""

from __future__ import annotations

import json
import subprocess
import sys


def main() -> int:
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    statement = args[0] if args else "(3 : ℕ) * 4 = 12"
    use_models = "--no-models" not in sys.argv
    proc = subprocess.Popen(
        [sys.executable, "-m", "gaimua.cli", "mcp-serve", "--prove", "--import", "GaiMua", "--kernels", "1"],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        text=True,
        encoding="utf-8",
    )
    assert proc.stdin is not None
    assert proc.stdout is not None
    msgs = [
        {"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"protocolVersion": "2025-11-25"}},
        {"jsonrpc": "2.0", "method": "notifications/initialized"},
        {"jsonrpc": "2.0", "id": 2, "method": "tools/list"},
        {
            "jsonrpc": "2.0",
            "id": 3,
            "method": "tools/call",
            "params": {"name": "prove", "arguments": {"statement": statement, "use_models": use_models}},
        },
    ]
    for m in msgs:
        proc.stdin.write(json.dumps(m, ensure_ascii=False) + "\n")
    proc.stdin.close()
    proved = False
    for line in proc.stdout:
        reply = json.loads(line)
        if reply.get("id") == 2:
            print("tools:", [t["name"] for t in reply["result"]["tools"]])
        if reply.get("id") == 3:
            answer = json.loads(reply["result"]["content"][0]["text"])
            proved = bool(answer["proved"])
            print("proved:", proved)
            print("experts:", answer["experts"])
            print("kernel verdicts:", answer["kernel_verdicts"])
            print(answer["proof"] or answer["obstruction"])
    proc.wait()
    return 0 if proved else 1


if __name__ == "__main__":
    sys.exit(main())
