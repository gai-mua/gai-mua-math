"""Command line of GAI-MUA Math 1.0 (Topos-MoE).

gaimua prove STATEMENT [--open NS]... [--import MODULE]... [--no-models] [--kernels N]
gaimua doctor [--hash]
gaimua models status|pull [NAME]...
gaimua kernel info
gaimua kernel check STATEMENT PROOF [--heartbeats N]
gaimua mcp-serve [--import MODULE]... [--kernels N] [--ledger FILE] [--prove]
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Any, cast

from gaimua.kernel_client import KernelConfig, KernelPool, KernelProcess


def _prover(imports: list[str], kernels: int) -> Any:
    """`prove` for the MCP server: one Topos-MoE run per call (RELEASE-PLAN.md E5)."""

    def prove(args: dict[str, Any]) -> dict[str, Any]:
        from gaimua.discover import moe  # noqa: PLC0415

        r = moe.prove(
            str(args["statement"]),
            opens=[str(x) for x in cast(list[Any], args.get("opens") or [])],
            use_models=bool(args.get("use_models", True)),
            kernels=kernels,
            imports=tuple(imports or ["GaiMua"]),
        )
        return r.as_json()

    return prove


def mcp_serve(imports: list[str], kernels: int, ledger: str | None, *, prove: bool = False) -> int:
    """Serve the MCP tools on stdio over a pool of kernel processes (M3.5-2); each call is logged by digest."""
    from gaimua.api.mcp_server import McpServer, serve  # noqa: PLC0415

    cfg = KernelConfig(imports=tuple(imports or ["Mathlib"]), start_timeout_s=900, call_timeout_s=300)
    log = Path(ledger) if ledger else None

    def record(entry: dict[str, Any]) -> None:
        if log is not None:
            with log.open("a", encoding="utf-8", newline="\n") as f:
                f.write(json.dumps(entry, ensure_ascii=False, sort_keys=True) + "\n")

    with KernelPool(size=kernels, config=cfg) as pool:

        def call(method: str, params: dict[str, Any]) -> dict[str, Any]:
            return pool.call(method, params).result

        serve(McpServer(call, record, prove=_prover(imports, kernels) if prove else None))
    return 0


def main(argv: list[str] | None = None) -> int:
    """Run the command line; the exit code is 0 exactly when the outcome is `Success`."""
    ap = argparse.ArgumentParser(prog="gaimua")
    sub = ap.add_subparsers(dest="group", required=True)
    k = sub.add_parser("kernel", help="the Lean kernel service")
    ks = k.add_subparsers(dest="cmd", required=True)
    ks.add_parser("info", help="kernel identity and consistency hash")
    c = ks.add_parser("check", help="check a statement and a proof")
    c.add_argument("statement")
    c.add_argument("proof")
    c.add_argument("--heartbeats", type=int, default=400000)
    m = sub.add_parser("mcp-serve", help="serve the kernel to an MCP client on stdio (check, step, resolve, premises)")
    m.add_argument("--import", dest="imports", action="append", default=[])
    m.add_argument("--kernels", type=int, default=2)
    m.add_argument("--ledger", default=None)
    m.add_argument("--prove", action="store_true", help="also offer the tool `prove` (Topos-MoE)")
    p = sub.add_parser("prove", help="prove a Lean statement with Topos-MoE; prints the proof and the records")
    p.add_argument("statement")
    p.add_argument("--open", dest="opens", action="append", default=[])
    p.add_argument("--import", dest="imports", action="append", default=[])
    p.add_argument("--no-models", action="store_true", help="the closers and the kernel only (the cpu profile)")
    p.add_argument("--kernels", type=int, default=2)
    d = sub.add_parser("doctor", help="what this machine can run, and the profile chosen for it")
    d.add_argument("--hash", action="store_true", help="also check the SHA-256 of the model files")
    md = sub.add_parser("models", help="the model files of the experts")
    md.add_argument("action", choices=["status", "pull"])
    md.add_argument("names", nargs="*")
    args = ap.parse_args(argv)
    if args.group == "mcp-serve":
        return mcp_serve(args.imports, args.kernels, args.ledger, prove=args.prove)
    if args.group == "prove":
        res = _prover(args.imports, args.kernels)(
            {"statement": args.statement, "opens": args.opens, "use_models": not args.no_models}
        )
        sys.stdout.write(json.dumps(res, ensure_ascii=False, indent=1) + "\n")
        return 0 if res["proved"] else 1
    if args.group == "doctor":
        from gaimua import doctor  # noqa: PLC0415

        rep = doctor.run(check_hash=args.hash)
        sys.stdout.write(json.dumps(rep, ensure_ascii=False, indent=1) + "\n")
        return 0 if rep["ready"] else 1
    if args.group == "models":
        from gaimua import models  # noqa: PLC0415

        out_m: Any = models.status() if args.action == "status" else models.pull(args.names or None)
        sys.stdout.write(json.dumps(out_m, ensure_ascii=False, indent=1) + "\n")
        return 0
    with KernelProcess(KernelConfig()) as kp:
        if args.cmd == "info":
            out = {"info": kp.info, "kernel_consistency_hash": kp.consistency_hash}
            ok = True
        else:
            r = kp.call("check", {"statement": args.statement, "proof": args.proof, "heartbeats": args.heartbeats})
            out = r.result or {"outcome": {"tag": r.outcome.tag, "detail": str(r.outcome)}}
            ok = r.outcome.tag == "Success"
    sys.stdout.write(json.dumps(out, ensure_ascii=False, indent=1) + "\n")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
