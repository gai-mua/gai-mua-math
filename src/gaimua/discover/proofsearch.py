"""The search leg of proof synthesis (E86): the step search with the local model, hybridised with Lean's own search
and closers, on a kernel pool. Engine-general wiring of existing parts (M3.5 proposers, `attack.search`).

`session(use_model)` is a context manager yielding `(kcheck, search_fn)`:
* `kcheck(statement, proof, opens)` — the kernel's `check`;
* `search_fn(statement, opens, start)` — a best-first search (`attack.search.search`) whose proposer is the premise
  proposer for the statement, followed by the step model (BFS-Prover-V2-7B behind llama-server on the loopback) when
  `use_model` is set, and Lean's search and closers.
"""

from __future__ import annotations

import contextlib
from collections.abc import Iterator
from dataclasses import replace
from pathlib import Path
from typing import Any

from gaimua import models as MD

ROOT = Path(__file__).resolve().parents[4]
GGUF = MD.model_path("BFS-Prover-V2-7B")  # E6: the models directory of gaimua.models (GAIMUA_MODELS)
LLAMA = MD.llama_server()
IMPORTS = ("GaiMua", "GaiMua.Research.StandardConjectures.All")


@contextlib.contextmanager
def session(
    use_model: bool = True,
    kernels: int = 3,
    expansions: int = 40,
    seconds: float = 300.0,
    imports: tuple[str, ...] = IMPORTS,
    retrieval: Any = None,
    kernel_calls: int = 600,
    pool: Any = None,
) -> Iterator[tuple[Any, Any, dict[str, Any]]]:
    """`imports` is the environment: a masked regeneration imports only the modules below the masked theorems."""
    from gaimua.attack.search import Budget, Engine, search  # noqa: PLC0415
    from gaimua.kernel_client import KernelConfig, KernelPool  # noqa: PLC0415
    from gaimua.proposers.hybrid import HybridProposer  # noqa: PLC0415
    from gaimua.proposers.premise import PremiseProposer  # noqa: PLC0415
    from gaimua.proposers.protocol import ModelIdentity  # noqa: PLC0415

    info: dict[str, Any] = {"model": False}
    cfg = KernelConfig(imports=imports, start_timeout_s=900, call_timeout_s=600, memory_limit_bytes=12 * 2**30)
    server = None
    owned = pool is None
    if owned:
        pool = KernelPool(size=kernels, config=cfg)
        pool.start()
    try:

        def call(m: str, p: dict[str, Any]) -> dict[str, Any]:
            return pool.call(m, p).result

        premise = PremiseProposer(call)
        model = None
        if use_model and GGUF.exists() and LLAMA.exists():
            from gaimua.proposers.local import LlamaServer, ServerConfig, StepProposer  # noqa: PLC0415

            reg = next(m for m in MD.REGISTRY if m.name == "BFS-Prover-V2-7B")
            ident = ModelIdentity("local", "BFS-Prover-V2-7B", reg.revision, reg.sha256, "Q6_K")
            server = LlamaServer(ServerConfig(binary=LLAMA, model=GGUF), log=ROOT / "out" / "m5" / "rsl" / "llama.log")
            try:
                server.start()
                model = HybridProposer(StepProposer(ident))
                info["model"] = True
            except Exception as ex:
                info["model_error"] = repr(ex)[:300]
                server = None

        def propose(req: Any) -> Any:
            a = premise.propose(req)
            parts = [a]
            if retrieval is not None:
                parts.insert(0, retrieval.propose(req))
            if model is not None:
                parts.insert(0, model.propose(req))
            b = parts[0]
            seen, cands = set(), []
            for c in (x for part in parts for x in part.candidates):
                t = getattr(c, "tactic", None)
                if t and t not in seen:
                    seen.add(t)
                    cands.append(c)
            return replace(b, candidates=tuple(cands))

        def kcheck(stmt: str, proof: str, opens: list[str]) -> dict[str, Any]:
            o = (
                call("check", {"statement": stmt, "proof": proof, "heartbeats": 4000000, "opens": opens}).get("outcome")
                or {}
            )
            return {"tag": o.get("tag"), "detail": str(o.get("detail", ""))[:300]}

        def search_fn(stmt: str, opens: list[str], start: tuple[str, ...]) -> Any:
            def step_many(s: str, prefixes: list[list[str]]) -> list[dict[str, Any]]:
                reps = pool.map(
                    "tactic.step",
                    [{"statement": s, "tactics": p, "heartbeats": 400000, "opens": opens} for p in prefixes],
                )
                return [r.result.get("outcome", {"tag": "InternalFailure"}) for r in reps]

            def chk(s: str, proof: str) -> dict[str, Any]:
                return call("check", {"statement": s, "proof": proof, "heartbeats": 800000, "opens": opens}).get(
                    "outcome", {"tag": "InternalFailure"}
                )

            return search(
                stmt,
                Engine(propose, step_many, chk),
                Budget(expansions=expansions, kernel_calls=kernel_calls, seconds=seconds, width=8),
                start=start,
            )

        def step_fn(stmt: str, prefixes: list[list[str]], opens: list[str]) -> list[dict[str, Any]]:
            reps = pool.map(
                "tactic.step",
                [{"statement": stmt, "tactics": p, "heartbeats": 400000, "opens": opens} for p in prefixes],
            )
            return [r.result.get("outcome", {"tag": "InternalFailure"}) for r in reps]

        info["step_fn"] = step_fn
        info["propose"] = propose
        info["pool"] = pool
        try:
            yield kcheck, search_fn, info
        finally:
            if server is not None:
                server.stop()
    finally:
        if owned:
            pool.stop()


__all__ = ["session"]
