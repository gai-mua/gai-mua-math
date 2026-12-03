"""Side conditions and budgets of the router (D57; `work/m5/FUSION-DESIGN.md` §10.7, layers ② and ③).

Layer ② — **closing a side condition** (a premise of an edge on a concrete world, a role of a skeleton) without the
session model, cheapest first:

1. the kernel portfolio: whole tactic proofs through `check` (`decide`, `rfl`, `simp`, `norm_num`, …, also after
   `intro`), in the order layer ③ gives;
2. premise retrieval: the kernel's `index.premises` for the statement, applied with `exact`;
3. a tree search over tactic states (`tactic.step`) with the PUCT selection rule of HyperTree Proof Search (Lample
   et al. 2022): priors from the proposers' scores (the symbolic portfolio, the premise proposer, and the local
   model BFS-Prover when it is served), the value of a state `1/(1 + open goals)`, visit counts backed up along the
   path. Lean's goal list carries the AND of a state; a candidate counts only when `check` accepts it.

Layer ③ — **the budget**: Thompson sampling over the usage ledger (`work/m5/catalogue/usage.jsonl`), each tactic and
each catalogue entry an arm with a Beta(successes + 1, failures + 1) posterior, seeded by the catalogue digest and the
statement so that a run is reproducible. Every attempt is written back to the ledger.

Nothing here judges: the kernel's `check` is the only acceptance.
"""

from __future__ import annotations

import hashlib
import json
import math
import random
import time
from collections.abc import Callable
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from gaimua.proposers.protocol import ProposalRequest, Tactic, sha256_text

Call = Callable[[str, dict[str, Any]], dict[str, Any]]

PORTFOLIO = (
    "rfl",
    "decide",
    "simp",
    "norm_num",
    "omega",
    "ring",
    "linarith",
    "positivity",
    "simp_all",
    "aesop",
    "intro x; rfl",
    "intro x y; rfl",
    "intro x; simp",
    "intro x y; simp",
    "intros; simp",
    "intros; rfl",
    "constructor <;> simp",
    "exact ⟨by simp, by simp⟩",
)


@dataclass(slots=True)
class Ledger:
    """The usage ledger as bandit arms."""

    path: Path
    counts: dict[str, list[int]] = field(default_factory=dict[str, list[int]])

    def __post_init__(self) -> None:
        if self.path.exists():
            for line in self.path.read_bytes().decode("utf-8").splitlines():
                if not line.strip():
                    continue
                r = json.loads(line)
                ok = r.get("outcome") == "Success"
                for e in r.get("entries", []):
                    c = self.counts.setdefault(e, [0, 0])
                    c[0 if ok else 1] += 1

    def order(self, arms: list[str], seed: str) -> list[str]:
        """Thompson sampling: the arms by a draw from their posteriors (reproducible for a seed)."""
        rng = random.Random(int(hashlib.sha256(seed.encode()).hexdigest()[:16], 16))
        draws = []
        for i, a in enumerate(arms):
            s, f = self.counts.get(a, [0, 0])
            draws.append((-rng.betavariate(s + 1, f + 1), i, a))
        return [a for _, _, a in sorted(draws)]

    def record(self, entries: list[str], outcome: str, run: str) -> None:
        for e in entries:
            c = self.counts.setdefault(e, [0, 0])
            c[0 if outcome == "Success" else 1] += 1
        self.path.parent.mkdir(parents=True, exist_ok=True)
        with self.path.open("ab") as f:
            f.write(
                (json.dumps({"run": run, "entries": entries, "outcome": outcome}, ensure_ascii=False) + "\n").encode(
                    "utf-8"
                )
            )


@dataclass(slots=True)
class PNode:
    prefix: list[str]
    goals: tuple[str, ...]
    cands: list[tuple[str, float]] | None = None
    kids: dict[str, PNode | None] = field(default_factory=dict[str, "PNode | None"])
    n: int = 0
    w: float = 0.0


@dataclass(slots=True)
class SideSolver:
    """Layer ②, budgeted by layer ③. `proposers` are callables `ProposalRequest → ProposalRecord` (the local model
    among them when served)."""

    call: Call
    ledger: Ledger
    seed: str
    proposers: list[Any] = field(default_factory=list[Any])
    heartbeats: int = 400000
    expansions: int = 24
    c_puct: float = 1.5
    log: list[dict[str, Any]] = field(default_factory=list[dict[str, Any]])
    run: str = ""

    def check(self, stmt: str, proof: str) -> bool:
        out = (
            self.call("check", {"statement": stmt, "proof": proof, "heartbeats": self.heartbeats}).get("outcome") or {}
        )
        return out.get("tag") == "Success"

    def __call__(self, stmt: str) -> tuple[str, float] | None:
        t0 = time.monotonic()
        # 1. the portfolio, in the bandit's order
        for t in self.ledger.order([f"tactic:{t}" for t in PORTFOLIO], self.seed + stmt):
            tac = t.removeprefix("tactic:")
            ok = self.check(stmt, f"by {tac}")
            self.ledger.record([t], "Success" if ok else "Failure", self.run)
            if ok:
                self.log.append(
                    {
                        "statement": stmt,
                        "tier": "portfolio",
                        "proof": f"by {tac}",
                        "seconds": round(time.monotonic() - t0, 2),
                    }
                )
                return f"by {tac}", 1.0
        # 2. premise retrieval
        rep = self.call("index.premises", {"statement": stmt, "k": 8})
        names = [str(p["name"]) for p in (((rep.get("outcome") or {}).get("value") or {}).get("premises") or [])]
        for nm in names:
            for proof in (nm, f"by intros; exact {nm}"):
                if self.check(stmt, proof):
                    self.ledger.record([f"premise:{nm}"], "Success", self.run)
                    self.log.append(
                        {
                            "statement": stmt,
                            "tier": "premise",
                            "proof": proof,
                            "seconds": round(time.monotonic() - t0, 2),
                        }
                    )
                    return proof, 1.5
        # 3. PUCT tree search over tactic states
        res = self.puct(stmt)
        self.log.append(
            {
                "statement": stmt,
                "tier": "puct" if res else "unsolved",
                "proof": res[0] if res else "",
                "seconds": round(time.monotonic() - t0, 2),
            }
        )
        return res

    def _step(self, stmt: str, prefix: list[str]) -> dict[str, Any]:
        r = self.call("tactic.step", {"statement": stmt, "tactics": prefix or ["skip"], "heartbeats": self.heartbeats})
        return r.get("outcome") or {}

    def _cands(self, stmt: str, node: PNode) -> list[tuple[str, float]]:
        task = sha256_text(stmt)
        scored: dict[str, float] = {}
        for prop in self.proposers:
            rec = prop(ProposalRequest(task, stmt, node.goals, tuple(node.prefix), n=8))
            for c in rec.candidates:
                if isinstance(c, Tactic):
                    scored[c.tactic] = max(scored.get(c.tactic, -1e9), c.score)
        if not scored:
            return []
        m = max(scored.values())
        z = sum(math.exp(v - m) for v in scored.values())
        return sorted(((t, math.exp(v - m) / z) for t, v in scored.items()), key=lambda x: -x[1])[:12]

    def puct(self, stmt: str) -> tuple[str, float] | None:
        r = self._step(stmt, [])
        v = r.get("value") or {}
        if r.get("tag") != "Success" or v.get("step") != "Goals":
            return None
        root = PNode([], tuple(str(g) for g in v.get("goals") or []))
        for it in range(self.expansions):
            path = [root]
            node = root
            while True:
                if node.cands is None:
                    node.cands = self._cands(stmt, node)
                open_ = [(t, p) for t, p in node.cands if node.kids.get(t, 0) is not None]
                if not open_:
                    val = 0.0
                    break
                sq = math.sqrt(node.n + 1)

                def score(tp: tuple[str, float]) -> float:
                    ch = node.kids.get(tp[0])  # noqa: B023
                    q = ch.w / ch.n if isinstance(ch, PNode) and ch.n else 0.0
                    return q + self.c_puct * tp[1] * sq / (1 + (ch.n if isinstance(ch, PNode) else 0))  # noqa: B023

                t, _ = max(open_, key=score)
                if t in node.kids:
                    nxt = node.kids[t]
                    assert nxt is not None
                    node = nxt
                    path.append(node)
                    continue
                prefix = [*node.prefix, t]
                rr = self._step(stmt, prefix)
                vv = rr.get("value") or {}
                kind = str(vv.get("step")) if rr.get("tag") == "Success" else str(rr.get("tag"))
                if kind == "NoGoals":
                    proof = "by\n" + "\n".join("  " + x for x in prefix)
                    if self.check(stmt, proof):
                        self.ledger.record([f"tactic:{x}" for x in prefix], "Success", self.run)
                        return proof, 2.0 + 0.1 * it
                    node.kids[t] = None
                    val = 0.0
                elif kind == "Goals":
                    ch = PNode(prefix, tuple(str(g) for g in vv.get("goals") or []))
                    node.kids[t] = ch
                    path.append(ch)
                    val = 1.0 / (1 + len(ch.goals))
                else:
                    node.kids[t] = None
                    val = 0.0
                break
            for x in path:
                x.n += 1
                x.w += val
        return None
