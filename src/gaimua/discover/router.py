"""The router of TNRA on the world-atlas catalogue (D57; `work/m5/FUSION-DESIGN.md` §10.7).

Layer ① — **which chain**. The instantiated catalogue is an AND-OR hypergraph: a node is a property of a world, a
hyperedge an edge instance (its premises are the AND), several edges may conclude one node (the OR), and the leaves
are literature nodes, kernel receipts, side conditions the solver closes, and wishes. The cost of a derivation is
*superior* in Knuth's sense — the status of the closure is the worst of its parts (E < E-conditional < C < Q <
conjecture < wish), the length and the side cost add up — so the cheapest derivations come out of a label-setting
search in order (Knuth 1977, generalized Dijkstra), here with the admissible and consistent outside estimate "edges to
the goal" (A* on hypergraphs, Klein–Manning 2003; Felzenszwalb–McAllester 2007). Every derivation popped is final;
the k best come out in order (no per-node cap, so the order is exact also when acyclicity rules derivations out).

* goal-directed instantiation: only the nodes backward reachable from the goal are expanded (magic sets);
* L6 gate on every edge; a refused edge is recorded and is not an incoming edge;
* **lazy side conditions**: a node the solver may close gets an optimistic leaf; it is solved only when it is popped
  (the solver's answer is memoized; a failure removes the leaf), so the solver works only on the optimal frontier;
* **wishes** (L5): a dead end — no fact, no admissible incoming edge, no solver — gets a virtual leaf priced by the
  edge kind it lacks; the cheapest derivation that uses wishes names the cheapest set of missing edges;
* the Pareto front of the chains found on (status, length, side cost) is reported beside the order.

The router decides nothing: every chain is assembled into a Lean term and checked by the kernel (`prove`); a rejected
chain is passed over for the next one, the kernel judgments are memoized, and the record says what was tried.
Same catalogue version, same goal, same ledger → same result.
"""

from __future__ import annotations

import hashlib
import heapq
import itertools
from collections.abc import Callable
from dataclasses import dataclass, field
from typing import Any

from gaimua.discover import atlas as A

ORDER = ("E", "E-conditional", "L-ext", "C", "Q", "conjecture", "wish")
RANK = {s: i for i, s in enumerate(ORDER)}
WISH_PRICE = {"iso": 4.0, "dom": 3.0}
Node = tuple[str, str]
Cost = tuple[int, float]


def fact_status(f: A.Fact) -> str:
    st = f.source.rsplit("[", 1)[-1].rstrip("]") if "[" in f.source else "E"
    return st if st in RANK else "E"


@dataclass(frozen=True, slots=True)
class Leaf:
    kind: str  # "fact" | "solve" | "solved" | "wish"
    node: Node
    status: str
    cost: float
    fact: A.Fact | None = None
    term: str = ""
    needed: str = ""
    toward: tuple[str, ...] = ()


@dataclass(frozen=True, slots=True)
class Deriv:
    node: Node
    rank: int
    length: float
    side: float
    edge: A.Edge | None
    leaf: Leaf | None
    kids: tuple[Deriv, ...]
    nodes: frozenset[Node]
    sig: str

    @property
    def cost(self) -> Cost:
        return (self.rank, self.length + self.side)

    @property
    def status(self) -> str:
        return ORDER[self.rank]


def _sig(*parts: str) -> str:
    return hashlib.sha1("\u0000".join(parts).encode()).hexdigest()  # noqa: S324


def leaf_deriv(lf: Leaf) -> Deriv:
    src = lf.fact.source if lf.fact else lf.term
    return Deriv(
        lf.node, RANK[lf.status], 0.0, lf.cost, None, lf, (), frozenset({lf.node}), _sig("leaf", lf.kind, *lf.node, src)
    )


def edge_deriv(e: A.Edge, kids: tuple[Deriv, ...], status: str, side: float) -> Deriv:
    nodes = frozenset({e.conclusion}).union(*[k.nodes for k in kids])
    return Deriv(
        e.conclusion,
        max([RANK[status]] + [k.rank for k in kids]),
        1.0 + sum(k.length for k in kids),
        side + sum(k.side for k in kids),
        e,
        None,
        kids,
        nodes,
        _sig("edge", e.kind, e.template, e.evidence, *e.conclusion, *[k.sig for k in kids]),
    )


def leaves_of(d: Deriv) -> list[Leaf]:
    if d.leaf is not None:
        return [d.leaf]
    return [lf for k in d.kids for lf in leaves_of(k)]


def edges_of(d: Deriv) -> list[A.Edge]:
    if d.edge is None:
        return []
    return [d.edge] + [e for k in d.kids for e in edges_of(k)]


def to_chain(d: Deriv) -> A.Chain:
    """The chain of a derivation, in the form `atlas.assemble` reads."""

    def term(x: Deriv) -> str:
        if x.leaf is not None:
            lf = x.leaf
            if lf.kind == "fact" and lf.fact is not None:
                return lf.fact.hyp
            if lf.kind == "solved":
                return f"({lf.term})"
            return f"?wish[{lf.needed}:{lf.node[0]}@{lf.node[1]}]"
        assert x.edge is not None
        return x.edge.template.format(*[term(k) for k in x.kids])

    def binders(x: Deriv) -> list[str]:
        if x.leaf is not None:
            # a literature node may carry its context: binders separated by "‖"
            fb = x.leaf.fact.binder if x.leaf.fact is not None else ""
            return [b.strip() for b in fb.split("‖") if b.strip()]
        assert x.edge is not None
        return list(x.edge.binders) + [b for k in x.kids for b in binders(k)]

    hyps = [lf.fact for lf in leaves_of(d) if lf.fact is not None]
    return A.Chain(d.node, term(d), binders(d), hyps, edges_of(d))


@dataclass(slots=True)
class Plan:
    goal: Node
    derivs: list[Deriv]
    refused: list[dict[str, str]]
    pops: int
    solver_calls: int
    relevant: int

    @property
    def real(self) -> list[Deriv]:
        return [d for d in self.derivs if d.rank < RANK["wish"]]

    @property
    def wished(self) -> list[Deriv]:
        return [d for d in self.derivs if d.rank == RANK["wish"]]

    def pareto(self) -> list[int]:
        pts = [(d.rank, d.length, d.side) for d in self.real]
        return [
            i
            for i, p in enumerate(pts)
            if not any(q != p and all(a <= b for a, b in zip(q, p, strict=True)) for q in pts)
        ]

    def gap_sets(self) -> list[list[dict[str, Any]]]:
        """Every cheapest set of missing edges (the wished derivations of minimal cost), not only the first: ties are
        alternatives of equal price, each a candidate for TNCA or the conjecture pipeline (U3, 2026-11-24)."""
        if self.real or not self.wished:
            return []
        best = self.wished[0].cost
        out: list[list[dict[str, Any]]] = []
        for d in self.wished:
            if d.cost != best:
                break
            gs = sorted(
                (
                    {"prop": lf.node[0], "world": lf.node[1], "needed_kind": lf.needed, "toward": list(lf.toward)}
                    for lf in leaves_of(d)
                    if lf.kind == "wish"
                ),
                key=lambda g: (g["prop"], g["world"]),
            )
            if gs not in out:
                out.append(gs)
        return out

    def gaps(self) -> list[dict[str, Any]]:
        """The missing edges of the cheapest derivation with wishes (when no real chain exists)."""
        if self.real or not self.wished:
            return []
        return [
            {"prop": lf.node[0], "world": lf.node[1], "needed_kind": lf.needed, "toward": list(lf.toward)}
            for lf in leaves_of(self.wished[0])
            if lf.kind == "wish"
        ]


@dataclass(slots=True)
class Router:
    """Layer ① over one atlas. `edge_status`/`edge_side` map an edge's evidence (its catalogue id) to the status of its
    inputs and its side cost; `solvable(node)` gives the Lean statement the solver may close, `solver(stmt)` returns
    `(proof term, cost ≥ 1)` or None; `schemas` lists `(conclusion property, edge kind, premise worlds)` of edge schemas
    not instantiated on a world, for the direction of a wish."""

    at: A.Atlas
    edge_status: dict[str, str] = field(default_factory=dict[str, str])
    edge_side: dict[str, float] = field(default_factory=dict[str, float])
    solvable: Callable[[Node], str | None] | None = None
    solver: Callable[[str], tuple[str, float] | None] | None = None
    schemas: list[tuple[str, str, tuple[str, ...]]] = field(default_factory=list[tuple[str, str, tuple[str, ...]]])
    wishes: bool = True
    excluded: set[tuple[str, str]] = field(default_factory=set[tuple[str, str]])  # (property, world) known false
    max_pops: int = 200000
    memo: dict[str, tuple[str, float] | None] = field(default_factory=dict[str, tuple[str, float] | None])
    solver_calls: int = 0

    def relevant(self, goal: Node) -> tuple[dict[Node, int], dict[Node, list[A.Edge]], list[dict[str, str]]]:
        depth = {goal: 0}
        inc: dict[Node, list[A.Edge]] = {}
        refused: list[dict[str, str]] = []
        frontier = [goal]
        while frontier:
            nxt = []
            for n in frontier:
                inc[n] = []
                for e in self.at.edges:
                    if e.conclusion != n:
                        continue
                    if not A.gate(e, n[0]):
                        refused.append(
                            {
                                "edge": e.kind,
                                "property": n[0],
                                "world": n[1],
                                "reason": f"L6: a {A.LOGIC.get(n[0])} property is not carried by an edge of kind {e.kind}",
                            }
                        )
                        continue
                    inc[n].append(e)
                    for p in e.premises:
                        if p not in depth:
                            depth[p] = depth[n] + 1
                            nxt.append(p)
            frontier = nxt
        return depth, inc, refused

    def _leaves(self, n: Node, inc: list[A.Edge]) -> list[Leaf]:
        facts = [f for f in self.at.facts if (f.prop, f.world) == n]
        out = [Leaf("fact", n, fact_status(f), 0.0, f) for f in facts]
        stmt = self.solvable(n) if self.solvable is not None else None
        if stmt is not None and self.solver is not None:
            if stmt not in self.memo:
                out.append(Leaf("solve", n, "E", 1.0, term=stmt))  # optimistic: solved only when popped
            elif self.memo[stmt] is not None:
                res = self.memo[stmt]
                assert res is not None
                out.append(Leaf("solved", n, "E", max(1.0, res[1]), term=res[0]))
        if not out and not inc and self.wishes and n not in self.excluded:
            out.append(self._wish(n))
        return out

    def _wish(self, n: Node) -> Leaf:
        needed = "iso" if A.LOGIC.get(n[0], "forall") == "forall" else "dom"
        toward = tuple(sorted({w for c, _, ws in self.schemas if c == n[0] for w in ws if w != n[1]}))
        return Leaf("wish", n, "wish", WISH_PRICE.get(needed, 4.0), needed=needed, toward=toward)

    def _solve(self, stmt: str) -> tuple[str, float] | None:
        if stmt not in self.memo:
            assert self.solver is not None
            self.solver_calls += 1
            self.memo[stmt] = self.solver(stmt)
        return self.memo[stmt]

    def plan(self, goal: Node, k: int = 4) -> Plan:
        depth, inc, refused = self.relevant(goal)
        users: dict[Node, list[A.Edge]] = {}
        for es in inc.values():
            for e in es:
                for p in set(e.premises):
                    users.setdefault(p, []).append(e)
        heap: list[tuple[Cost, int, Deriv]] = []
        tie = itertools.count()
        seen: set[str] = set()

        def push(d: Deriv) -> None:
            if d.sig in seen:
                return
            seen.add(d.sig)
            heapq.heappush(heap, ((d.rank, d.length + d.side + depth[d.node]), next(tie), d))

        for n in depth:
            for lf in self._leaves(n, inc.get(n, [])):
                push(leaf_deriv(lf))
        final: dict[Node, list[Deriv]] = {}
        out: list[Deriv] = []
        pops = 0
        while heap and len(out) < k and pops < self.max_pops:
            _, _, d = heapq.heappop(heap)
            pops += 1
            if d.leaf is not None and d.leaf.kind == "solve":
                res = self._solve(d.leaf.term)
                if res is not None:
                    push(leaf_deriv(Leaf("solved", d.node, "E", max(1.0, res[1]), term=res[0])))
                elif (
                    not inc.get(d.node)
                    and self.wishes
                    and d.node not in self.excluded
                    and not any((f.prop, f.world) == d.node for f in self.at.facts)
                ):
                    push(leaf_deriv(self._wish(d.node)))  # an unsolved side condition is a gap
                continue
            final.setdefault(d.node, []).append(d)
            if d.node == goal:
                out.append(d)
                continue
            for e in users.get(d.node, []):
                st = self.edge_status.get(e.evidence, "E")
                side = self.edge_side.get(e.evidence, 0.0)
                for i, p in enumerate(e.premises):
                    if p != d.node:
                        continue
                    pools = [[d] if j == i else final.get(q, []) for j, q in enumerate(e.premises)]
                    for combo in itertools.product(*pools):
                        if any(e.conclusion in c.nodes for c in combo):
                            continue
                        push(edge_deriv(e, tuple(combo), st, side))
        return Plan(goal, out, refused, pops, self.solver_calls, len(depth))

    def route(self, goal: Node, k: int = 4) -> A.Chain | A.Residual:
        """The best chain, or the residual of the cheapest derivation with wishes (compatible with `atlas.route`)."""
        pl = self.plan(goal, k)
        if pl.real:
            ch = to_chain(pl.real[0])
            ch.refused = pl.refused
            ch.alternatives = [(d.status, [e.kind for e in edges_of(d)]) for d in pl.real[1:]]
            return ch
        gaps = pl.gaps()
        if gaps:
            g = gaps[-1]
            return A.Residual(g["prop"], g["world"], g["needed_kind"], g["toward"], pl.refused)
        return A.route(self.at, goal)

    def prove(
        self, goal: Node, goal_lean: str, check: Callable[[str, str], dict[str, Any]], k: int = 8
    ) -> dict[str, Any]:
        """Check the chains in order until the kernel accepts one; the rejected ones are recorded."""
        pl = self.plan(goal, k)
        tried: list[dict[str, Any]] = []
        for i, d in enumerate(pl.real):
            ch = to_chain(d)
            stmt, proof = A.assemble(ch, goal_lean)
            v = check(stmt, proof)
            tried.append(
                {
                    "rank": i,
                    "status": d.status,
                    "chain": [e.kind for e in ch.edges],
                    "tag": v.get("tag"),
                    "detail": str(v.get("detail", ""))[:300],
                }
            )
            if v.get("tag") == "Success":
                return {
                    "ok": True,
                    "index": i,
                    "deriv": d,
                    "chain": ch,
                    "statement": stmt,
                    "proof": proof,
                    "kernel": v,
                    "tried": tried,
                    "plan": pl,
                }
        return {"ok": False, "tried": tried, "plan": pl, "gaps": pl.gaps()}


def macro_edge(d: Deriv, types: dict[str, str], edge_status: dict[str, str] | None = None) -> dict[str, Any]:
    """Explanation-based generalization (GMLS): a checked chain as one composite edge schema of a proposed pack. The
    leaves become the premises (on the world types of their worlds), the chain's term with the leaves abstracted is the
    template; the edge carries a logic class only if every component edge does (L6)."""
    lfs = [lf for lf in leaves_of(d) if lf.kind in ("fact", "solved")]
    idx = {id(lf): i for i, lf in enumerate(lfs)}

    def term(x: Deriv) -> str:
        if x.leaf is not None:
            return "{" + str(idx[id(x.leaf)]) + "}"
        assert x.edge is not None
        return x.edge.template.format(*[term(k) for k in x.kids])

    def binders(x: Deriv) -> list[str]:
        if x.leaf is not None:
            return []
        assert x.edge is not None
        return list(x.edge.binders) + [b for k in x.kids for b in binders(k)]

    bs: list[str] = []
    for b in binders(d):
        if b not in bs:
            bs.append(b)
    es = edges_of(d)
    carries = set.intersection(*[A.CARRIES.get(e.kind, set()) for e in es]) if es else set()
    goal_world = d.node[1]
    return {
        "kind": "edge",
        "edge_kind": "macro",
        "layer": "GMLS",
        "carries": sorted(carries),
        "target_types": [types[goal_world]],
        "conclusion": d.node[0],
        "premises": [
            {"prop": lf.node[0], "world": "self" if lf.node[1] == goal_world else types[lf.node[1]]} for lf in lfs
        ],
        "routable": True,
        "template": term(d),
        "binders": bs,
        "status_of_inputs": ORDER[max([0] + [RANK.get((edge_status or {}).get(e.evidence, "E"), 0) for e in es])],
        "components": [e.evidence for e in es],
        "provenance": "EBL of a kernel-checked chain (GMLS)",
    }
