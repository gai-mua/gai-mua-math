"""The world atlas, scheduled by TRE (D55; `work/m5/FUSION-DESIGN.md` §2, §9).

The five reasoning actions, at their places:

* **b — find a chain** (TNRA world routing, §45.2): backward search from the target property of a world over typed edge
  instances; every edge passes the **L6 gate** (`gate`): an edge of kind `dom` (a dominating correspondence) carries only
  existential properties (B), an edge of kind `iso` (an isometric bridge) or `glue` (L4) carries universal ones as well
  (positivity). A found chain is assembled into one Lean term from the edge library
  `GaiMua.Research.StandardConjectures.Atlas` and checked by the kernel (`check`).
* **c — certify the missing edge** (L5): when no chain exists, the residual names the property, the world, and the edge
  kind that would close it, against the worlds where the property is known (`Residual`).
* **triage** (TRE, Chapter 55's causal firewall): a missing edge with a candidate partner world is a world pressure for
  TNCA; one with no admissible edge kind is mathematical expressivity pressure, which authorises a question (`triage`).
* **a — build the atlas** (TNCA): a synthesis request for a partner world, decided by L3 (`bridge.decide`, the local
  invariants), submitted for admission, never self-admitted (`synthesize`).
* **d — propose a conjecture** (Chapters 75–79): the question opened by an expressivity pressure, with its falsifier and
  its value toward the summit (`conjecture`).
* **e — forge and prove**: the chain's Lean term is the proof; a new edge kind enters the library only through the
  forge (GMLS) and an admission, recorded as an invention.

Worlds and edges are a frozen version per round: nothing here changes a world during routing (§43.2).
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any

NS = "GaiMua.Research.StandardConjectures.Atlas"

# L6: the logic class of each property
LOGIC = {"HR2": "forall", "TBlockPos": "forall", "TTPos": "forall", "B": "exists"}
# which logic classes an edge kind carries
CARRIES = {"glue": {"forall", "exists"}, "iso": {"forall", "exists"}, "dom": {"exists"}, "product": {"exists"}}


@dataclass(frozen=True, slots=True)
class Fact:
    """A property of a world, known by a literature node or a kernel receipt."""

    prop: str
    world: str
    source: str  # "lit:<key>" or "kernel:<receipt>"
    hyp: str  # the Lean name of the hypothesis that stands for it in the assembled theorem
    binder: str = ""  # its binder in the assembled theorem


@dataclass(frozen=True, slots=True)
class Edge:
    """A typed edge instance: `premises (props on worlds) ⊢ conclusion (prop on world)`, with its Lean template."""

    kind: str
    layer: str
    conclusion: tuple[str, str]
    premises: tuple[tuple[str, str], ...]
    template: str  # Lean term with {0}, {1}, … for the premises' terms
    binders: tuple[str, ...] = ()  # Lean binders this edge's data contributes to the theorem statement
    evidence: str = ""


@dataclass(slots=True)
class Atlas:
    version: str
    worlds: dict[str, dict[str, Any]] = field(default_factory=dict[str, dict[str, Any]])
    edges: list[Edge] = field(default_factory=list[Edge])
    facts: list[Fact] = field(default_factory=list[Fact])


def gate(edge: Edge, prop: str) -> bool:
    """L6: may `edge` carry `prop`?"""
    return LOGIC.get(prop, "forall") in CARRIES.get(edge.kind, set())


@dataclass(slots=True)
class Chain:
    goal: tuple[str, str]
    term: str
    binders: list[str]
    hyps: list[Fact]
    edges: list[Edge]
    refused: list[dict[str, str]] = field(default_factory=list[dict[str, str]])
    alternatives: list[Any] = field(default_factory=list[Any])


@dataclass(slots=True)
class Residual:
    """L5: the certified missing edge."""

    prop: str
    world: str
    needed_kind: str
    toward: list[str]
    refused: list[dict[str, str]]


def route(at: Atlas, goal: tuple[str, str], depth: int = 6) -> Chain | Residual:
    """TNRA: a chain for `goal`, or the residual."""
    refused: list[dict[str, str]] = []

    def go(g: tuple[str, str], d: int, seen: frozenset[tuple[str, str]]) -> Chain | None:
        for f in at.facts:
            if (f.prop, f.world) == g:
                return Chain(g, f.hyp, [f.binder] if f.binder else [], [f], [])
        if d == 0 or g in seen:
            return None
        for e in at.edges:
            if e.conclusion != g:
                continue
            if not gate(e, g[0]):
                refused.append(
                    {
                        "edge": e.kind,
                        "property": g[0],
                        "world": g[1],
                        "reason": f"L6: a {LOGIC.get(g[0])} property is not carried by an edge of kind {e.kind}",
                    }
                )
                continue
            subs = [go(p, d - 1, seen | {g}) for p in e.premises]
            if all(s is not None for s in subs):
                ss = [s for s in subs if s is not None]
                term = e.template.format(*[s.term for s in ss])
                return Chain(
                    g,
                    term,
                    list(e.binders) + [b for s in ss for b in s.binders],
                    [h for s in ss for h in s.hyps],
                    [e] + [x for s in ss for x in s.edges],
                )
        return None

    ch = go(goal, depth, frozenset())
    if ch is not None:
        ch.refused = refused
        return ch
    # the residual: the deepest universal premise with no chain, against the worlds where that property is known
    known = {f.prop: [] for f in at.facts}
    for f in at.facts:
        known[f.prop].append(f.world)
    prop, world = goal
    for e in at.edges:
        if e.conclusion == goal:
            for p in e.premises:
                if go(p, depth - 1, frozenset({goal})) is None:
                    prop, world = p
    needed = "iso" if LOGIC.get(prop) == "forall" else "dom"
    toward = sorted({w for pr, ws in known.items() for w in ws if pr in ("TTPos",) or pr == prop})
    return Residual(prop, world, needed, toward, refused)


def assemble(ch: Chain, goal_lean: str) -> tuple[str, str]:
    """The Lean statement and proof of a chain: the binders of every edge and literature node, then the goal."""
    seen: list[str] = []
    for b in ch.binders:
        if b not in seen:
            seen.append(b)
    if not seen:  # a closed chain on a concrete world: no binder to introduce
        return goal_lean, "by exact " + ch.term
    stmt = "∀ " + " ".join(seen) + ", " + goal_lean
    names: list[str] = []
    for b in seen:
        if b.startswith("["):
            names.append("_")
        else:
            inner = b[1 : b.index(":")].strip()
            names.extend(inner.split())
    proof = "by intro " + " ".join(names) + "; exact " + ch.term
    return stmt, proof


def triage(r: Residual) -> dict[str, Any]:
    """TRE, Chapter 55: classify the residual."""
    if r.toward:
        return {
            "class": "world pressure",
            "to": "TNCA",
            "request": {
                "predecessors": [r.world],
                "pressures": [f"missing {r.needed_kind} edge for {r.prop}"],
                "partner_worlds": r.toward,
                "prohibited_conclusions": ["no statement about varieties beyond the declared world"],
            },
        }
    return {
        "class": "mathematical expressivity pressure",
        "to": "Chapters 75–79",
        "reading": "authorizes a question, not an answer",
    }


def synthesize(request: dict[str, Any], lattice: tuple[int, ...] | None, char0: bool) -> dict[str, Any]:
    """TNCA: a candidate partner world. In characteristic 0 its existence is decided by L3 (`bridge.decide`); in
    characteristic p the request needs a lift edge, recorded as a role gap. Never admits."""
    from gaimua.discover import bridge  # noqa: PLC0415

    out: dict[str, Any] = {
        "request": request,
        "admitted": False,
        "admission": "submitted to the kernel's world judgments",
    }
    if char0 and lattice is not None:
        dec = bridge.decide(lattice)
        out["L3"] = {"exists": dec.exists, "W": list(dec.W), "reason": dec.reason, "obstruction": dec.obstruction}
    if not char0:
        out["role_gap"] = {
            "edge": "lift",
            "from": request["predecessors"][0],
            "needed": "a lifting to characteristic 0 "
            "that keeps the algebraic classes of the transcendental block, with a K3 bridge on the lift",
        }
    return out


def conjecture(r: Residual, syn: dict[str, Any]) -> dict[str, Any]:
    """Chapters 75–79: the question opened by the residual, with its falsifier and value."""
    gap = syn.get("role_gap")
    if gap is None:
        return {}
    return {
        "id": "C-LIFT-K3n",
        "statement": "every fourfold of K3^[2] type over F̄_p of finite height has a lifting to characteristic 0 whose "
        "algebraic classes of Sym² T restrict from the lift and whose transcendental lattice embeds in "
        "the rational K3 lattice (a K3 bridge on the lift)",
        "falsifier": "a K3^[2]-type fourfold over F̄_p whose Tate classes in Sym² T(X) do not lift to any lift with a "
        "K3 bridge; in characteristic 0 a transcendental lattice of rank 22 has no K3 bridge "
        "(L3 signature obstruction), so the lift must have ρ ≥ 2",
        "value": "with it, edge_iso and edge_glue give HR2 for the whole K3^[2] deformation class over F̄_p",
        "status": "open (checked range: no CM lifting theorem for K3^[n]-type varieties)",
    }
