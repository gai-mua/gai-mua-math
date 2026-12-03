"""Refinement by obstruction and conjecture synthesis (D58; `work/m5/FUSION-DESIGN.md` §10.8, U1–U3).

**U1 — split the type along a cover (L3, TNCA).** When the router's cheapest derivation with wishes names a missing
property `P` on a world of type `T`, the catalogue is searched for the places where `P` *is* supplied: literature nodes
and routable edges concluding `P` on a world type `T'` that is not an ancestor of `T`. Each gives a refinement of `T`:
the sub-site `T ∧ T'` (a new world type with `is_a [T, T']`), on which the goal is routed again, and its complement
`T ∖ T'` (`is_a [T]`), on which `P` stays missing. The no-go entries of the pack that supplies `P` are attached to the
complement: they certify that the stand-in which works on `T'` fails there. The two pieces cover `T`; the record says
on which piece the goal is closed, with which status, and what is left on the other.

**U2 — the conjecture of the complement (Chapters 75–79).** The missing property on `T ∖ T'` becomes a conjecture: a
literature entry of status `conjecture` on the complement type, with the binder shape of the entry that supplies `P` on
`T'`, its falsifier (a world of the complement where `P` fails; the attached no-go shows that the stand-in does not
decide it), its value (the goal on the complement, through the chain that used the wish), and a data decider when one
is registered for the refinement predicate (`DECIDERS`: exact computation on worlds created from data, ring R2).

**U3 — gaps named by property.** A gap carries the Lean definition of the missing property, the edge schemas and
literature nodes that conclude it elsewhere, and the sketch `P on T ⇐ ?` for GMLS.

The proposer writes proposed packs only; admission is the catalogue check (`tools/m5_catalogue.py`). For the trial
routing the proposed pack is added to the admitted ones and the record marks it as a trial; every chain is still
checked by the kernel.
"""

from __future__ import annotations

import random
from collections.abc import Callable
from dataclasses import dataclass, field
from fractions import Fraction
from typing import Any

from gaimua.discover import catalogue as C

Mat = list[list[Fraction]]


def _rank(rows: list[list[Fraction]]) -> int:
    m = [r[:] for r in rows]
    rank, cols = 0, len(m[0]) if m else 0
    for c in range(cols):
        piv = next((i for i in range(rank, len(m)) if m[i][c] != 0), None)
        if piv is None:
            continue
        m[rank], m[piv] = m[piv], m[rank]
        for i in range(len(m)):
            if i != rank and m[i][c] != 0:
                f = m[i][c] / m[rank][c]
                m[i] = [a - f * b for a, b in zip(m[i], m[rank], strict=True)]
        rank += 1
    return rank


def _apply(a: Mat, v: list[Fraction]) -> list[Fraction]:
    return [sum((a[i][j] * v[j] for j in range(len(v))), Fraction(0)) for i in range(len(a))]


def nonderogatory(pi: Mat, tries: int = 8, seed: int = 0) -> bool:
    """Exact: `π` has a cyclic vector (its minimal polynomial is its characteristic polynomial). A random integer vector
    is cyclic for a nonderogatory matrix outside a proper subvariety; a derogatory matrix has none."""
    n = len(pi)
    rng = random.Random(seed)
    for _ in range(tries):
        v = [Fraction(rng.randint(-9, 9)) for _ in range(n)]
        kry = [v]
        for _ in range(n - 1):
            kry.append(_apply(pi, kry[-1]))
        if _rank(kry) == n:
            return True
    return False


DECIDERS: dict[str, Callable[[Mat], bool]] = {"K3n-Fp-nonderog": nonderogatory}


def weil_block(a: int, b: int) -> Mat:
    return [[Fraction(a), Fraction(-b)], [Fraction(b), Fraction(a)]]


def block_diag(blocks: list[Mat]) -> Mat:
    n = sum(len(b) for b in blocks)
    m = [[Fraction(0)] * n for _ in range(n)]
    o = 0
    for b in blocks:
        for i in range(len(b)):
            for j in range(len(b)):
                m[o + i][o + j] = b[i][j]
        o += len(b)
    return m


def weil_frobenius_worlds(q: int, rank_t: int, count: int, seed: int) -> list[dict[str, Any]]:
    """Worlds created from data: Frobenius on a transcendental block of even rank as rotation-similitude blocks
    `[[a, −b], [b, a]]`, `a² + b² = q²`, `b ≠ 0` (Weil numbers `a ± i b` of absolute value `q`, none equal to `±q`),
    with repetitions allowed (the derogatory worlds)."""
    pairs = [(a, b) for a in range(-q, q + 1) for b in range(1, q + 1) if a * a + b * b == q * q]
    rng = random.Random(seed)
    out = []
    for i in range(count):
        blocks = [rng.choice(pairs) for _ in range(rank_t // 2)]
        out.append({"id": f"F{i}", "q": q, "blocks": blocks, "pi": block_diag([weil_block(a, b) for a, b in blocks])})
    return out


@dataclass(slots=True)
class Piece:
    type_id: str
    is_a: list[str]
    note: str
    supplied_by: str = ""
    route: dict[str, Any] = field(default_factory=dict[str, Any])
    nogo: list[str] = field(default_factory=list[str])
    conjecture: dict[str, Any] = field(default_factory=dict[str, Any])


def named_gap(packs: list[C.Pack], gap: dict[str, Any], wtype: str) -> dict[str, Any]:
    """U3: the gap with its property, where the property is supplied elsewhere, and the sketch for GMLS."""
    props = {e["id"]: e for _, e in C.active_entries(packs, "property")}
    p = gap["prop"]
    lits = [(pk.id, e) for pk, e in C.active_entries(packs, "literature") if e.get("conclusion") == p]
    edges = [(pk.id, e) for pk, e in C.active_entries(packs, "edge") if e.get("conclusion") == p and e.get("routable")]
    return {
        **gap,
        "world_type": wtype,
        "property_lean": props.get(p, {}).get("lean"),
        "logic": props.get(p, {}).get("logic"),
        "supplied_elsewhere": [
            {
                "by": f"{i}/{e['id']}",
                "kind": e["kind"],
                "on": e.get("world_types") or e.get("target_types"),
                "status": e.get("status_of_inputs"),
            }
            for i, e in lits + edges
        ],
        "sketch": f"{p} on {wtype} ⇐ ? (an edge schema concluding {p}, or a literature node on {wtype})",
    }


def split(
    packs: list[C.Pack],
    worlds: dict[str, Any],
    goal: tuple[str, str],
    goal_lean: str,
    check: Callable[[str, str], dict[str, Any]],
    literature: list[str] | None = None,
    pack_id: str = "refinements-l3",
) -> dict[str, Any]:
    """U1 + U2 for one goal: the cover of the goal world's type, the routing on each piece, the conjectures."""
    from gaimua.discover import router as RT  # noqa: PLC0415

    rt = C.router_for(packs, worlds, literature=literature)
    plan = rt.plan(goal)
    rec: dict[str, Any] = {"goal": list(goal), "closed": bool(plan.real)}
    if plan.real:
        rec["status"] = plan.real[0].status
        return rec
    w = goal[1]
    t = C._wtype(worlds[w])
    gaps = [named_gap(packs, g, C._wtype(worlds[g["world"]])) for g in plan.gaps()]
    rec["gaps"] = gaps
    anc = set(C.ancestors(packs, t))

    def consumer(d: Any, node: tuple[str, str]) -> tuple[str, str] | None:
        if d.edge is not None:
            for k in d.kids:
                if k.node == node:
                    return d.node
                c = consumer(k, node)
                if c is not None:
                    return c
        return None

    props = {e["id"]: e for _, e in C.active_entries(packs, "property")}
    pieces: list[Piece] = []
    entries: list[dict[str, Any]] = []
    for g in gaps:
        if g["world"] != w:
            continue
        # the gap and the nodes it feeds, up to the goal (on the same world): where is each supplied elsewhere?
        path = [(g["prop"], w)]
        while path[-1] != goal:
            up = consumer(plan.wished[0], path[-1])
            if up is None or up[1] != w:
                break
            path.append(up)
        comps: list[str] = []
        nogos: list[str] = []
        # the nodes on the path, and the premises (on the same world) of every applicable edge into them
        nodes = list(path)
        for node in path:
            for _, e in C.active_entries(packs, "edge"):
                if e.get("routable") and e.get("conclusion") == node[0] and set(e.get("target_types", [])) & anc:
                    for q in e.get("premises", []):
                        if q.get("world", "self") == "self" and (q["prop"], w) not in nodes:
                            nodes.append((q["prop"], w))
        for node in nodes:
            ng = g if node[0] == g["prop"] else named_gap(packs, {"prop": node[0], "world": w}, t)
            for sp in ng["supplied_elsewhere"]:
                for t2 in sp["on"] or []:
                    if t2 in anc or t2 in comps:
                        continue
                    anc2 = set(C.ancestors(packs, t2))
                    if t in anc2:
                        meet, isa = t2, [t2]
                    elif anc & anc2:
                        meet, isa = f"{t}∧{t2}", [t, t2]
                    else:
                        continue
                    pk = sp["by"].split("/")[0]
                    nogos += [f"{q.id}/{e['id']}" for q, e in C.active_entries(packs, "no-go") if q.id == pk]
                    src = next(e for q, e in C.active_entries(packs, sp["kind"]) if f"{q.id}/{e['id']}" == sp["by"])
                    pieces.append(Piece(meet, isa, f"{t} where {node[0]} is supplied by {sp['by']}", sp["by"]))
                    if meet != t2:
                        entries.append(
                            {
                                "id": meet,
                                "kind": "world-type",
                                "definition": src.get("lean", ""),
                                "note": pieces[-1].note,
                                "is_a": isa,
                            }
                        )
                    comps.append(t2)
        if not comps:
            continue
        comp = f"{t}∖(" + " ∪ ".join(comps) + ")"
        entries.append(
            {"id": comp, "kind": "world-type", "definition": "", "note": f"{t} outside every supplier", "is_a": [t]}
        )
        # the conjecture of the residual piece: at the gap, or one level up when a no-go shows the stand-in can fail
        target = path[1] if nogos and len(path) > 1 else path[0]
        src_binder = next(
            (e.get("binder", "") for q, e in C.active_entries(packs, "literature") if e.get("conclusion") == target[0]),
            "",
        )
        binder = src_binder or f"(hC : {props.get(target[0], {}).get('goal_template', '')})"
        hyp = binder[1 : binder.index(":")].strip() if binder.startswith("(") else "hC"
        cj = {
            "id": f"C-{target[0]}-{t}-residual",
            "kind": "literature",
            "conclusion": target[0],
            "world_types": [comp],
            "hyp": hyp,
            "binder": binder,
            "status_of_inputs": "conjecture",
            "source": f"engine conjecture (U2): {target[0]} holds on every world of type {t} outside "
            + ", ".join(comps),
            "falsifier": f"a world of type {comp} where {target[0]} fails"
            + (f"; the stand-ins fail there ({', '.join(sorted(set(nogos)))})" if nogos else ""),
            "value": f"closes {goal[0]} on {comp}; with the pieces " + ", ".join(comps) + f" the whole of {t}",
            "lifted": target != path[0],
            "deciders": [c for c in comps if c in DECIDERS],
        }
        entries.append(cj)
        rec.setdefault("conjectures", []).append(cj)
        pieces.append(Piece(comp, [t], f"{t} outside " + ", ".join(comps), nogo=sorted(set(nogos)), conjecture=cj))
    proposal = {
        "id": pack_id,
        "version": "1",
        "source": "TNCA + L3 refinement by obstruction (U1, U2)",
        "status": "proposed",
        "lean_modules": [],
        "entries": entries,
    }
    rec["proposal"] = proposal
    trial = packs + [C.Pack(proposal["id"], "1", proposal["source"], "active", entries, C.PACKS, proposal)]
    lit = None if literature is None else literature + [e["id"] for e in entries if e["kind"] == "literature"]
    for pc in pieces:
        r = C.router_for(trial, {**worlds, w: pc.type_id}, literature=lit, partners=True).prove(goal, goal_lean, check)
        if r["ok"]:
            d = r["deriv"]
            pc.route = {
                "closed": True,
                "status": d.status,
                "chain": [e.kind for e in RT.edges_of(d)],
                "closure": [lf.fact.source for lf in RT.leaves_of(d) if lf.fact],
                "kernel": "Success",
                "statement": r["statement"],
                "proof": r["proof"],
            }
        else:
            pc.route = {"closed": False, "tried": r["tried"], "gaps": r["gaps"]}
    rec["pieces"] = [
        {
            "type": p.type_id,
            "is_a": p.is_a,
            "note": p.note,
            "supplied_by": p.supplied_by,
            "route": p.route,
            "nogo": p.nogo,
            "conjecture": p.conjecture.get("id"),
        }
        for p in pieces
    ]
    rec["trial"] = f"the proposed pack {pack_id} was added to the admitted packs for this routing only"
    rec["glued"] = glue_covers(packs, t, pieces)
    return rec


ORDER = ("E", "E-conditional", "L-ext", "C", "Q", "conjecture")


def glue_covers(packs: list[C.Pack], t: str, pieces: list[Piece]) -> list[dict[str, Any]]:
    """L1/L4, the sheaf condition on a declared cover: when a world-type entry declares that `t` is covered by
    `covered_by` (with the literature that makes the cover exhaustive) and the goal is closed on every member of the
    cover, the goal holds on all of `t`, with the worst status of the members and of the cover itself."""
    closed = {p.type_id: p.route for p in pieces if p.route.get("closed")}
    out = []
    for pk, e in C.active_entries(packs, "world-type"):
        if e["id"] != t or not e.get("covered_by"):
            continue
        members = e["covered_by"]
        if all(m in closed for m in members):
            sts = [closed[m]["status"] for m in members] + [e.get("cover_status", "E-conditional")]
            out.append(
                {
                    "type": t,
                    "cover": members,
                    "cover_source": f"{pk.id}/{e['id']}: {e.get('cover_source', '')}",
                    "status": max(sts, key=ORDER.index),
                    "members": {
                        m: {"status": closed[m]["status"], "chain": closed[m]["chain"], "closure": closed[m]["closure"]}
                        for m in members
                    },
                }
            )
        else:
            out.append({"type": t, "cover": members, "missing": [m for m in members if m not in closed]})
    return out


def decide_cover(type_id: str, worlds: list[dict[str, Any]]) -> dict[str, Any]:
    """The data decider of a refinement on worlds created from data: which piece each world lies in."""
    dec = DECIDERS[type_id]
    inside = [w["id"] for w in worlds if dec(w["pi"])]
    outside = [w["id"] for w in worlds if w["id"] not in inside]
    return {
        "refinement": type_id,
        "inside": inside,
        "outside": outside,
        "witness_inside": next((w for w in worlds if w["id"] in inside), None),
        "witness_outside": next((w for w in worlds if w["id"] in outside), None),
    }
