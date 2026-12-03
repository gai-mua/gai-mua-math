"""The world-atlas catalogue: extensible packs of node types, edge schemas, literature nodes and experts (D56;
`work/m5/FUSION-DESIGN.md` §10.6).

A pack is one JSON file in `work/m5/catalogue/packs/`. Every entry has the same interface — `id`, `kind`, `lean`, a
`conclusion` property, `premises`, `world_types`, `status_of_inputs`, `provenance`, `nonvacuous`, `no_go`, and, when
it can be spliced into a chain, `routable` with a Lean term `template` and its `binders`. Properties are registered
with their Lean definition and logic class (L6). The catalogue's version is the JCS digest of its active packs; a pack
changes only by a successor version (an entry's statement never changes; a successor entry is added), and it enters
the catalogue only after `check` and an admission that its proposer does not make.

TNRA reads the union of the active packs (`atlas_for`): new packs are routed without changing the router.
"""

from __future__ import annotations

import json
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from gaimua.discover import atlas as A
from gaimua.discover import ladder

ROOT = Path(__file__).resolve().parents[4]
PACKS = ROOT / "work" / "m5" / "catalogue" / "packs"
FROZEN = ROOT / "work" / "m5" / "catalogue" / "CATALOGUE.json"
USAGE = ROOT / "work" / "m5" / "catalogue" / "usage.jsonl"

KINDS = {"world-type", "property", "edge", "literature", "expert", "no-go", "result"}
LIFECYCLE = ("proposed", "checked", "admitted", "active", "deprecated")
STATUS_COST = {"E": 0, "E-conditional": 1, "L-ext": 2, "C": 3, "Q": 3, "conjecture": 5}


@dataclass(slots=True)
class Pack:
    id: str
    version: str
    source: str
    status: str
    entries: list[dict[str, Any]]
    path: Path
    raw: dict[str, Any] = field(default_factory=dict[str, Any])


def pack_digest(raw: dict[str, Any]) -> str:
    return ladder.digest({k: v for k, v in raw.items() if k != "status"})


def load(directory: Path = PACKS, frozen: Path | None = FROZEN) -> list[Pack]:
    """The packs; a pack is active only when the frozen catalogue admits it at its current digest (the proposer does
    not admit; an edit after admission is drift and the pack falls back to its file status)."""
    admitted: dict[str, str] = {}
    if frozen is not None and frozen.exists():
        admitted = {a["id"]: a["digest"] for a in json.loads(frozen.read_text("utf-8")).get("admitted", [])}
    out = []
    for f in sorted(directory.glob("*.json")):
        d = json.loads(f.read_text("utf-8"))
        status = "active" if admitted.get(d["id"]) == pack_digest(d) else d["status"]
        out.append(Pack(d["id"], d["version"], d.get("source", ""), status, d["entries"], f, d))
    return out


def schema_errors(packs: list[Pack]) -> list[str]:
    errs: list[str] = []
    ids: set[str] = set()
    props: dict[str, dict[str, Any]] = {}
    for p in packs:
        if p.status not in LIFECYCLE:
            errs.append(f"{p.id}: status {p.status} is not a lifecycle state")
        for e in p.entries:
            eid = f"{p.id}/{e.get('id')}"
            if eid in ids:
                errs.append(f"{eid}: duplicate entry")
            ids.add(eid)
            if e.get("kind") not in KINDS:
                errs.append(f"{eid}: kind {e.get('kind')} unknown")
            if e.get("kind") == "property":
                if e.get("logic") not in ("exists", "forall"):
                    errs.append(f"{eid}: a property needs a logic class")
                props[e["id"]] = e
            if e.get("routable") and not (e.get("template") and isinstance(e.get("binders"), list)):
                errs.append(f"{eid}: routable without a template and binders")
            if (
                e.get("routable")
                and e.get("kind") == "edge"
                and not (e.get("edge_kind") and e.get("layer") and e.get("target_types") and e.get("carries"))
            ):
                errs.append(f"{eid}: a routable edge needs edge_kind, layer, target_types and carries")
            if e.get("kind") in ("edge", "literature") and e.get("status_of_inputs") not in STATUS_COST:
                errs.append(f"{eid}: status_of_inputs missing or unknown")
    for p in packs:
        for e in p.entries:
            for ref in [e.get("conclusion")] + [q.get("prop") for q in e.get("premises", [])]:
                if ref and ref not in props:
                    errs.append(f"{p.id}/{e['id']}: property {ref} is not registered")
    return errs


def premise_audit(packs: list[Pack]) -> list[dict[str, Any]]:
    """U8 (the premise audit): an edge that cites published results (`cites`) must carry, among its premises, every
    property those results need (`needs` of the `result` entries, transitively through their own `cites`). Returns the
    edges with missing premises: a transfer edge that silently drops an input of the theorem it transfers."""
    results = {e["id"]: e for _, e in active_entries(packs, "result")}

    def needs(rid: str, seen: frozenset[str] = frozenset()) -> set[str]:
        r = results.get(rid)
        if r is None or rid in seen:
            return set()
        out = set(r.get("needs", []))
        for c in r.get("cites", []):
            out |= needs(c, seen | {rid})
        return out

    bad = []
    for p, e in active_entries(packs, "edge"):
        if not e.get("cites"):
            continue
        req: set[str] = set()
        unknown = [c for c in e["cites"] if c not in results]
        for c in e["cites"]:
            req |= needs(c)
        have = {q["prop"] for q in e.get("premises", [])}
        missing = sorted(req - have)
        if missing or unknown:
            bad.append({"edge": f"{p.id}/{e['id']}", "missing_premises": missing, "unknown_results": unknown})
    return bad


def lean_names(packs: list[Pack]) -> list[str]:
    names: list[str] = []
    for p in packs:
        for e in p.entries:
            for k in ("lean", "nonvacuous", "definition"):
                v = e.get(k)
                if isinstance(v, str) and v.startswith("GaiMua."):
                    names.append(v)
    return sorted(set(names))


def audited(names: list[str]) -> dict[str, str]:
    """Where each name's statement digest is recorded: the core audit, the M5 freeze, or nowhere."""
    core = {
        t["name"] for t in json.loads((ROOT / "out" / "software" / "axiom-audit.json").read_text("utf-8"))["theorems"]
    }
    m5 = json.loads((ROOT / "work" / "m5" / "STATEMENTS-M5.json").read_text("utf-8"))["statements"]
    spaces = {c.rsplit(".", 1)[0] for c in core}
    out = {}
    for n in names:
        # a definition of the core library is not in the theorem audit; it is admitted when its namespace holds
        # audited theorems (its module is audited) and the kernel resolves it
        out[n] = (
            "core-audit"
            if n in core
            else "m5-freeze"
            if n in m5
            else "core-namespace"
            if "." in n and n.rsplit(".", 1)[0] in spaces
            else ""
        )
    return out


def digest(packs: list[Pack]) -> str:
    active = [{k: v for k, v in p.raw.items() if k != "status"} for p in packs if p.status == "active"]
    return ladder.digest({"catalogue": sorted(active, key=lambda d: d["id"])})


def active_entries(packs: list[Pack], kind: str) -> list[tuple[Pack, dict[str, Any]]]:
    return [
        (p, e)
        for p in packs
        if p.status == "active"
        for e in p.entries
        if e.get("kind") == kind and e.get("lifecycle", "active") == "active"
    ]


def logic_table(packs: list[Pack]) -> dict[str, str]:
    return {e["id"]: e["logic"] for _, e in active_entries(packs, "property")}


def _wtype(w: str | dict[str, str]) -> str:
    return w if isinstance(w, str) else w["type"]


def ancestors(packs: list[Pack], t: str) -> list[str]:
    """A world type and the types it refines (`is_a` on world-type entries): an edge or a literature node declared for
    a type applies to its refinements."""
    parents: dict[str, list[str]] = {}
    for _, e in active_entries(packs, "world-type"):
        parents.setdefault(e["id"], []).extend(e.get("is_a", []))
    out, todo = [], [t]
    while todo:
        x = todo.pop()
        if x not in out:
            out.append(x)
            todo.extend(parents.get(x, []))
    return out


def atlas_for(packs: list[Pack], worlds: dict[str, Any], literature: list[str] | None = None) -> A.Atlas:
    """The atlas of the given worlds (`name → world type`, or `name → {"type", "lean"}` for a concrete world whose
    Lean term replaces `{W}` in templates) from the active packs: every routable edge whose target world type matches,
    instantiated on the worlds; every literature entry whose world type matches, as a fact."""
    A.LOGIC.update(logic_table(packs))
    lean_of = {n: (w.get("lean", "") if isinstance(w, dict) else "") for n, w in worlds.items()}
    worlds = {n: _wtype(w) for n, w in worlds.items()}
    for _, e in active_entries(packs, "edge"):
        if e.get("carries"):
            A.CARRIES.setdefault(e["edge_kind"], set()).update(e["carries"])
    at = A.Atlas(f"catalogue/{digest(packs)[:12]}")
    at.worlds = {n: {"type": t} for n, t in worlds.items()}
    by_type: dict[str, list[str]] = {}
    for n, t in worlds.items():
        for u in ancestors(packs, t):
            by_type.setdefault(u, []).append(n)
    for p, e in active_entries(packs, "edge"):
        if not e.get("routable"):
            continue
        for target in dict.fromkeys(w for t in e["target_types"] for w in by_type.get(t, [])):
            prem_worlds = []
            ok = True
            for q in e.get("premises", []):
                ws = (
                    [target]
                    if q.get("world", "self") == "self"
                    else [w for t in q["world"].split("|") for w in by_type.get(t, [])]
                )
                if not ws:
                    ok = False
                    break
                prem_worlds.append((q["prop"], ws[0]))
            if ok:
                at.edges.append(
                    A.Edge(
                        e["edge_kind"],
                        e["layer"],
                        (e["conclusion"], target),
                        tuple(prem_worlds),
                        e["template"].replace("{W}", lean_of.get(target, "")),
                        tuple(e["binders"]),
                        f"{p.id}/{e['id']}",
                    )
                )
    for p, e in active_entries(packs, "literature"):
        if literature is not None and e["id"] not in literature:
            continue
        for w in dict.fromkeys(w for t in e.get("world_types", []) for w in by_type.get(t, [])):
            at.facts.append(
                A.Fact(
                    e["conclusion"],
                    w,
                    f"{p.id}/{e['id']} [{e['status_of_inputs']}]",
                    e.get("hyp", "h"),
                    e.get("binder", ""),
                )
            )
    return at


def with_partners(packs: list[Pack], worlds: dict[str, Any], rounds: int = 3) -> dict[str, Any]:
    """TNCA: one partner world for every premise world type that an applicable edge needs and no given world has
    (named after its type), to a fixed point."""
    out = dict(worlds)
    for _ in range(rounds):
        have = {u for w in out.values() for u in ancestors(packs, _wtype(w))}
        need = []
        for _, e in active_entries(packs, "edge"):
            if e.get("routable") and set(e.get("target_types", [])) & have:
                for q in e.get("premises", []):
                    wt = q.get("world", "self")
                    if wt != "self" and not set(wt.split("|")) & have:
                        need.append(wt.split("|")[0])
        if not need:
            break
        for t in need:
            out.setdefault(t, t)
    return out


def router_for(
    packs: list[Pack],
    worlds: dict[str, Any],
    literature: list[str] | None = None,
    solver: Any = None,
    wishes: bool = True,
    partners: bool = False,
) -> Any:
    """Layer ① of §10.7 over the catalogue: the atlas, the status and side cost of every edge, the solvable side
    conditions (properties marked `solvable` with a `goal_template`, on worlds with a Lean term), and the edge schemas
    that direct a wish. With `partners`, the partner worlds the edges need are added (`with_partners`)."""
    from gaimua.discover.router import Router  # noqa: PLC0415

    if partners:
        worlds = with_partners(packs, worlds)

    at = atlas_for(packs, worlds, literature)
    st = {f"{p.id}/{e['id']}": e.get("status_of_inputs", "E") for p, e in active_entries(packs, "edge")}
    side = {f"{p.id}/{e['id']}": float(e.get("side_cost", 0.0)) for p, e in active_entries(packs, "edge")}
    goals = {e["id"]: e for _, e in active_entries(packs, "property")}
    lean_of = {n: (w.get("lean", "") if isinstance(w, dict) else "") for n, w in worlds.items()}
    types = {n: _wtype(w) for n, w in worlds.items()}

    def solvable(node: tuple[str, str]) -> str | None:
        e = goals.get(node[0])
        if not e or not e.get("solvable") or not lean_of.get(node[1]):
            return None
        return str(e["goal_template"]).replace("{W}", lean_of[node[1]])

    schemas = []
    for _, e in active_entries(packs, "edge"):
        if e.get("routable"):
            ws = tuple(
                n
                for q in e.get("premises", [])
                if q.get("world", "self") != "self"
                for t in q["world"].split("|")
                for n, ty in types.items()
                if ty == t
            )
            schemas.append((e["conclusion"], e["edge_kind"], ws))
    # U7: a property a world type declares false (`excludes`, with its reason) is never wished for on its worlds
    excl = {}
    for _, e in active_entries(packs, "world-type"):
        if e.get("excludes"):
            excl.setdefault(e["id"], set()).update(e["excludes"])
    excluded = {(pr, n) for n, ty in types.items() for u in ancestors(packs, ty) for pr in excl.get(u, set())}
    return Router(at, st, side, solvable, solver, schemas, wishes, excluded)


def chain_status(ch: A.Chain) -> str:
    """The status of a chain's closure: the worst of its literature nodes."""
    order = ["E", "E-conditional", "L-ext", "C", "Q", "conjecture"]
    worst = "E"
    for h in ch.hyps:
        st = h.source.rsplit("[", 1)[-1].rstrip("]") if "[" in h.source else "E"
        if st in order and order.index(st) > order.index(worst):
            worst = st
    return worst


def route_best(at: A.Atlas, goal: tuple[str, str], depth: int = 6) -> A.Chain | A.Residual:
    """Best-first: every chain within the depth, ranked by the status of its closure and its length."""
    chains: list[A.Chain] = []
    refused: list[dict[str, str]] = []

    def go(g: tuple[str, str], d: int, seen: frozenset[tuple[str, str]]) -> list[A.Chain]:
        out = [A.Chain(g, f.hyp, [f.binder] if f.binder else [], [f], []) for f in at.facts if (f.prop, f.world) == g]
        if d == 0 or g in seen:
            return out
        for e in at.edges:
            if e.conclusion != g:
                continue
            if not A.gate(e, g[0]):
                refused.append({"edge": e.kind, "property": g[0], "world": g[1], "reason": "L6"})
                continue
            subs = [go(p, d - 1, seen | {g}) for p in e.premises]
            if all(subs):

                def combos(i: int) -> list[list[A.Chain]]:
                    if i == len(subs):  # noqa: B023
                        return [[]]
                    return [[c] + rest for c in subs[i] for rest in combos(i + 1)]  # noqa: B023

                for ss in combos(0):
                    out.append(
                        A.Chain(
                            g,
                            e.template.format(*[s.term for s in ss]),
                            list(e.binders) + [b for s in ss for b in s.binders],
                            [h for s in ss for h in s.hyps],
                            [e] + [x for s in ss for x in s.edges],
                        )
                    )
        return out

    chains = go(goal, depth, frozenset())
    if chains:
        chains.sort(key=lambda c: (STATUS_COST.get(chain_status(c), 9), len(c.edges)))
        best = chains[0]
        best.refused = refused
        best.alternatives = [(chain_status(c), [e.kind for e in c.edges]) for c in chains[1:]]
        return best
    return A.route(at, goal, depth)


def record_usage(entry_ids: list[str], outcome: str, run: str) -> None:
    USAGE.parent.mkdir(parents=True, exist_ok=True)
    with USAGE.open("ab") as f:
        f.write(
            (json.dumps({"run": run, "entries": entry_ids, "outcome": outcome}, ensure_ascii=False) + "\n").encode()
        )
