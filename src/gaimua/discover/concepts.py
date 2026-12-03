"""Structure atlas and concept lattice (E56), theory generation (E57), world-schema generation (E58), dissolution
driver (E59), round memory and emergence gate v2 (E61, E62): plan v14, engine-general (D71, D73).

**Atlas.** A structure is `(name, round, data kind, attribute dict, witnesses, provenance)`. Structures persist in
`out/m5/rsl/atlas.json` across rounds, and each round adds to the atlas.

**Concept lattice.** The objects are the structures and the attributes are their true boolean grammar terms. The
closed concepts `(extent, intent)` come from closing the object intents under intersection. A concept is a candidate
language. Its rank is the size of its extent (generality), the number of open obstructions its intent covers
(dissolution) and its brevity. The lattice order is extent inclusion: the more general concept lies above.

**Theory generation.** `generate_statement(intent)` translates each grammar term of a concept intent into a Lean
hypothesis fragment, through `LEAN_OF`. The conclusion is the target property (`pivot_min|all>0`: definite on the
whole parameter space). The result is a Lean statement. `close_by_library` then tries the general theorems of the
library as proof terms and keeps the first that the kernel accepts. When none is accepted, the statement is a new
theorem to prove (the session model or another prover proposes; the kernel decides).

**World schema.** `world_pack(concept, ...)` writes a catalogue pack (world type, literature nodes for the data
hypotheses, edge to the grounding theorem) as a JSON file. The catalogue check and freeze admit it like any other
pack.

**Dissolution.** An open ONF is dissolved by a concept when its recorded attributes contain the concept's intent and
the concept is grounded. The driver picks the concept with the largest expected dissolution.

**Gate v2.** In a round:
1. the structures come from that round's data;
2. the language comes from those structures;
3. at least one held-out instance is kernel-checked.
"""

from __future__ import annotations

import json
import time
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[4]
ATLAS = ROOT / "out" / "m5" / "rsl" / "atlas.json"


def load_atlas() -> dict[str, Any]:
    if ATLAS.exists():
        return json.loads(ATLAS.read_text("utf-8"))
    return {"structures": [], "rounds": []}


def save_atlas(a: dict[str, Any]) -> None:
    ATLAS.parent.mkdir(parents=True, exist_ok=True)
    ATLAS.write_bytes((json.dumps(a, ensure_ascii=False, indent=1, default=str) + "\n").encode("utf-8"))


def add_structure(a: dict[str, Any], name: str, rnd: str, kind: str, attrs: dict[str, Any], provenance: str) -> None:
    a["structures"] = [s for s in a["structures"] if not (s["name"] == name and s["round"] == rnd)]
    a["structures"].append(
        {
            "name": name,
            "round": rnd,
            "kind": kind,
            "attrs": {k: v for k, v in attrs.items() if isinstance(v, bool)},
            "provenance": provenance,
            "time": time.strftime("%Y-%m-%d %H:%M"),
        }
    )


def lattice(structs: list[dict[str, Any]]) -> list[dict[str, Any]]:
    objs = [(s["name"], frozenset(k for k, v in s["attrs"].items() if v)) for s in structs]
    allattrs = frozenset().union(*[i for _, i in objs]) if objs else frozenset()
    intents = {allattrs}
    for _, it in objs:
        new = {it}
        for x in intents:
            new.add(x & it)
        intents |= new
    out = []
    for it in intents:
        ext = sorted(n for n, i in objs if it <= i)
        if ext:
            out.append({"extent": ext, "intent": sorted(it)})
    out.sort(key=lambda c: (-len(c["extent"]), len(c["intent"])))
    return out


def above(c1: dict[str, Any], c2: dict[str, Any]) -> bool:
    return set(c2["extent"]) < set(c1["extent"])


def lean_of() -> dict[str, Any]:
    from gaimua.discover import seeds as SE  # noqa: PLC0415

    return dict(SE.load("lean-fragments-chamber"))


CONTEXT = (
    "{K : Type} [TopologicalSpace K] {n : Type} [Fintype n] [DecidableEq n] (M : K → Matrix n n ℝ) "
    "(hM : ∀ i j, Continuous fun k => M k i j)"
)
TARGET = "∀ k x, x ≠ 0 → 0 < RSLKernel.qf (M k) x"


def generate_statement(intent: list[str]) -> dict[str, Any]:
    LO = lean_of()
    order = LO.pop("__order__", [])
    used = [t for t in intent if t in LO]
    used = [t for t in order if t in used]
    binders = " ".join(LO[t] for t in used)
    stmt = f"∀ {CONTEXT} {binders}, {TARGET}"
    stmt = stmt.replace("RSLKernel.", "GaiMua.Research.StandardConjectures.RSLKernel.")
    return {"terms": used, "statement": stmt, "complete": len(used) == 4}


def library_candidates() -> list[str]:
    from gaimua.discover import seeds as SE  # noqa: PLC0415

    return list(SE.load("library-candidates-chamber"))


def close_by_library(stmt: str, kcheck: Any) -> dict[str, Any]:
    tried = []
    for cand in library_candidates():
        if "sorry" in cand:
            continue
        r = kcheck(stmt, cand)
        tried.append({"candidate": cand.split("=>")[-1].strip()[:90], "tag": r.get("tag")})
        if r.get("tag") == "Success":
            return {"closed": True, "by": cand, "tried": tried}
    return {
        "closed": False,
        "tried": tried,
        "next": "new theorem: prove by the session model or a prover; kernel decides",
    }


def world_pack(
    pid: str,
    concept: dict[str, Any],
    world: str,
    note: str,
    edge_lean: str,
    prop: str,
    premises: list[tuple[str, str, str]],
    template: str,
    binders: list[str],
    nonvacuous: str,
    status: str = "E-conditional",
    modules: list[str] | None = None,
) -> dict[str, Any]:
    """A catalogue pack generated from a concept: world type, literature nodes (one per premise), edge."""
    entries: list[dict[str, Any]] = [
        {
            "id": world,
            "kind": "world-type",
            "definition": "",
            "note": note,
            "lifecycle": "active",
            "is_a": ["fourfold-Fp"],
        },
    ]
    for pp, stmt, src in premises:
        entries.append(
            {"id": f"{pp}-gen", "kind": "property", "lean": edge_lean, "logic": "exists", "goal_template": stmt}
        )
        entries.append(
            {
                "id": f"lit-{pp}",
                "kind": "literature",
                "conclusion": f"{pp}-gen",
                "world_types": [world],
                "hyp": f"h{pp}",
                "binder": f"(h{pp} : {stmt})",
                "status_of_inputs": status,
                "source": src,
            }
        )
    entries.append(
        {
            "id": f"{prop}",
            "kind": "property",
            "lean": edge_lean,
            "logic": "forall",
            "goal_template": concept.get("goal", ""),
        }
    )
    entries.append(
        {
            "id": f"edge-{pid}",
            "kind": "edge",
            "lean": edge_lean,
            "edge_kind": "glue",
            "layer": "L5",
            "carries": ["forall", "exists"],
            "target_types": [world],
            "conclusion": prop,
            "premises": [{"prop": f"{pp}-gen", "world": "self"} for pp, _, _ in premises],
            "routable": True,
            "template": template,
            "binders": binders,
            "status_of_inputs": "E",
            "nonvacuous": nonvacuous,
            "provenance": f"generated by concepts.world_pack from {concept['name']}",
        }
    )
    return {
        "id": pid,
        "version": "1",
        "source": f"generated (E58) from the concept {concept['name']}: {', '.join(concept['intent'][:6])}",
        "status": "proposed",
        "lean_modules": modules or [],
        "entries": entries,
    }


def dissolution(concepts: list[dict[str, Any]], onfs: list[dict[str, Any]], grounded: set[str]) -> list[dict[str, Any]]:
    out = []
    for c in concepts:
        key = c.get("name") or ",".join(c["intent"])
        if key not in grounded:
            continue
        need = set(c["intent"])
        hit = [o for o in onfs if need <= set(k for k, v in o.get("attrs", {}).items() if v)]
        out.append({"concept": key, "dissolves": len(hit), "of": len(onfs)})
    out.sort(key=lambda x: -x["dissolves"])
    return out


def gate_v2(round_rec: dict[str, Any]) -> dict[str, Any]:
    s = round_rec
    ok1 = bool(s.get("structures_from_round_data"))
    ok2 = bool(s.get("language_from_round_structures"))
    ok3 = s.get("held_out_kernel") == "Success"
    return {"data→structure": ok1, "structure→language": ok2, "held-out kernel": ok3, "pass": ok1 and ok2 and ok3}


__all__ = [
    "above",
    "add_structure",
    "close_by_library",
    "dissolution",
    "gate_v2",
    "generate_statement",
    "lattice",
    "load_atlas",
    "save_atlas",
    "world_pack",
]
