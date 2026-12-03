"""Fixtures of Part II, written as the records the kernel reads: finite categories, posets, sites and presheaves."""

from __future__ import annotations

from typing import Any


def refl(objs: list[int], strict: list[tuple[int, int]]) -> list[list[int]]:
    """The order relation of a poset: the reflexive pairs and the listed strict pairs."""
    return [[x, x] for x in objs] + [[a, b] for a, b in strict]


def category(
    objects: list[int], arrows: list[tuple[int, int, int]], comps: list[tuple[int, int, int]]
) -> dict[str, Any]:
    """A `FiniteCategory`: arrows `(id, source, target)`, the identities first (one per object, id = object), and
    the composition table `(outer, inner, result)`; the identity entries are added here."""
    ident = {o: o for o in objects}
    arr = [{"id": i, "source": s, "target": t} for i, s, t in arrows]
    table = {(g, f): r for g, f, r in comps}
    for i, s, t in arrows:
        table[(ident[t], i)] = i
        table[(i, ident[s])] = i
    return {
        "objects": objects,
        "arrows": arr,
        "identities": {str(o): a for o, a in ident.items()},
        "composition": [{"outer": g, "inner": f, "result": r} for (g, f), r in sorted(table.items())],
        "universe_policy": "U0",
        "equivalence_notion": "Equality",
    }


# §10.14: P → A, P → B over A → C ← B, with the diagonal P → C.
PULLBACK_SQUARE = category(
    [0, 1, 2, 3],
    [(0, 0, 0), (1, 1, 1), (2, 2, 2), (3, 3, 3), (4, 0, 1), (5, 0, 2), (6, 1, 3), (7, 2, 3), (8, 0, 3)],
    [(6, 4, 8), (7, 5, 8)],
)
# A cospan A → C ← B with nothing over both A and B: no pullback in the presented category.
BARE_COSPAN = category([0, 1, 2], [(0, 0, 0), (1, 1, 1), (2, 2, 2), (3, 0, 2), (4, 1, 2)], [])

# §12.16: U = 0, V = 1, W = 2 and the pullback V x_U W = 3.
P_OBJECTS = [0, 1, 2, 3]
P_LE = refl(P_OBJECTS, [(1, 0), (2, 0), (3, 1), (3, 2), (3, 0)])


def sieves_site(table: dict[int, list[list[int]]], le: list[list[int]] | None = None) -> dict[str, Any]:
    objs = sorted(table)
    return {
        "objects": objs,
        "le": le if le is not None else P_LE,
        "presentation": "CoveringSieves",
        "covering_sieves": [{"object": u, "sieves": ss} for u, ss in table.items()],
    }


def pretopology_site(table: dict[int, list[list[int]]]) -> dict[str, Any]:
    return {
        "objects": sorted(table),
        "le": P_LE,
        "presentation": "Pretopology",
        "covering_families": [{"object": u, "families": fs} for u, fs in table.items()],
    }


SITE_1216 = sieves_site({0: [[0], [1, 2]], 1: [[1]], 2: [[2]], 3: [[3]]})
TRIVIAL_1216 = sieves_site({0: [[0]], 1: [[1]], 2: [[2]], 3: [[3]]})
PRETOPOLOGY_1216 = pretopology_site({0: [[0], [1, 2], [1, 2, 3]], 1: [[1], [1, 3]], 2: [[2], [2, 3]], 3: [[3]]})


def presheaf(sections: dict[int, list[int]], maps: dict[tuple[int, int], dict[int, int]]) -> dict[str, Any]:
    """A presheaf of finite sets; identity restrictions are added here."""
    full = dict(maps)
    for u, xs in sections.items():
        full.setdefault((u, u), {x: x for x in xs})
    return {
        "sections": [{"object": u, "elements": xs} for u, xs in sections.items()],
        "restrictions": [
            {"from": u, "to": v, "map": [[a, b] for a, b in m.items()]} for (u, v), m in sorted(full.items())
        ],
    }


# §12.16: two sections on V and on W, one on the pullback and one on U; every restriction is constant.
F_1216 = presheaf(
    {0: [0], 1: [0, 1], 2: [0, 1], 3: [0]},
    {(0, 1): {0: 0}, (0, 2): {0: 0}, (0, 3): {0: 0}, (1, 3): {0: 0, 1: 0}, (2, 3): {0: 0, 1: 0}},
)


def datum(
    comparisons: list[tuple[int, int, int | list[int]]],
    triples: list[list[int]],
    orientation: str | None = "i-to-j",
    choice_level: str | None = "Chosen",
) -> dict[str, Any]:
    """A finite descent datum over Q (§13.16): one-dimensional charts, comparisons as rationals."""
    charts = sorted({c for i, j, _ in comparisons for c in (i, j)})
    d: dict[str, Any] = {
        "charts": charts,
        "comparisons": [{"i": i, "j": j, "value": v} for i, j, v in comparisons],
        "triples": triples,
    }
    if orientation is not None:
        d["orientation"] = orientation
    if choice_level is not None:
        d["choice_level"] = choice_level
    return d


# §13.16: three charts with a triple overlap and l12 * l01 = l02: coherent and effective.
EFFECTIVE_3 = datum([(0, 1, 2), (1, 2, 3), (0, 2, 6)], [[0, 1, 2]])
# The same comparisons with l02 = 5: the defect on the triple overlap is 6/5, not the identity.
INCOHERENT_3 = datum([(0, 1, 2), (1, 2, 3), (0, 2, 5)], [[0, 1, 2]])
# Three charts of a circle, pairwise overlaps and no triple overlap: coherent (vacuously), H1 != 0, not effective.
CIRCLE_3 = datum([(0, 1, 2), (1, 2, 3), (0, 2, 5)], [])

# Z/2 on every object of the §12.16 poset, every restriction the identity.
Z2 = {
    "modulus": [[u, 2] for u in P_OBJECTS],
    "mult": [[u, v, 1] for u, v in [(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 3), (2, 2), (2, 3), (3, 3)]],
}
