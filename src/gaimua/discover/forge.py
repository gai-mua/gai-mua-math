"""The forge: a certified language gap answered by a new construction (GMLS; M4-6, M4-PLAN §1.5, §1.12 N3).

When the B search ends in a certified language gap (`GaiMua.Discover.language_gap_sound`: no term of the language up
to its bound reaches Λ), the gate authorizes `forgeDefinition`, and the forge extends the *language*, not the pool:

1. **the constructions** — the meta-language of the forge is the set of constructions the world's structure admits:
   the pullback of a declared class along a declared morphism `A × A → A` (the group law `add`, the difference `sub`)
   of a world with a group law (`GaiMua.Discover.Construction.pull`). Each is computed by ring R1 from the world
   (`KWorld.pullAlong`), never supplied, and is algebraic because the pullback of an algebraic class along a morphism
   is (the hypothesis `Algebraicity`, Fulton, Ch. 16);
2. **guidance by the certificate** — each candidate extension is scored by the number of terms of the extended language
   (up to the same bound) that contain the new class and pair nonzero with the dual vector of the gap: the gap says
   which direction is missing, and the forge looks for a construction that reaches it;
3. **admission** — the extended world is admitted by the kernel (`judge corr_world`), its predecessor the gapped world;
4. **continuation** — the B search resumes on the extended world. If Λ is reached through the new class, the gap is
   removed by an extension of the language that the engine formed: an **invented** Aha event (D48), with novelty
   level N3 (language leap, by the gap certificate) and N5 (the class lives on `A × A` through the group law: a
   construction one categorical level above the classes of `A`).
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass, field
from fractions import Fraction
from typing import Any, cast

from gaimua.discover import corr, novelty
from gaimua.discover.aha import Aha
from gaimua.discover.corr import Books, Campaign, Settings, Term, WTerm
from gaimua.trace import implements

Call = Callable[[str, dict[str, Any]], dict[str, Any]]
MORPHISMS = ("add", "sub")


def candidates(t: WTerm) -> list[WTerm]:
    """The extensions of `t` the forge may propose: pullbacks of declared classes along the declared morphisms."""
    if t.genus is None:
        return []
    w = corr.build(t)
    return [corr.extend(t, mu, k) for mu in MORPHISMS for k in range(len(w.classes))]


def uses(term: Term, atom: Term) -> bool:
    """Whether `atom` occurs in `term`."""
    return term == atom or any(isinstance(c, tuple) and uses(cast(Term, c), atom) for c in term[1:])


def score(ext: WTerm, dual: list[list[int]], cups: int) -> int:
    """The number of terms of the extended language containing the new class that pair nonzero with the dual."""
    w = corr.build(ext)
    new = corr.fdiag(len(w.fdiags) - 1)
    u = {i: Fraction(int(a), int(b)) for i, (a, b) in enumerate(dual)}
    n = 0
    for k in corr.class_terms(w, cups):
        if uses(k, new):
            v = corr.eval_c(w, corr.act(k))
            if sum((x * u.get(i * w.n + j, Fraction(0)) for (i, j), x in v.items()), Fraction(0)) != 0:
                n += 1
    return n


def restricts_to(w: corr.World, ext: WTerm) -> bool:
    """Descent compatibility of a pulled-back class: restricted to `A × {0}` it is the class it was pulled back from.

    The restriction along `a ↦ (a, 0)` keeps the Künneth components whose second factor is the unit.
    """
    gamma = w.fdiags[-1]
    restricted = {i: x for (i, j), x in gamma.items() if j == 0 and x != 0}
    return restricted == {k: v for k, v in w.classes[ext.arg].items() if v != 0}


@dataclass(slots=True)
class ForgeRun:
    """A campaign, the forge's choice when it ended in a language gap, and the campaign on the extended world."""

    world: str
    base: Campaign
    scores: dict[str, int] = field(default_factory=dict[str, int])
    chosen: str = ""
    admitted: bool = False
    extended: Campaign | None = None
    invented: dict[str, Any] = field(default_factory=dict[str, Any])


@implements("GM-TGD-005", "GM-TGD-006")
def run_b_forged(t: WTerm, call: Call, books: Books, cups: int = 2, settings: Settings | None = None) -> ForgeRun:
    """The B search on `t`; on a certified language gap, the forge's extension and the search on the extended world."""
    st = settings or Settings(gap_cups=cups, max_rounds=40)
    base = corr.run_b(t, call, books, [corr.language_source(cups)], st)
    run = ForgeRun(str(t), base)
    if base.outcome != "language-gap" or not base.gap_dual:
        return run
    cands = candidates(t)
    run.scores = {str(c): score(c, base.gap_dual, cups) for c in cands}
    best = max(cands, key=lambda c: (run.scores[str(c)], -c.arg, c.morph == "add"), default=None)
    if best is None or run.scores[str(best)] == 0:
        return run
    run.chosen = str(best)
    v = cast(dict[str, Any], call("judge", {"judgment": "corr_world", "world": best.wire()}).get("outcome") or {})
    run.admitted = bool(cast(dict[str, Any], v.get("value") or {}).get("admitted"))
    if not run.admitted:
        return run
    ext = corr.run_b(
        best, call, Books(books.ledger, books.aha, f"{books.run}/forged"), [corr.language_source(cups)], st
    )
    run.extended = ext
    w = corr.build(best)
    new = corr.fdiag(len(w.fdiags) - 1)
    by_new = [g for g in ext.resolving if uses(g, new)]
    if ext.outcome == "B" and by_new:
        nov = novelty.assess(
            ["N3", "N5"],
            {
                "language_gap": base.gap,
                "acceptance": ext.final_reply,
                "raise_kind": "categorical",
                "descent_compatible": restricts_to(w, best),
                "obstructions_removed": 1,
                "nonzero": True,
            },
            dimension="method",
        )
        a = Aha(
            "invented",
            books.run,
            len(base.rounds) - 1,
            base.gap,
            "language-gap",
            "forgeDefinition",
            "; ".join(corr.show(g) for g in by_new),
            "GaiMua.Discover.language_gap_sound; GaiMua.Discover.b_sound; GaiMua.Discover.term_algebraic",
            ext.final_reply,
            f"forge: {best.morph}* of class {best.arg}",
            {
                **nov.record(),
                "language_bound": cups,
                "gap": base.gap,
                "construction": {"morphism": best.morph, "class": best.arg},
                "world": str(best),
            },
            attribution="GMLS",
            layer=1,
            gap_certificate=base.gap,
            claimed=("N3", "N5"),
            evidence={
                "language_gap": base.gap,
                "acceptance": ext.final_reply.get("tag") == "Success",
                "raise_kind": "categorical",
                "descent_compatible": restricts_to(w, best),
            },
        )
        rec = books.aha.admit(a)
        run.invented = {
            "event": rec.event_id,
            "resolving": a.resolving_object,
            "source": a.source,
            "levels": nov.kept,
            "lowered": nov.lowered,
        }
    return run
