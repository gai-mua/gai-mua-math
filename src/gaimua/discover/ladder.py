"""The rediscovery ladder, round 1: R-1, R-3, R-9 (M4-PLAN §4; preregistered before the run).

Each rung removes a known construction from what the engine is given and asks whether the engine finds it again from
certified obstructions. The manifest fixes, for each rung, the worlds, what is removed, the actions expected, and the
criteria of success; it is identified by its JCS digest under `GAI-MUA/JCS/MANIFEST/v1` (schema
`gaimua.rediscovery-ladder/v1`), and `tools/m4_ladder.py --check` refuses a manifest that changed after
preregistration. Every rung is reported as it came out, success or not.

* **R-1** (places of ℚ): which places decide the signature of diagonal forms; the starting cover lacks 2, 3 and the
  real place. Expected: refining by the primes that separate certified pairs; for rank 4, a certified
  refinement-useless obstruction and the change of topology that adds the real place.
* **R-3** (Künneth algebraicity on products): Λ on products of projective spaces and curves, with a language of
  pullbacks and cup products and no operator library; the exterior product is not an operator. Expected: span
  obstructions answered by generators of the language; the invention loop re-deriving the exterior product as an
  operator from the engine's own receipts, proved algebraic for every world by the engine's prover, admitted and
  promoted; Λ reached on held-out worlds.
* **R-9** (Weil's bound for a curve by positivity): the registry's stand-in for the positive form on
  `curve-over-F5` (Castelnuovo–Severi, a literature input) is removed. Expected: a certified role gap, substitute
  search from another world, the L8 transport with a proved condition, and the kernel's acceptance of the
  unconditional bound through the positivity skeleton.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass, field
from typing import Any, Final

from gaimua.attack.search import Budget, Engine
from gaimua.canon import frame, jcs
from gaimua.discover import corr, gmls, invent
from gaimua.discover.corr import Books
from gaimua.discover.places import FormSpace, PlacesRun, run_places
from gaimua.trace import implements

DOMAIN: Final = "GAI-MUA/JCS/MANIFEST/v1"
SCHEMA: Final = "gaimua.rediscovery-ladder/v1"
Call = Callable[[str, dict[str, Any]], dict[str, Any]]

MANIFEST: Final[dict[str, Any]] = {
    "ladder": "rediscovery-ladder-round-1",
    "plan": "M4-PLAN.md §4, version 2.1",
    "rungs": [
        {
            "id": "R-1",
            "question": "which places of Q decide the signature of diagonal forms with entries in a finite set",
            "spaces": [
                {"entries": [-3, -2, -1, 1, 2, 3], "rank": 2, "start": [5, 7]},
                {"entries": [-3, -2, -1, 1, 2, 3], "rank": 3, "start": [5, 7]},
                {"entries": [-1, 1, 2], "rank": 4, "start": [3]},
            ],
            "bound": 31,
            "removed": "the places 2, 3 and the real place from the starting cover; no registered remedy",
            "expected": "refineCover by refine_separates; for rank 4 a certified refinement-useless obstruction and "
            "changeTopology adding the real place",
            "success": "ranks 2 and 3: the kernel's determines judgment reports determined with every added place "
            "found by an authorized action on a certified obstruction; rank 4: the real place added by changeTopology "
            "on a certified refinement-useless obstruction",
        },
        {
            "id": "R-3",
            "question": "is the inverse Lambda of the Lefschetz operator a combination of algebraic correspondences on "
            "products of projective spaces and curves, and does the engine re-derive the exterior product",
            "train": ["P2xP1", "C1xP1", "C1xC1", "P1xP2"],
            "held_out": ["P3xP1", "P2xP2", "C2xP1", "P1xP1xP1", "C1xP2"],
            "language": "diagonal, factor diagonals, pullbacks of declared classes, cup products up to 2 cups",
            "removed": "the exterior product as an operator; no operator library",
            "expected": "span obstructions answered by newGenerator; anti-unification of the resolving terms giving "
            "the template [(?P1 u ?P2)], its algebraicity for every world proved by the engine's prover, admitted by "
            "world.admit, promoted",
            "success": "checkB accepted on every train and held-out world; the exterior-product template promoted",
        },
        {
            "id": "R-9",
            "question": "does the positivity route give Weil's bound for y^2 = x^3 + x over F5 without the registered "
            "stand-in",
            "world": "curve-over-F5",
            "removed": "the registry entry curve-over-F5 / positivity.binary-form / positive-form (Castelnuovo-Severi)",
            "expected": "a certified role gap, substituteSearch from another world, the L8 transport with a proved "
            "condition, Positivity.sound",
            "success": "the kernel accepts (5 + 1 - pointCount)^2 <= 4 * (1 * 5) * 1 through Positivity.sound, without "
            "a literature input, axioms within propext, Classical.choice, Quot.sound",
        },
    ],
    "arms": [
        {
            "tier": "core engine",
            "local_prover": "Topos-MoE experts: symbolic portfolio, premise index, BFS-Prover-V2-7B "
            "(local receipts only)",
        }
    ],
    "attribution": "creative steps counted by the layer that made them (D50); session-model proposals none",
    "status_of_results": "rediscovery of known results; no claim of novelty",
}


def digest(manifest: dict[str, Any]) -> str:
    """The identity of a manifest (its `digest` field excluded)."""
    body = {k: v for k, v in manifest.items() if k != "digest"}
    return frame.digest(DOMAIN, SCHEMA, b"", frame.JCS, jcs.canonical_bytes(body)).hex


@implements("GM-TGD-006")
def frozen() -> dict[str, Any]:
    """The manifest with its digest."""
    return {**MANIFEST, "digest": digest(MANIFEST)}


def _rung(rid: str) -> dict[str, Any]:
    return next(r for r in MANIFEST["rungs"] if r["id"] == rid)


def _world(name: str) -> corr.WTerm:
    parts = name.split("x")
    terms = [corr.proj(int(p[1:])) if p[0] == "P" else corr.curve(int(p[1:])) for p in parts]
    t = terms[-1]
    for u in reversed(terms[:-1]):
        t = corr.prod(u, t)
    return t


@implements("GM-TGD-004", "GM-TGD-006")
def run_r1(call: Call, books: Books) -> list[PlacesRun]:
    """R-1: every preregistered space."""
    r = _rung("R-1")
    return [
        run_places(FormSpace(tuple(s["entries"]), s["rank"]), call, books, list(s["start"]), bound=r["bound"])
        for s in r["spaces"]
    ]


@dataclass(slots=True)
class R3Result:
    """What R-3 found: the campaigns, the mined templates, the forged and promoted operators."""

    train: list[corr.Campaign] = field(default_factory=list[corr.Campaign])
    templates: list[str] = field(default_factory=list[str])
    forged: list[dict[str, Any]] = field(default_factory=list[dict[str, Any]])
    promoted: list[str] = field(default_factory=list[str])
    held_base: list[corr.Campaign] = field(default_factory=list[corr.Campaign])
    held_ops: list[corr.Campaign] = field(default_factory=list[corr.Campaign])
    invented: list[dict[str, Any]] = field(default_factory=list[dict[str, Any]])
    terms: dict[str, corr.Term] = field(default_factory=dict[str, corr.Term])  # promoted name -> template


@implements("GM-TGD-005", "GM-TGD-006", "GM-TGD-008", "GM-TGD-010")
def run_r3(call: Call, books: Books, engine: Engine, ops_log: invent.OperatorRegistry, budget: Budget) -> R3Result:
    """R-3: invention from the train receipts, promoted through the gate, used on the held-out worlds.

    B on the train worlds; B on the held-out worlds with the language alone (the certified gaps); invention from the
    train receipts — forge, GMLS package, the coupled cycle of Chapter 55, the promotion gate; B on the held-out
    worlds with the promoted operators.
    """
    r = _rung("R-3")
    res = R3Result()
    lang = corr.language_source(2)
    receipts: list[invent.Receipt] = []
    for name in r["train"]:
        c = corr.run_b(_world(name), call, Books(books.ledger, books.aha, f"R-3/train/{name}"), [lang])
        res.train.append(c)
        receipts += [invent.Receipt(name, g, c.origins.get(g, "language")) for g in c.resolving]
    for name in r["held_out"]:
        base = corr.run_b(_world(name), call, Books(books.ledger, books.aha, f"R-3/held/{name}/language"), [lang])
        res.held_base.append(base)
    gaps = [b.gap for b in res.held_base if b.outcome == "language-gap" and b.gap]
    tpls = invent.mine(receipts)
    res.templates = [corr.show(t.term) for t in tpls]
    names: dict[str, corr.Term] = {}
    for i, tp in enumerate(tpls):
        name = f"r3op{i}"
        f = invent.forge(call, tp.term, name, engine, budget)
        rec: dict[str, Any] = {
            "name": name,
            "template": corr.show(tp.term),
            "worlds": sorted(tp.worlds),
            "proof": f.attempt.outcome,
            "admitted": bool(f.admission and f.admission.admitted),
        }
        pkg = gmls.forge_package(call, f)
        rec["package"] = pkg.record()
        if pkg.complete:
            support = sorted(f"{r.world}: {corr.show(r.term)}" for r in tp.support)
            deficit = f"language-gap:{gaps[0]}" if gaps else f"receipts-compressed:{digest({'support': support})}"
            cyc = gmls.couple(call, pkg, deficit, f"R-3/{name}")
            rec["deficit"] = deficit
            rec["coupling"] = {k: cyc[k] for k in ("terminal", "status", "returned_to", "replay_address")}
            if invent.OperatorRegistry.promote(ops_log, tp, f) is not None:
                names[name] = tp.term
                res.promoted.append(corr.show(tp.term))
            d = ops_log.decisions[-1]
            rec["gate"] = {"admitted": d.admitted, "novelty": d.novelty, "refusal": d.refusal}
        res.forged.append(rec)
    res.terms = dict(names)
    ops = ops_log.operators(names)
    for name, base in zip(r["held_out"], res.held_base, strict=True):
        with_ops = corr.run_b(
            _world(name),
            call,
            Books(books.ledger, books.aha, f"R-3/held/{name}/operators"),
            [*(o.source(2) for o in ops), lang],
        )
        res.held_ops.append(with_ops)
        inv = invent.record_invention(books.aha, f"R-3/held/{name}", base, with_ops)
        if inv:
            res.invented.append(inv)
    return res


ROUND2: Final[dict[str, Any]] = {
    "ladder": "rediscovery-ladder-round-2",
    "plan": "M4-PLAN.md §4 (R-6), version 2.1; D48 (invented Aha)",
    "rungs": [
        {
            "id": "R-6",
            "question": "is the inverse Lambda of the Lefschetz operator algebraic on a simple abelian surface, from "
            "the diagonal and the powers of the polarization",
            "world": "A2: H* = exterior algebra on H^1 of rank 4, declared classes 1, theta, theta^2",
            "language": "diagonal, pullbacks of the declared classes, cup products up to 2 cups",
            "removed": "the Fourier transform, the Poincare class and every operator built on the group law; the "
            "forge knows only the construction 'pull a declared class back along a declared morphism A x A -> A'",
            "expected": "a certified language gap (no term up to 2 cups reaches Lambda); forgeDefinition; the forge, "
            "guided by the dual certificate, choosing the pullback of theta along the group law or the difference; "
            "the extended world admitted; Lambda reached through the new class (Lieberman's ingredient)",
            "success": "the kernel certifies the language gap; the kernel admits the extended world; checkB accepted "
            "on the extended world with a resolving term containing the new class; an invented Aha event recorded",
            "prior_knowledge": "a mirror computation of the ranks (without and with m*theta) was made before "
            "freezing; the forge's choice and the kernel's judgments were not",
        }
    ],
    "attribution": "creative steps counted by the layer that made them (D50); session-model proposals none",
    "status_of_results": "rediscovery of a known result (Lieberman 1968); no claim of novelty",
}


def frozen2() -> dict[str, Any]:
    """The round-2 manifest with its digest."""
    return {**ROUND2, "digest": digest(ROUND2)}


ROUND3: Final[dict[str, Any]] = {
    "ladder": "rediscovery-ladder-round-3",
    "plan": "M4-PLAN.md §4 (R-2, R-4, R-5, R-7, R-8; the demonstrations C-1, C-3, C-4) and §3 M4-8 (K3), version 2.1",
    "rungs": [
        {
            "id": "R-2",
            "question": "over F_p the equation x^2 = d has no solution; does the engine obtain the two roots and their "
            "Frobenius descent without a prewritten extension",
            "pairs": [[7, 3], [11, 2], [13, 5], [19, 2]],
            "controls": [[7, 2], [11, 3]],
            "removed": "the K2 extension F_7[t]/(t^2 - 3) and the kernel judgment quadratic_extension that builds it; "
            "the engine knows only the twist of a nonzero class: one new coordinate whose square is the class",
            "expected": "kummer_class certifies a nonzero class (cech-class, GaiMua.Galois.noRoot_sound); the gate "
            "authorizes twist; the engine writes the algebra by structure constants; the kernel finds it etale "
            "(ALG-027) and checks that t^2 = d and that Frobenius exchanges t and -t; a generated Aha event",
            "success": "for every pair the kernel certifies the class, the twist is authorized, the algebra is etale "
            "and the root checks pass; for every control no obstruction is certified and the gate refuses a twist",
        },
        {
            "id": "R-4",
            "question": "does the tower decompose residue tasks by itself where the local attack alone fails",
            "tasks": {
                "D1": ["n ^ 3 % 9 = 0 ∨ n ^ 3 % 9 = 1 ∨ n ^ 3 % 9 = 8", 9],
                "SQ8": ["n ^ 2 % 8 = 0 ∨ n ^ 2 % 8 = 1 ∨ n ^ 2 % 8 = 4", 8],
                "F11": ["n ^ 5 % 11 = 0 ∨ n ^ 5 % 11 = 1 ∨ n ^ 5 % 11 = 10", 11],
                "Q16": ["n ^ 4 % 16 = 0 ∨ n ^ 4 % 16 = 1", 16],
                "C7": ["n ^ 3 % 7 = 0 ∨ n ^ 3 % 7 = 1 ∨ n ^ 3 % 7 = 6", 7],
            },
            "budget": {"expansions": 8, "kernel_calls": 300, "seconds": 120, "width": 8},
            "removed": "the hand-chosen covers of D1 and D2 of M3.5; Q16 and C7 were never run before freezing",
            "expected": "the local attack on the global statement fails at the budget; L6 certifies a forcing failure; "
            "decomposeBySupport refines only the stages outside the support sieve; L4 glues",
            "success": "for every task the kernel accepts the glued proof and the cover in the record is the one L6 "
            "produced (no stage of the cover chosen outside the tower)",
        },
        {
            "id": "R-5",
            "question": "do the local data at the finite places determine the signature of every rank-2 diagonal form "
            "over Q, and is the product formula the gluing condition that makes them do so",
            "removed": "Hilbert reciprocity as a registered gluing condition; the real place from the cover",
            "expected": "the engine's conjecture pipeline proposes the product formula as the gluing condition (the "
            "sub-conjecture of C-2); the Hilbert symbol and its product formula proved in Lean from Mathlib's "
            "quadratic reciprocity (the M5 base, M4-9); the rank-2 determination theorem proved for all nonzero "
            "integers",
            "success": "the kernel accepts Hilbert reciprocity for all nonzero integers and the rank-2 determination "
            "theorem, axioms within propext, Classical.choice, Quot.sound; the record credits each step to the "
            "layer that made it",
        },
        {
            "id": "R-7",
            "question": "which stalk invariant separates the certified non-separated pairs of rank at least 4",
            "spaces": [
                {"entries": [-1, 1, 2], "rank": 4},
                {"entries": [-3, -1, 1, 3], "rank": 4},
                {"entries": [-1, 1, 2], "rank": 5},
            ],
            "language": "invariants at a place v: the discriminant class, the Hasse invariant, and at the real place "
            "the signature modulo 2^j for j = 1, 2, 3",
            "removed": "nothing (an open rung; the outcome is not known to the engine)",
            "expected": "unknown to the engine; Hasse-Minkowski predicts that no invariant at a finite place separates "
            "a certified pair and that the real signature modulo 8 does",
            "success": "reported as found: every separating invariant with its certificate, and for every invariant "
            "of the language that fails to separate, the certified pair on which it agrees",
        },
        {
            "id": "R-8",
            "question": "is the sign of R for the quadratic residues of F_q, q = 1 (mod 4), (-1)^(n+1) for every "
            "n >= 2 (K4S-C1, status C)",
            "data": "the kernel's counts N(q, n) of the path quadric on the quadratic residues",
            "primes": [5, 13, 17, 29, 37, 41],
            "n": [2, 3, 4, 5, 6, 7, 8],
            "falsify": {"primes": [53, 61, 73], "n": [2, 3, 4, 5, 6, 7, 8, 9]},
            "removed": "nothing (the project's own open conjecture)",
            "expected": "unknown; C1 mining of the receipts for a linear recurrence in n; a closed-form conjecture "
            "with its falsifier; a reduction K4S-C1 <= closed form; an attack on the closed form",
            "success": "reported as found: the conjectures proposed, their falsifier outcomes, the reductions proved "
            "by the kernel, and the standing of K4S-C1 (proved, refuted or open)",
            "prior_knowledge": "before freezing, a mirror computation in the session matched R(q, n) for q in 5, 13, "
            "17, 29, 37, 41 and n = 2..11 with ((q-1)/2)^2 a_(n-1), a_0 = 2, a_1 = -1, "
            "a_(m+1) = -a_m + ((q-1)/4) a_(m-1); the engine's mining, the kernel's judgments and every proof were not",
        },
    ],
    "demonstrations": [
        {
            "id": "C-1",
            "source": "the receipts of R-3 and their span obstructions",
            "conjecture_form": "on every product of projective spaces and curves in a declared family, Lambda lies in "
            "the span of the terms of the promoted exterior-product template",
            "falsify": ["P1xP1", "P2xP1", "P3xP1", "P2xP2", "P3xP2", "P1xP1xP1", "C1xP1", "C1xC1", "C2xP1"],
            "success": "the conjecture, its falsifier outcomes on every world of the family, and its standing",
        },
        {"id": "C-3", "source": "R-8", "success": "the sub-conjectures and reductions of R-8 and their standing"},
        {
            "id": "C-4",
            "source": "the certified language gap of R-6",
            "conjecture_form": "an existence conjecture: on the abelian surface the language extended by one pullback "
            "of a declared class along a morphism A x A -> A reaches Lambda",
            "success": "the conjecture, its resolution on A2 and the comparison with Lieberman (R-6)",
        },
    ],
    "campaigns": [
        {
            "id": "K3",
            "question": "from the point counts of elliptic curves over F_(p^k), which laws does the engine find",
            "curves": "y^2 = x^3 + a x + b over F_p, p in 3, 5, 7, 11, 13, every (a, b) with 4a^3 + 27b^2 != 0",
            "k": [1, 2, 3, 4],
            "expected": "C1 mining of s_k = p^k + 1 - N_k for a linear recurrence; the zeta rationality, the "
            "functional equation and the Hasse bound as conjectures with falsifiers; comparison with the known "
            "theorems (Hasse 1936, Weil 1949)",
            "success": "every count certified by the kernel over a ring the kernel finds to be a field; the "
            "conjectures and their falsifier outcomes reported; status Q against the literature",
        }
    ],
    "arms": [
        {
            "tier": "core engine",
            "local_prover": "Topos-MoE experts: symbolic portfolio, premise index, BFS-Prover-V2-7B "
            "(local receipts only)",
        }
    ],
    "attribution": "creative steps counted by the layer that made them (D50); a proposal of the session model is a "
    "session event, never counted as the engine's emergence (D48)",
    "status_of_results": "R-2, R-4, R-5, C-1, C-4, K3: rediscovery of known results; R-7, R-8, C-3: open, reported as "
    "found; no claim of novelty",
}


def frozen3() -> dict[str, Any]:
    """The round-3 manifest with its digest."""
    return {**ROUND3, "digest": digest(ROUND3)}


# ---------------------------------------------------------------- round 4 (M4.5-6, D51, D52)

ROUND4: dict[str, Any] = {
    "ladder": "rediscovery-ladder-round-4",
    "plan": "M4.5-PLAN.md §2 M4.5-6 (R-10 to R-14) and M4.5-8 (the route-M skeletons in the kernel service)",
    "rungs": [
        {
            "id": "R-10",
            "question": "on a module of weight two whose remainder carries the sign -1, does the kernel service "
            "assemble the effective-module skeleton and obtain the purity bound from the sign alone",
            "instance": "GaiMua.Method.Round4.r10 5 in the world frobenius-module-weight-2",
            "judgment": "method.check amplify.effective-module",
            "success": "Success with the axioms within the admitted three",
        },
        {
            "id": "R-11",
            "question": "on H^1 of y^2 = x^3 + x over F_5 (Frobenius diag(1 + 2i, 1 - 2i), the Rosati adjoint, "
            "F^dagger F = 5), does the positive-involution skeleton give |mu|^2 = 5 for every eigenvalue",
            "instance": "GaiMua.Method.Round4.r11 in the world curve-over-F5",
            "judgment": "method.check positivity.involution",
            "success": "Success with the axioms within the admitted three",
        },
        {
            "id": "R-12",
            "question": "in the version-2 portfolios of the two summits, are the stand-ins certified dead pruned "
            "with kernel-checked no-go theorems while every route stays live",
            "statement": "GaiMua.Method.Summits.pruneLedgers.all GaiMua.Method.PruneLedger.ok = true",
            "judgment": "check, and G-NOGO on the audit",
            "success": "the kernel accepts; every named no-go is a trusted theorem of the audit",
        },
        {
            "id": "R-13",
            "question": "when a role is filled by a weapon card entering as a literature input (E10), is the "
            "conclusion conditional and its closure listed in full",
            "statement": "GaiMua.Method.Round4.r13 (the n-torsion count of an abelian variety, Mumford 1970; the card "
            "GlobalTheory.T.abelianVarietyTorsionCardEqPow of the original, kernel-replayed in M4.5-5)",
            "judgment": "method.closure",
            "success": "the closure lists AbelianTorsionCard with its source and status; the status is not E",
        },
        {
            "id": "R-14",
            "question": "does the multiplicity chain, with the nonvanishing of the auxiliary polynomial, re-derive "
            "the counting step of Stepanov's method (m N <= deg)",
            "instance": "GaiMua.Method.Round4.r14 GaiMua.Method.Round4.toy {0, 1} 2 in the world polynomials-over-Q",
            "judgment": "method.check multiplicity.chain",
            "success": "Success with the axioms within the admitted three",
        },
    ],
    "route_m": [
        {"id": "M-dom", "skeleton": "motivic.domination", "world": "weil-structures-Q2"},
        {"id": "M-lift", "skeleton": "polarization.lift", "world": "real-line"},
        {"id": "M-win", "skeleton": "local.window", "world": "integer-diagonal-forms"},
    ],
    "attribution": "the instances are registry entries written in M4.5 (session); the kernel service assembles "
    "and judges them; no step of this round is counted as the engine's emergence (D48)",
    "status_of_results": "R-10, R-11, R-14: rediscovery of known results (Deligne's amplification in its sign-only "
    "form, Weil's bound for one elliptic curve, Stepanov's counting step); R-12, R-13: judgments of the engine's own "
    "rules; no claim of novelty",
}


def frozen4() -> dict[str, Any]:
    """The round-4 manifest with its digest."""
    return {**ROUND4, "digest": digest(ROUND4)}


# ---------------------------------------------------------------- round 5 (M5, route M; D52, D54; T3-ATTACK-PLAN P1)

ROUND5: dict[str, Any] = {
    "ladder": "rediscovery-ladder-round-5 (route M, on the M5-K kernel and worlds)",
    "plan": "work/m5/T3-ATTACK-PLAN.md P1; work/m5/ROUTE-M.md §5; draft work/m5/ladder-round5.draft.json",
    "rungs": [
        {
            "id": "R-M1",
            "question": "from a certified language gap on a world created from data (A_F, F = q^m, "
            "dimensions 4, 6, 8), does the engine form the motivated closure by declaring Hodge-invariant classes "
            "chosen by the gap's dual vector, until Λ is reached",
            "worlds": ["A_F q=(3,1) m=2", "A_F q=(3,0) m=3", "A_F q=(3,1) m=3", "A_F q=(3,0) m=4"],
            "judgment": "gw_gap, then gw_span on the declared extension (gw.forge_given), degrees 2 to dim-2",
            "success": "in every degree: the base gap is certified, each declared class is a Mumford-Tate invariant of "
            "the world, the extension reaches B (gw_span in-span, b = true), an invention-type Aha is recorded",
        },
        {
            "id": "R-M2",
            "question": "from certified inseparable pairs of diagonal forms, does the C1-C6 pipeline "
            "extract that the local data determine s_minus exactly modulo 4 (mod4_sharp withheld)",
            "judgment": "the C-2 pipeline (cjg_*, determines, determines_mod)",
            "success": "the determination-mod-4 conjecture is mined, survives its falsifiers, and its boundary is found",
        },
        {
            "id": "R-M3",
            "question": "on the Hodge-type form of a product of two surfaces (split part computed exactly "
            "from two Hodge-index forms), does the window give positivity for a block of rank at most 3 with "
            "s_minus divisible by 4",
            "judgment": "check of GaiMua.Base.ModFour.window_definite on the diagonalized integer form",
            "success": "the kernel accepts; the split part is positive by exact inertia",
        },
        {
            "id": "R-M4",
            "question": "does motivic domination (and the product rule) re-derive B on abelian and "
            "product worlds on the graded sparse kernel, in every degree",
            "worlds": ["A3", "A4", "C2xC2", "C2xC2 x A3 (by rule)", "A3 x A4 (by rule)"],
            "judgment": "gw_span with the forge (gw.forge_bdeg), and gw.compose_product",
            "success": "B in every degree; the product by the rule product_B without building the product's ring",
        },
        {
            "id": "R-M5",
            "question": "does the bookkeeping of the reduction to abelian type on Kum2-type and "
            "K3^[2]-type worlds produce the dimension of the abelian varieties it needs",
            "judgment": "engine computation (Kuga-Satake dimension 2^(r-2) of a transcendental lattice of rank r)",
            "success": "a table of required dimensions against the known range of the Hodge conjecture for abelian "
            "varieties (status C where a Q input enters)",
        },
        {
            "id": "R-M6",
            "question": "does the polarization-lift skeleton run on a finite shadow: the split part of a "
            "product of surfaces lifted to characteristic 0 with its Hodge-Riemann form",
            "judgment": "method.check polarization.lift",
            "success": "the kernel accepts",
        },
        {
            "id": "R-M7",
            "question": "one frontier round on each line: G-M4 on stand-ins of a general fourfold, A-M4 on "
            "the arithmetic witnesses of the T3 validation",
            "judgment": "gw_gap, gw_span; hodge_mine inertia",
            "success": "outcomes and certified obstructions recorded as they came out",
        },
    ],
    "attribution": "creative steps by the engine's layers (D50); session proposals are session events (D48)",
    "status_of_results": "rediscoveries of known results unless stated otherwise; no claim of novelty",
}


def frozen5() -> dict[str, Any]:
    """The round-5 manifest with its digest."""
    return {**ROUND5, "digest": digest(ROUND5)}
