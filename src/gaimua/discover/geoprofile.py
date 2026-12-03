"""The geometric summit as a knowledge profile (plan v16.1 Y8.3, v16.2 Z4): T3-specific.

The summits G2 and G3 are the Lefschetz standard conjecture B in degrees 2 and 3 for fourfolds (Statements.lean).
For each member of the benchmark universe (hypersurfaces in products of projective spaces, `universe`), the leaves are
`B2` and `B3`. Channels:
* `lefschetz-hyperplane` — X ample in P = ∏ Pⁿⁱ (every multidegree entry positive): H^k(X) ≅ H^k(P) for k < 4
  (Lefschetz hyperplane theorem), so H² is spanned by divisor classes and H³ = 0; B in degree 2 holds when H² is
  spanned by divisors and L² maps them onto H⁶ (Kleiman 1968, Prop. 2.3), and B in degree 3 is vacuous;
* `kunneth-projective` — a zero entry means X = P^{n_i} × Y with Y a hypersurface in the other factors; B is stable
  under products (Kleiman), and for the factor P^{n_i} it holds; the leaf moves to Y (a transport: the same
  question for a variety of smaller dimension, recorded as such).
Leaves no channel decides stay residual, with the reason.
"""

from __future__ import annotations

from typing import Any

from gaimua.discover import knowledge as KN

LIT_LHT = (
    "Lefschetz hyperplane theorem (H^k(X) ≅ H^k(P) for k < dim X, X ample in P) and Kleiman 1968, Prop. 2.3 "
    "(B in degree i holds when H^i is spanned by algebraic classes and L^{n−i} maps them onto H^{2n−i})"
)


def member(f: dict[str, Any]) -> dict[str, Any]:
    dims, deg = f["dims"], f["deg"]
    K = KN.Knowledge(f"geo{dims}{deg}", "B2")
    for leaf in ("B2", "B3"):
        K.add_leaf(KN.Leaf(leaf, [True, False], kind=f"lefschetz-B:{leaf}"))
    ample = all(d > 0 for d in deg)
    if ample:
        for leaf in ("B2", "B3"):
            K.decide(leaf, True, LIT_LHT, "Lit", "lefschetz-hyperplane")
        verdict = "decided"
    else:
        rest = [(n, d) for n, d in zip(dims, deg, strict=True) if d > 0]
        for leaf in ("B2", "B3"):
            K.leaves[leaf].status = "residual"
            K.leaves[leaf].certificates.append(
                {
                    "channel": "kunneth-projective",
                    "kind": f"X = (projective factors) × Y, Y in {rest}; B for X reduces "
                    "to B for Y in lower dimension (transport, ΔH = 0)",
                }
            )
        verdict = "transported"
    return {
        "dims": list(dims),
        "deg": list(deg),
        "verdict": verdict,
        "leaves": {k: (lf.status, lf.value) for k, lf in K.leaves.items()},
    }


def leaf_map(max_deg: int = 6) -> dict[str, Any]:
    from gaimua.discover import universe as U  # noqa: PLC0415

    rows = [member(f) for f in U.enumerate_universe(max_deg)]
    out: dict[str, int] = {}
    for r in rows:
        out[r["verdict"]] = out.get(r["verdict"], 0) + 1
    return {
        "members": len(rows),
        "verdicts": out,
        "transported": [r for r in rows if r["verdict"] != "decided"][:10],
        "frontier": "outside the benchmark: fourfolds with h^{2,0} > 0 (C-BRIDGE-G) and H³ not of level 1",
    }


LIT = {
    "surfaces": "B holds in dimension ≤ 2 (Lieberman 1968; Kleiman 1968 §2)",
    "products": "B is stable under products (Kleiman 1968, Prop. 2.3 and §2A; Kleiman 1994, Thm 4-1)",
    "abelian": "B holds for abelian varieties (Lieberman 1968)",
    "k3n": "B holds for varieties of K3^[n] type (Charles–Markman 2013)",
    "kummer": "B holds in degrees 2 and 3 for every variety of generalized Kummer deformation type (Foster, Eur. J. "
    "Math. 10 (2024), arXiv:2303.14327), and in all degrees in dimension 4d (Foster, arXiv:2512.04114)",
    "hyperplane": "B is stable under products and smooth hyperplane sections (Kleiman 1968, §2A; as cited in "
    "arXiv:math/0703005, Introduction)",
}


def expanded_universe() -> list[dict[str, Any]]:
    """Fourfold types beyond the benchmark with h^{2,0} > 0, each with the channel that decides B2 and B3 or the
    residual. The literature nodes are recorded with their sources (verified online 2026-11-26)."""
    rows = [
        {
            "type": "S1 × S2, surfaces with p_g > 0 (K3 × K3, A × A, K3 × S_gen)",
            "h20": "> 0",
            "channel": "products + surfaces",
            "lit": [LIT["products"], LIT["surfaces"]],
            "verdict": "decided",
        },
        {"type": "abelian fourfold", "h20": "6", "channel": "abelian", "lit": [LIT["abelian"]], "verdict": "decided"},
        {
            "type": "K3^[2]-type hyperkähler (Fano of cubic fourfolds, double EPW sextics)",
            "h20": "1",
            "channel": "k3n",
            "lit": [LIT["k3n"]],
            "verdict": "decided",
        },
        {
            "type": "Kum²-type hyperkähler",
            "h20": "1",
            "channel": "kummer",
            "lit": [LIT["kummer"]],
            "verdict": "decided",
        },
        {
            "type": "C1 × C2 × S (curves and a surface)",
            "h20": "> 0",
            "channel": "products + surfaces",
            "lit": [LIT["products"], LIT["surfaces"]],
            "verdict": "decided",
        },
        {
            "type": "smooth ample divisor in S × P³ or in a product of surfaces and curves",
            "h20": "> 0",
            "channel": "hyperplane section of a variety with B",
            "lit": [LIT["hyperplane"]],
            "verdict": "decided (secondary citation; Kleiman 1968 §2A not read in the original)",
        },
        {
            "type": "non-isotrivial K3-fibred fourfold over a surface",
            "h20": "≥ 1",
            "channel": None,
            "lit": [],
            "verdict": "residual: needs an algebraic bridge of the transcendental H² "
            "(C-BRIDGE-G; Kuga–Satake in families is not known to be algebraic)",
        },
        {
            "type": "fourfold with h^{2,0} > 0 and ρ = 1 not of K3^[2], Kum², abelian or product type",
            "h20": "> 0",
            "channel": None,
            "lit": [],
            "verdict": "residual: C-BRIDGE-G",
        },
    ]
    return rows


__all__ = ["LIT", "expanded_universe", "leaf_map", "member"]
