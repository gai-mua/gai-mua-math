"""The indeterminacy calculus (E28, plan v9 L6): the minimal missing datum of a residual.

IUT's multiradial principle, taken as method only: compare only what passes through the links of the problem, and
name the indeterminacy. The links here are:
* the lift to characteristic 0 and the specialization;
* the family monodromy.
What passes through them: the discriminant and the spinor norm (square classes, indeterminacy `ℚ^{×2}`), the Hodge
numbers of the lift, and the Frobenius polynomial.

Given the Tate structure of the vanishing part of `H⁴`, `missing_datum` says which law closes it, or what is missing
when nothing does:
* the multiplicities `a`, `b` of the eigenvalues `+1`, `−1`;
* for each other root of unity of order `m`, the multiplicity `k` of its `ℚ(ζ_m)`-isotypic block;
* `supply`: an explicit algebraic supply, such as End-type, abelian-type with a liftable correspondence, or
  generators of the whole Tate space.

The missing data are, in the language of the Milnor conjecture (Orlov–Vishik–Voevodsky, `Iⁿ/Iⁿ⁺¹ ≅ Hⁿ(ℚ, ℤ/2)`):
* `e₂` at named places (a Hasse symbol: at bad primes or at `p`);
* `e₃` at `∞` (no finite place sees it: rank ≥ 4);
* archimedean signs at the real places of `ℚ(ζ_m)⁺` (only their product is local);
* positions (multiplicity spaces).
"""

from __future__ import annotations

from math import gcd
from typing import Any


def phi(m: int) -> int:
    return sum(1 for k in range(1, m + 1) if gcd(k, m) == 1)


def missing_datum(a: int, b: int, others: dict[int, int] | None = None, supply: str | None = None) -> dict[str, Any]:
    """Legacy (v13.1 diagnostic; v16.1 decides leaves in knowledge.py)."""
    others = others or {}
    if supply:
        return {"closed": True, "law": f"supply: {supply}", "missing": []}
    missing: list[str] = []
    laws: list[str] = []
    if a + b == 0:
        laws.append("vacuous ±1 part")
    elif (a, b) in ((1, 0), (0, 1)):
        laws.append("rank-one (T2-A-25)")
    elif (a, b) == (1, 1):
        laws.append("spinor (T2-A-54)")
    else:
        for mult, name in ((a, "+1"), (b, "−1")):
            if mult >= 4:
                missing.append(f"e₃ at ∞ of the {name}-eigenspace (rank {mult} ≥ 4: no finite datum, T2-A-29)")
            elif mult >= 2:
                missing.append(f"e₂ (Hasse symbol) of the {name}-eigenspace at the bad primes and at p (rank {mult})")
            elif mult == 1:
                laws.append(f"{name}-line: square class by the spinor / discriminant formulas")
    for m, k in sorted(others.items()):
        r = phi(m) // 2  # real places of ℚ(ζ_m)⁺
        if k >= 2:
            missing.append(f"Hermitian signatures of the multiplicity space of ζ_{m} (k = {k}; T2-A-33)")
        elif r == 1:
            laws.append(
                f"ζ_{m}: rank-one Hermitian block over an imaginary quadratic field, decided by local data "
                f"(BlockSite.hermitian_rank_one_sign; Hilbert symbols at listed primes)"
            )
        else:
            missing.append(
                f"archimedean signs at the {r} real places of ℚ(ζ_{m})⁺; only their product is local "
                f"(the CM wall, T2-A-24)"
            )
    return {"closed": not missing, "law": "; ".join(laws) if laws else "—", "missing": missing}


_SELF_CHECK_CASES = [
    ((0, 0, {}, None), True),
    ((1, 0, {}, None), True),
    ((0, 1, {}, None), True),
    ((1, 1, {}, None), True),
    ((2, 0, {}, None), False),
    ((4, 0, {}, None), False),
    ((0, 0, {3: 1}, None), True),
    ((0, 0, {4: 1}, None), True),
    ((0, 0, {5: 1}, None), False),
    ((0, 0, {3: 2}, None), False),
    ((5, 3, {7: 2}, "End-type (T2-A-35)"), True),
    ((1, 1, {12: 1}, None), False),
]


def self_check() -> dict[str, Any]:
    res = [(c, missing_datum(*c)["closed"] == want) for c, want in _SELF_CHECK_CASES]
    return {"cases": len(res), "agree": sum(ok for _, ok in res), "failures": [c for c, ok in res if not ok]}


__all__ = ["missing_datum", "phi", "self_check"]
