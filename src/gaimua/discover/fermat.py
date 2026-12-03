"""Fermat fourfolds by characters (D60, P4.6, item 2: the wall h^{4,0} > 0).

`H⁴_prim(X^4_m) ⊗ ℂ = ⊕_{a ∈ A} V(a)`, `A = {a ∈ (ℤ/m)^6 : a_i ≠ 0, Σ a_i = 0}`, each line of Hodge type `(4 − q, q)` with
`q = Σ ⟨a_i/m⟩ − 1` (Shioda). The inductive structure of Shioda–Katsura makes `X^4_m` birational to a quotient of
`X^2_m × X^2_m` blown up along `X^1_m × X^1_m`: a character `a = (a₀, a₁, a₂ | a₃, a₄, a₅)` comes from
`H²(X²) ⊗ H²(X²)` when `t = a₀ + a₁ + a₂ ≢ 0` (surface characters `(a₀, a₁, a₂, −t)` and `(a₃, a₄, a₅, t)`) and from
`H¹(X¹) ⊗ H¹(X¹)(−1)` (a product of Fermat curves, a surface) when `t ≡ 0`. The engine checks that every character
is covered — a weight-4 bridge of all of `H⁴_prim` to products of Fermat surfaces and curves, hence (inductive structure
again) to products of four Fermat curves, of abelian type with complex multiplication.
"""

from __future__ import annotations

from fractions import Fraction as Fr
from itertools import product
from typing import Any


def characters(m: int, n: int = 4) -> list[tuple[int, ...]]:
    return [a for a in product(range(1, m), repeat=n + 2) if sum(a) % m == 0]


def hodge_q(a: tuple[int, ...], m: int) -> int:
    return int(sum(Fr(x, m) for x in a)) - 1


def decompose(m: int) -> dict[str, Any]:
    A = characters(m)
    hodge: dict[str, int] = {}
    surf = curve = 0
    for a in A:
        q = hodge_q(a, m)
        hodge[f"h{4 - q}{q}"] = hodge.get(f"h{4 - q}{q}", 0) + 1
        t = (a[0] + a[1] + a[2]) % m
        if t:
            b, c = a[:3] + ((-t) % m,), a[3:] + (t,)
            assert all(b) and all(c) and sum(b) % m == 0 and sum(c) % m == 0  # noqa: PT018
            surf += 1
        else:
            curve += 1
    return {
        "m": m,
        "b4_prim": len(A),
        "hodge": dict(sorted(hodge.items())),
        "from_surface_pairs": surf,
        "from_curve_pairs": curve,
        "covered": surf + curve == len(A),
    }


def unit_group(m: int) -> list[int]:
    from math import gcd  # noqa: PLC0415

    return [u for u in range(1, m) if gcd(u, m) == 1]


def galois_orbits(m: int) -> dict[str, Any]:
    """The rational motives M_a = Σ_{b ∈ (ℤ/m)^* a} e_b of the Fermat fourfold X⁴_m (projectors from the action of
    μ_m⁶/μ_m: algebraic, no Hodge conjecture needed). For each orbit: its size (= rank of M_a), and the Hodge types of
    its characters. The engine's criterion for the rank-two route: every orbit has size ≤ 2."""
    A = characters(m)
    U = unit_group(m)
    seen: set[tuple[int, ...]] = set()
    orbits = []
    for a in A:
        if a in seen:
            continue
        orb = sorted({tuple((u * x) % m for x in a) for u in U})
        seen.update(orb)
        orbits.append({"rep": a, "size": len(orb), "types": sorted({hodge_q(b, m) for b in orb})})
    sizes: dict[int, int] = {}
    for o in orbits:
        sizes[o["size"]] = sizes.get(o["size"], 0) + 1
    rank1 = [o for o in orbits if o["size"] == 1]
    return {
        "m": m,
        "phi": len(U),
        "orbits": len(orbits),
        "size_counts": sizes,
        "max_size": max(sizes),
        "rank_two_route": max(sizes) <= 2,
        "rank_one_types": sorted({tuple(o["types"]) for o in rank1}),
        "h40_orbit": next((o for o in orbits if 0 in o["types"]), None),
    }
