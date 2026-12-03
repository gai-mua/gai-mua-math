"""The Shimura world constructor (E32) and the genericity / density engine (E33) of plan v10.

E32 lists Shimura data at an inert prime whose special fibre is a fourfold with a middle-dimensional basic locus:
* `dim Sh = a·b` for `U(a, b)`, and `g` for a quaternionic variety over a degree-`g` field;
* the space `V_μ^{Tate}` spanned by the weights `λ` of `V_μ` with `λ + σλ` central:
  - for `U(a, b)` with `n = a + b`, these are the `a`-subsets `I` of `{1..n}` stable under `i ↦ n + 1 − i`;
  - for `Res_{F/ℚ} GL₂` with `p` inert, these are the sign vectors with `g/2` plus signs;
* the Xiao–Zhu criterion: the basic locus is middle-dimensional exactly when `V_μ^{Tate} ≠ 0`. For the unitary
  case the engine also compares the result with the known dimension of the supersingular locus.
Each instance records its intersection model (TL Gram / scalar Hecke operator / to be computed) and its status.

E33: when is `α/β` a root of unity? Write `t² = 2 + ζ + ζ⁻¹` with `ζ = α/β`, so `t² ∈ E_π` (totally real of degree
`e`). Then `ζ` has order `n` with `φ(n)/2 ≤ e`: a finite list of `n`, so finitely many values of `t²`. By Sato–Tate
for non-CM Hilbert eigenforms (Barnet-Lamb–Gee–Geraghty), each value has density 0 among the inert primes. For a CM
form, `α/β = −1` (`t = 0`) at the primes inert in the CM field: flagged.
"""

from __future__ import annotations

from itertools import combinations, product
from math import comb, gcd
from typing import Any


def phi(n: int) -> int:
    return sum(1 for k in range(1, n + 1) if gcd(k, n) == 1)


def unitary_tate_dim(a: int, b: int) -> int:
    n = a + b
    return sum(1 for I in combinations(range(1, n + 1), a) if set(I) == {n + 1 - i for i in I})


def quaternionic_tate_dim(g: int) -> int:
    return sum(1 for s in product((1, -1), repeat=g) if sum(s) == 0)


def supersingular_dim_unitary(a: int, b: int) -> int | None:
    """Known dimensions of the supersingular locus at an inert prime: `GU(1, n−1)`: `⌊(n − 1)/2⌋`
    (Vollaard–Wedhorn); `GU(2, 2)`: 2 (Howard–Pappas)."""
    n = a + b
    if min(a, b) == 1:
        return (n - 1) // 2
    if (a, b) == (2, 2):
        return 2
    return None


def fourfold_instances() -> list[dict[str, Any]]:
    out = []
    g = 4
    out.append(
        {
            "id": "W8a",
            "group": "Res_{F/ℚ} B^× (F totally real quartic, p inert, B split at ∞)",
            "dim": g,
            "tate_dim": quaternionic_tate_dim(g),
            "expected": comb(g, g // 2),
            "basic_dim": g // 2,
            "middle": True,
            "model": "periodic TL Gram G₂(t), t² = (α + β)²/αβ (Tian–Xiao Thm 4.3)",
            "status": "closed (C): w8a_pos",
        }
    )
    for a, b in ((1, 4), (2, 2)):
        td = unitary_tate_dim(a, b)
        ss = supersingular_dim_unitary(a, b)
        out.append(
            {
                "id": "W8b" if (a, b) == (1, 4) else "W8c",
                "group": f"GU({a}, {b}) (p inert in E)",
                "dim": a * b,
                "tate_dim": td,
                "basic_dim": ss,
                "middle": td > 0 and ss == a * b // 2,
                "model": (
                    "scalar h(σ) = p⁶ ∏ (y_i − 2) (Xiao–Zhu Thm 9.3.5)"
                    if (a, b) == (1, 4)
                    else "2 × 2 Xiao–Zhu pairing (not computed in this version)"
                ),
                "status": "closed (C): w8b_pos" if (a, b) == (1, 4) else "open: pairing to compute",
            }
        )
    return out


def density(e: int) -> dict[str, Any]:
    ns = [n for n in range(1, 8 * e + 10) if phi(n) // 2 <= e or phi(n) <= 2]
    return {
        "coefficient_degree": e,
        "root_orders": ns,
        "finite": True,
        "statement": "the inert primes where α_π/β_π is a root of unity have density 0 for non-CM π "
        "(Sato–Tate, BLGG 2011); CM π: α/β = −1 at the primes inert in the CM field",
    }


def checks() -> dict[str, Any]:
    inst = fourfold_instances()
    crit = []
    for a, b in ((1, 2), (1, 4), (1, 6), (2, 2), (1, 3), (1, 5)):
        td = unitary_tate_dim(a, b)
        ss = supersingular_dim_unitary(a, b)
        crit.append(
            {"sig": (a, b), "tate_dim": td, "ss_dim": ss, "agrees": (td > 0) == (ss is not None and 2 * ss == a * b)}
        )
    quat = [
        {"g": g, "tate_dim": quaternionic_tate_dim(g), "binom": comb(g, g // 2) if g % 2 == 0 else 0}
        for g in (2, 3, 4, 5, 6)
    ]
    return {
        "instances": inst,
        "criterion": crit,
        "quaternionic": quat,
        "all": (
            all(c["agrees"] for c in crit)
            and all(q["tate_dim"] == q["binom"] for q in quat)
            and inst[0]["tate_dim"] == 6
            and inst[1]["tate_dim"] == 1
            and inst[2]["tate_dim"] == 2
        ),
        "density": [density(e) for e in (1, 2, 4)],
    }


def classify_fourfolds() -> list[dict[str, Any]]:
    """E39 (plan v12): the compact Shimura fourfolds at inert-type primes with a middle-dimensional basic locus, and
    their status in the catalogue. The source of each Tate theorem is listed; published ones are Lit."""
    rows = [
        {
            "id": "W8a",
            "datum": "Res_{F/Q} B^×, [F : Q] = 4, p inert",
            "tate_source": "Tian–Xiao, Duke 2019 (Lit)",
            "pairing": "periodic TL Gram G₂(t)",
            "ugp": "u10-TL",
            "status": "E-conditional",
        },
        {
            "id": "W8b",
            "datum": "GU(D, *) Kottwitz, signature (1, 4), p inert in E",
            "tate_source": "Xiao–Zhu (preprint)",
            "pairing": "scalar p⁶ ∏(y_i − 2)",
            "ugp": "u10-U",
            "status": "C",
        },
        {
            "id": "W8c",
            "datum": "Res_{F/Q} PSO(V), V of signature (2, 4) at one place, V_v non-split",
            "tate_source": "Xiao–Zhu (preprint)",
            "pairing": "c ∏(2 ± y_j)",
            "ugp": "u10-SO",
            "status": "C",
        },
        {
            "id": "W8e",
            "datum": "G(U(1, 2) × U(2, 1)), F real quadratic, p inert in F, split in E₀",
            "tate_source": "Helm–Tian–Xiao, Algebra Number Theory 11 (2017) (Lit)",
            "pairing": "HTX Thm 6.8: (−1)^{n−1} M′(σ), det = ∏|λ_i − λ_j|²",
            "ugp": "u10-HTX",
            "status": "C",
        },
        {
            "id": "W8d",
            "datum": "finite quotients of W8a",
            "tate_source": "descent",
            "pairing": "—",
            "ugp": "—",
            "status": "E-conditional",
        },
        {
            "id": "W8p",
            "datum": "products of two Shimura surfaces at primes inert in both (generic, no cross Tate class)",
            "tate_source": "split Künneth classes",
            "pairing": "NS ⊗ NS",
            "ugp": "Hodge index ⊗ Hodge index",
            "status": "covered by the existing split-product chain (Products.split_hodge)",
        },
    ]
    dims = {"W8a": 4, "W8b": 4, "W8c": 4, "W8e": 2 + 2}
    for r in rows:
        r["dim"] = dims.get(r["id"], 4)  # pyright: ignore[reportArgumentType]
    return rows


__all__ = ["checks", "classify_fourfolds", "density", "fourfold_instances", "quaternionic_tate_dim", "unitary_tate_dim"]
