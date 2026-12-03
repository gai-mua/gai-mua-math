"""The Voevodsky decomposition calculus (E29, plan v9 L7).

These are the decomposition formulas of `DM(k)`, applied to the Betti and Hodge realizations:
* projective space: `M(Pⁿ) = ⊕_{i≤n} ℤ(i)[2i]`;
* Künneth: `M(X × Y) = M(X) ⊗ M(Y)`;
* the projective bundle formula;
* the blow-up formula `M(Bl_Z X) = M(X) ⊕ ⊕_{i=1}^{c−1} M(Z)(i)[2i]`, with `c` the codimension of `Z`.

Some mechanisms of the engine are instances of these formulas:
* `blowup` (`LevelTwo.blowup_surface_A4`): `X ⊂ P¹ × M` of degree `(1, D′)` is `Bl_S M`, `S` the complete
  intersection of two divisors of degree `D′`;
* `level-0`: `M(X)` agrees with the ambient up to degree 4;
* the products.

`rederive_blowups` recomputes, for every `blowup` family of the universe, `b₄(X) = b₄(M) + b₂(S)` and
`h^{3,1}(X) = p_g(S)` from the formula. It compares the result with `χ_top` and `hodge4`, which are independent
computations. `p_g(S)` comes from Noether's formula: `χ(O_S) = (K_S² + e(S))/12`, `q = 0`.
"""

from __future__ import annotations

from typing import Any

from gaimua.discover import intersect as I
from gaimua.discover import universe as U


def betti_product(dims: tuple[int, ...]) -> list[int]:
    b = [1]
    for n in dims:
        f = [1 if i % 2 == 0 and i <= 2 * n else 0 for i in range(2 * n + 1)]
        out = [0] * (len(b) + len(f) - 1)
        for i, x in enumerate(b):
            for j, y in enumerate(f):
                out[i + j] += x * y
        b = out
    return b


def surface_invariants(dims: tuple[int, ...], Dp: tuple[int, ...]) -> dict[str, int]:
    """The complete intersection surface `S = D′ ∩ D′` in the fourfold `M = Π P^{n_i}`."""
    e = I.chi_top(dims, [Dp, Dp])
    K = {tuple(1 if j == i else 0 for j in range(len(dims))): 2 * Dp[i] - (dims[i] + 1) for i in range(len(dims))}
    K = {k: v for k, v in K.items() if v}
    K2 = I.integral(dims, [Dp, Dp], I._mul(K, K, dims))
    chiO = (K2 + e) // 12
    assert (K2 + e) % 12 == 0, (dims, Dp, K2, e)
    return {"e": e, "b2": e - 2, "K2": K2, "pg": chiO - 1}


def rederive_blowups(max_deg: int = 6) -> dict[str, Any]:
    tot = ok = 0
    bad = []
    for f in U.enumerate_universe(max_deg):
        dims, D = f["dims"], f["deg"]
        rec = U.classify(dims, D)
        if rec["mechanism"] != "blowup":
            continue
        i = next(k for k, (n, d) in enumerate(zip(dims, D, strict=True)) if n == 1 and d == 1)
        md = tuple(x for k, x in enumerate(dims) if k != i)
        Dp = tuple(x for k, x in enumerate(D) if k != i)
        s = surface_invariants(md, Dp)
        b4 = betti_product(md)[4] + s["b2"]
        h31 = s["pg"]
        tot += 1
        good = b4 == rec["b4"] and h31 == rec["h31"]
        ok += good
        if not good:
            bad.append((dims, D, b4, rec["b4"], h31, rec["h31"]))
    return {"blowup_families": tot, "rederived": ok, "bad": bad[:10]}


__all__ = ["betti_product", "rederive_blowups", "surface_invariants"]
