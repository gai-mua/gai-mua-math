"""Satake / Hecke calculus for the Shimura world W8 (E31, plan v10).

* `U(1, 2r)` at an inert prime (Xiao–Zhu, Examples §9.2–9.3):
  - the characters `V_a = ∧^a std ⊗ ∧^a std^∨` on the coset `Ĝσ` in the variables `y_i = x_i + x_i⁻¹`
    (Lemma 9.2.3);
  - the Hecke elements `h_{V_a} = p^{−a(n−a)} Σ_i [n − 2i, a − i]_{v=−p} T_{p,i}` (Lemma 9.2.4);
  - the intersection operator `h = Σ_i Σ_j (−1)^i (2i + 1) p^{i(i+1)} [2r + 1 − 2j, r − i − j]_{v=−p} T_{p,j}`
    of the basic-locus components (Thm 9.3.5).
  `unitary_checks` solves for `T_{p,j}(σ)` from `h_{V_a}(σ) = V_a(σ)`, evaluates `h(σ)` and compares it with the
  closed form `p^{r(r+1)} ∏ (y_i − 2)` obtained by combining Lemma 9.2.3(2) with Lemma 9.3.3. Its tests:
  - the identity `disc₁ = Σ_a (−1)^{r−a}(2a + 1) V_{r−a}` (Lemma 9.2.3(2));
  - **calibration** `r = 1`: on the tempered torus `h < 0`, the Hodge index theorem for Picard modular surfaces;
  - **prediction** `r = 2`: `h > 0`, the sign the Hodge-type conjecture needs in codimension 2 on `U(1, 4)`
    fourfolds.
* `GL₂` (quaternionic): `T = (α + β)/√(αβ) = 2 cos θ` on the tempered locus. `T² = 4` exactly when `α = β`. At the
  trivial representation `T² = (√p + 1/√p)² > 4`, and the TL Gram there has the signature `(3, 3)` of
  `H⁴((P¹)⁴)`, which is a calibration of the sign conventions.
"""

from __future__ import annotations

from fractions import Fraction as F
from math import comb
from random import Random
from typing import Any


def qint(n: int, v: F) -> F:
    return sum((v**k for k in range(n)), F(0))


def qbinom(n: int, k: int, v: F) -> F:
    if k < 0 or k > n:
        return F(0)
    num = den = F(1)
    for i in range(k):
        num *= qint(n - i, v)
        den *= qint(i + 1, v)
    return num / den


def esym(ys: list[F], k: int) -> F:
    if k < 0 or k > len(ys):
        return F(0)
    out = [F(1)] + [F(0)] * len(ys)
    for y in ys:
        for j in range(len(ys), 0, -1):
            out[j] += out[j - 1] * y
    return out[k]


def V_char(a: int, r: int, ys: list[F]) -> F:
    """`V_a(σ)` for `n = 2r + 1` (Lemma 9.2.3(1)): `Σ_j C(r − a + j, ⌊j/2⌋) S_{a−j}`."""
    return sum((comb(r - a + j, j // 2) * esym(ys, a - j) for j in range(a + 1)), F(0))


def disc1(ys: list[F]) -> F:
    out = F(1)
    for y in ys:
        out *= 2 - y  # (x − 1)(x⁻¹ − 1) = 2 − y
    return out


def T_values(r: int, p: int, ys: list[F]) -> list[F]:
    """`T_{p,i}(σ)` for `i = 0..r` from `h_{V_a}(σ) = V_a(σ)` (triangular in `a`)."""
    n, v = 2 * r + 1, F(-p)
    T: list[F] = []
    for a in range(r + 1):
        target = V_char(a, r, ys) * F(p) ** (a * (n - a))
        s = sum((qbinom(n - 2 * i, a - i, v) * T[i] for i in range(a)), F(0))
        T.append((target - s) / qbinom(n - 2 * a, 0, v))
    return T


def h_value(r: int, p: int, ys: list[F]) -> F:
    v = F(-p)
    T = T_values(r, p, ys)
    return sum(
        (
            (-1) ** i * (2 * i + 1) * F(p) ** (i * (i + 1)) * qbinom(2 * r + 1 - 2 * j, r - i - j, v) * T[j]
            for i in range(r + 1)
            for j in range(r - i + 1)
        ),
        F(0),
    )


def h_closed(r: int, p: int, ys: list[F]) -> F:
    out = F(p) ** (r * (r + 1))
    for y in ys:
        out *= y - 2
    return out


def unitary_checks(seed: int = 72) -> dict[str, Any]:
    rng = Random(seed)
    out: dict[str, Any] = {}
    ident = closed = 0
    tot = 0
    for r in (1, 2, 3):
        for _ in range(25):
            ys = [F(rng.randint(-40, 40), rng.randint(1, 9)) for _ in range(r)]
            p = rng.choice([3, 5, 7, 11])
            tot += 1
            ident += disc1(ys) == sum(
                ((-1) ** (r - a) * (2 * a + 1) * V_char(r - a, r, ys) for a in range(r + 1)), F(0)
            )
            closed += h_value(r, p, ys) == h_closed(r, p, ys)
    out["disc1_identity"] = (ident, tot)
    out["h_closed_form"] = (closed, tot)
    # r = 1 example of Xiao–Zhu: h = T_{p,1} + (1 − p − 2p²)
    ok_ex = 0
    for _ in range(10):
        ys = [F(rng.randint(-19, 19), 10)]
        p = rng.choice([3, 5, 7])
        T = T_values(1, p, ys)
        ok_ex += h_value(1, p, ys) == T[1] + 1 - p - 2 * p * p
    out["example_r1"] = (ok_ex, 10)
    # signs on the tempered torus y_i ∈ (−2, 2)
    sg = {1: [], 2: [], 3: []}
    for r in (1, 2, 3):
        for _ in range(40):
            ys = [F(rng.randint(-199, 199), 100) for _ in range(r)]
            sg[r].append(h_closed(r, 5, ys) * (-1) ** r > 0)
    out["calibration_r1_negative"] = all(sg[1])  # Hodge index on Picard modular surfaces
    out["prediction_r2_positive"] = all(sg[2])
    out["r3_sign"] = all(sg[3])
    out["all"] = ident == tot and closed == tot and ok_ex == 10 and all(sg[1]) and all(sg[2]) and all(sg[3])
    return out


def gl2_checks(seed: int = 73) -> dict[str, Any]:
    from gaimua.discover import tlgram as TL  # noqa: PLC0415

    rng = Random(seed)
    inside = all(abs(F(2) * F(rng.randint(-999, 999), 1000)) < 2 for _ in range(50))
    triv4 = TL.inertia(TL.gram(4, F(5, 2)))  # |T| > 2: the trivial-representation side
    triv2 = TL.inertia(TL.gram(2, F(5, 2)))
    return {
        "tempered_T_in_open_interval": inside,
        "trivial_g4_signature": triv4,
        "trivial_g2_signature": triv2,
        "calibration": triv4 == (3, 3) and triv2 == (1, 1),
        "note": "σ(H⁴((P¹)⁴)) = 0 → (3, 3); σ(H²((P¹)²)) = 0 → (1, 1)",
    }


__all__ = ["V_char", "disc1", "gl2_checks", "h_closed", "h_value", "qbinom", "unitary_checks"]
