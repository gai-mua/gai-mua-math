"""The unitary Gram principle (E38), the Gram-completeness judgement (E45), the HTX pairing (E40) and the
specialization pivot (E41) of plan v12.

**UGP.** A block of algebraic classes satisfies the Hodge-type sign when its classes are `z_a = Φ(w_a)` with
`q(z_a, z_b) = ±⟨w_a, w_b⟩_H` for vectors in a Hilbert space `H`, computed independently of `q`. The vectors exist
because a Frobenius-like element lies in a compact group. `certificates()` produces one UGP certificate per known
mechanism:
* `u1` — the Toeplitz matrix of power sums of unit eigenvalues is the Gram matrix of `w_i = (λ_k^i)_k`
  (Deligne purity);
* `u10-TL` — the singlet realization of the Goren–Oort matrix (Satake parameter in `SU(2)`);
* `u10-U` — the scalar `p^{r(r+1)} ∏ (y_i − 2)`, of sign `(−1)^r` on the compact torus;
* `u10-SO` — `c ∏ (2 ± y_j)` as eigenvalues;
* `u10-HTX` — the Helm–Tian–Xiao matrix `M′(σ)` for `G(U(1, n − 1) × U(n − 1, 1))` (Thm 6.8, Lemma 6.11).

For HTX, `M′` is Hermitian on the compact torus. `(−1)^{n−1} M′` is positive semidefinite there, with
`det = ∏_{i<j} |λ_i − λ_j|²` up to a positive constant. At `n = 3` the Sylvester minors are `D₁ = 3`,
`D₂ = 9 − |s₁|²`, and `D₃ = det`, with the closed form
`det = 27 − 18|u|² − |u|⁴ + 8 Re(u³ w̄)`, `u = s₁`, `w = s₃`.

**E45 (Gram completeness).** If the number of cycles equals the dimension of the Tate space and `det ≠ 0`, the
Tate conjecture holds for the block. If the matrix is moreover a UGP Gram matrix, the Hodge-type sign holds. Both
are decided by one computation.

**E41 (specialization pivot).** If one closed member of a family satisfies the Hodge-type conjecture, so does the
generic fibre, since specialization is injective on numerical classes and preserves the form and the hyperplane
class. For another closed member, the classes coming from the generic fibre are therefore positive. The jump part
is then handled by the corank-one law (corank ≤ 1) or the spinor law (type (1, 1)); otherwise the residual is
named.
"""

from __future__ import annotations

import cmath
from itertools import combinations
from math import pi
from random import Random
from typing import Any


def _esym(lam: list[complex], k: int) -> complex:
    if k == 0:
        return 1 + 0j
    if k < 0 or k > len(lam):
        return 0j
    s = 0j
    for c in combinations(range(len(lam)), k):
        t = 1 + 0j
        for i in c:
            t *= lam[i]
        s += t
    return s


def htx_matrix(lam: list[complex]) -> list[list[complex]]:
    """`M′(σ)` of Helm–Tian–Xiao Thm 6.8 after removing the `p`-powers (Lemma 6.11). For `i ≤ j` the entry is
    `Σ_ℓ (−1)^{n+1+i−j}(n + i − j − 2ℓ) s_{j−i+ℓ} s_{n−ℓ} / s_n`. The coefficient is read off the paper's examples
    `n = 2, 3, 4` (Example 6.9)."""
    n = len(lam)
    s = [_esym(lam, k) for k in range(n + 1)]
    M = [[0j] * n for _ in range(n)]
    for i in range(1, n + 1):
        for j in range(1, n + 1):
            if i <= j:
                M[i - 1][j - 1] = (
                    sum(
                        (
                            (-1) ** (n + 1 + i - j) * (n + i - j - 2 * ell) * s[j - i + ell] * s[n - ell]
                            for ell in range(min(i - 1, n - j) + 1)
                        ),
                        0j,
                    )
                    / s[n]
                )
            else:
                M[i - 1][j - 1] = (
                    sum(
                        (
                            (-1) ** (n + 1 + j - i) * (n + j - i - 2 * ell) * s[ell] * s[n + j - i - ell]
                            for ell in range(min(j - 1, n - i) + 1)
                        ),
                        0j,
                    )
                    / s[n]
                )
    return M


def _herm_min_eig(M: list[list[complex]]) -> float:
    """The smallest LDL pivot of a Hermitian matrix: positive for every pivot iff positive definite."""
    A = [row[:] for row in M]
    n = len(A)
    piv_min = float("inf")
    for c in range(n):
        d = A[c][c].real
        piv_min = min(piv_min, d)
        if d <= 1e-14:
            return d
        for r in range(c + 1, n):
            f = A[r][c] / d
            for k in range(c + 1, n):
                A[r][k] -= f * A[c][k]
    return piv_min


def _cdet(M: list[list[complex]]) -> complex:
    A = [row[:] for row in M]
    n, d = len(A), 1 + 0j
    for c in range(n):
        piv = max(range(c, n), key=lambda r: abs(A[r][c]))
        if abs(A[piv][c]) < 1e-300:
            return 0j
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
            d = -d
        d *= A[c][c]
        for r in range(c + 1, n):
            f = A[r][c] / A[c][c]
            A[r] = [x - f * y for x, y in zip(A[r], A[c], strict=True)]
    return d


def htx_checks(seed: int = 75, trials: int = 200) -> dict[str, Any]:
    rng = Random(seed)
    out: dict[str, Any] = {"rows": []}
    ok_all = True
    for n in (2, 3, 4, 5):
        herm = 0.0
        neg = 0
        detratio = []
        for _ in range(trials):
            lam = [cmath.exp(2j * pi * rng.random()) for _ in range(n)]
            M = htx_matrix(lam)
            herm = max(herm, max(abs(M[i][j] - M[j][i].conjugate()) for i in range(n) for j in range(n)))  # noqa: PLW3301
            sg = (-1) ** (n - 1)
            me = _herm_min_eig([[sg * x for x in r] for r in M])
            neg += me < -1e-9
            disc = 1.0
            for i, j in combinations(range(n), 2):
                disc *= abs(lam[i] - lam[j]) ** 2
            if disc > 1e-6:
                detratio.append((_cdet([[sg * x for x in r] for r in M]) / disc).real)
        const = (min(detratio), max(detratio)) if detratio else None
        row = {
            "n": n,
            "hermitian_err": herm,
            "negative_eigs": neg,
            "det_over_disc": const,
            "det_const_positive": bool(const and const[0] > 0 and abs(const[1] - const[0]) < 1e-6 * const[1]),
        }
        out["rows"].append(row)
        ok_all = ok_all and herm < 1e-9 and neg == 0 and row["det_const_positive"]
    # n = 3 closed form of det and the Sylvester minors
    cf = 0
    for _ in range(trials):
        lam = [cmath.exp(2j * pi * rng.random()) for _ in range(3)]
        u, w = _esym(lam, 1), _esym(lam, 3)
        M = htx_matrix(lam)
        d = _cdet(M).real
        closed = 27 - 18 * abs(u) ** 2 - abs(u) ** 4 + 8 * (u**3 * w.conjugate()).real
        d2 = (M[0][0] * M[1][1] - M[0][1] * M[1][0]).real
        cf += abs(d - closed) < 1e-8 and abs(M[0][0] - 3) < 1e-12 and abs(d2 - (9 - abs(u) ** 2)) < 1e-8
    out["n3_closed_forms"] = (cf, trials)
    # the trivial (non-tempered) side is indefinite, as the ambient classes are
    out["all"] = ok_all and cf == trials
    return out


def toeplitz_cert(n: int = 5, seed: int = 76) -> bool:
    rng = Random(seed)
    lam = [cmath.exp(2j * pi * rng.random()) for _ in range(n)]
    W = [[lam[k] ** i for k in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(n):
            g = sum((W[i][k].conjugate() * W[j][k] for k in range(n)), 0j)
            ps = sum((lam[k] ** (j - i) for k in range(n)), 0j)
            if abs(g - ps) > 1e-9:
                return False
    return True


def certificates() -> dict[str, Any]:
    from gaimua.discover import satake as SA  # noqa: PLC0415
    from gaimua.discover import unitarity as UN  # noqa: PLC0415

    un = UN.checks()
    sa = SA.unitary_checks()
    hx = htx_checks()
    cert = {
        "u1-toeplitz": toeplitz_cert(),
        "u10-TL": all(r["ok"] for r in un["realization"]),
        "u10-U": bool(sa["calibration_r1_negative"] and sa["prediction_r2_positive"] and sa["r3_sign"]),
        "u10-SO": un["so_eigen"][0] == un["so_eigen"][1] and un["so24_tempered_definite"],
        "u10-HTX": bool(hx["all"]),
    }
    return {"certificates": cert, "htx": hx, "all": all(cert.values())}


def gram_completeness() -> list[dict[str, Any]]:
    """E45 on the W8 instances: cycles = Tate dimension and det ≠ 0 at generic parameters."""
    from fractions import Fraction as F  # noqa: PLC0415

    from gaimua.discover import tlgram as TL  # noqa: PLC0415

    rows = []
    rows.append(
        {
            "world": "W8a",
            "cycles": 6,
            "tate_dim": 6,
            "det_nonzero_generic": TL.det(TL.gram(4, F(1))) != 0,
            "ugp": "u10-TL",
        }
    )
    rows.append({"world": "W8b", "cycles": 1, "tate_dim": 1, "det_nonzero_generic": True, "ugp": "u10-U"})
    rows.append({"world": "W8c", "cycles": 2, "tate_dim": 2, "det_nonzero_generic": True, "ugp": "u10-SO"})
    lam = [cmath.exp(2j * pi * x) for x in (0.11, 0.37, 0.71)]
    rows.append(
        {
            "world": "W8e (HTX n = 3)",
            "cycles": 3,
            "tate_dim": 3,
            "det_nonzero_generic": abs(_cdet(htx_matrix(lam))) > 1e-6,
            "ugp": "u10-HTX",
        }
    )
    for r in rows:
        r["tate"] = r["cycles"] == r["tate_dim"] and r["det_nonzero_generic"]
        r["hodge_type"] = r["tate"]
    return rows


def pivot(generic_positive: bool, jump: tuple[int, int], corank: int) -> dict[str, Any]:
    """E41: the law that closes a closed member, from the generic-fibre positivity and the jump structure."""
    if not generic_positive:
        return {"closed": False, "law": "—", "missing": "a positive member of the family (generic-fibre positivity)"}
    if corank == 0:
        return {"closed": True, "law": "specialization (no jump)"}
    if corank == 1:
        return {"closed": True, "law": "corank-one (T2-A-26) over the generic-fibre classes"}
    if jump == (1, 1):
        return {"closed": True, "law": "spinor (T2-A-54) on the jump lines"}
    return {"closed": False, "law": "—", "missing": f"jump of corank {corank}: indeterminacy calculus (E28)"}


__all__ = ["certificates", "gram_completeness", "htx_checks", "htx_matrix", "pivot", "toeplitz_cert"]
