"""Alien Hodge Motives at the wall points (plan v20, D84): engine-general calculus, hypergeometric adapter.

For each wall point the engine builds the AHM data of its rank-5 piece V = A ⊕ W:
* A — the Tate part (rank m), with its discriminant d(A);
* W — the transcendental block (rank 2), with its rational model N (the invariant form of the Frobenius companion),
  the sign s_N of N, and its Weil field E_W = ℚ(√Δ);
* the bad set S — 2, 3, the primes of d(A), Δ and d(V), and p;
* κ_ℓ for ℓ ∈ S \\ {p} — the computable part of ε_ℓ(A) = κ_ℓ η_ℓ (κ_ℓ = ε_ℓ(V) ε_ℓ(N) (d(A), d(N))_ℓ);
* ε_p — the crystalline invariant (Ogus 1979, at Hodge–Newton walls).

Lean then checks two things:
* the local identity Q = (∏_{ℓ ≠ p} κ_ℓ) · ε_p · s_N = 1, through `certificate`: integral diagonal representatives,
  with the checker's `hasse` and `hilbert`, decided by the kernel;
* the wall equivalence `AlienHodge.wall_hr_iff_ahc`: the Hodge standard conjecture at the wall ⇔ the Alien Hodge
  condition ∏_{ℓ ≠ p} η_ℓ = s_N, Tate-free.

The residual of the wall is the set of η_ℓ at the ℓ ∈ S \\ {p} that do not split in E_W. At split ℓ, η_ℓ = 1
(LiftForm.hilbert_split). That residual is what the Alien Hodge condition fixes.
"""

from __future__ import annotations

from fractions import Fraction as F
from typing import Any

from gaimua.attack import localinv as LI
from gaimua.discover import liftform as LF
from gaimua.discover import ogus as OG


def primes_of(x: int) -> set[int]:
    x = abs(int(x))
    out, d = set(), 2
    while d * d <= x:
        while x % d == 0:
            out.add(d)
            x //= d
        d += 1
    if x > 1:
        out.add(x)
    return out


def diag_ints(M: list[list[F]]) -> list[int]:
    """Squarefree integral representatives of a diagonalization of a rational symmetric form (as in
    `liftform.hasse_of_form`)."""
    n = len(M)
    A = [r[:] for r in M]
    diag: list[F] = []
    for c in range(n):
        if A[c][c] == 0:
            k = next((j for j in range(c + 1, n) if A[c][j] != 0), None)
            if k is None:
                diag.append(F(0))
                continue
            for j in range(n):
                A[c][j] += A[k][j]
            for j in range(n):
                A[j][c] += A[j][k]
        d = A[c][c]
        diag.append(d)
        for r in range(c + 1, n):
            f = A[r][c] / d
            for j in range(c, n):
                A[r][j] -= f * A[c][j]
            for j in range(c, n):
                A[j][r] = A[r][j]
    return [LF.sqf(x) for x in diag]


def wall(row: dict[str, Any], alpha: list[tuple[int, int]]) -> dict[str, Any]:
    bh = LF.bh_data(alpha)
    d = LF.dA_class(row, bh)
    if not d["ok"]:
        return {"ok": False, "why": "d(A) undetermined"}
    p = row["p"]
    S = (
        {2, 3}
        | primes_of(F(d["dA"]).numerator)
        | primes_of(F(d["dA"]).denominator)
        | primes_of(d["E_W_disc"])
        | primes_of(F(bh["dV"]).numerator)
        | primes_of(F(bh["dV"]).denominator)
    )
    S.discard(p)
    N = LF.invariant_forms(LF.w_companion(row))[0]
    dN = diag_ints(N)
    sN = 1 if dN[0] > 0 else -1
    lamS = [[bh["lambda"] * x for x in r] for r in bh["S"]]
    dV = diag_ints(lamS)
    hn = OG.hodge_newton_touch(row)
    eps_p = -1 if hn["hn_decomposition"] else None
    kap, beh = {}, {}
    for l in sorted(S):
        k = LI.hasse(tuple(dV), l) * LI.hasse(tuple(dN), l) * LI.hilbert(d["dA"], d["dN"], l)
        kap[l] = k
        beh[l] = LF.splits(d["E_W_disc"], l)
    prod = 1
    for v in kap.values():
        prod *= v
    Q = prod * eps_p * sN if eps_p is not None else None
    return {
        "ok": True,
        "p": p,
        "t": row["t"],
        "dA": d["dA"],
        "dN": d["dN"],
        "E_W_disc": d["E_W_disc"],
        "S": sorted(S),
        "kappa": kap,
        "behaviour": beh,
        "diag_V": dV,
        "diag_N": dN,
        "s_N": sN,
        "eps_p": eps_p,
        "Q": Q,
        "residual": [l for l in sorted(S) if beh[l] != "split"],
        "decided_eta": [l for l in sorted(S) if beh[l] == "split"],
    }


def certificate(name: str, w: dict[str, Any]) -> str:
    """A Lean theorem, decided by the kernel: (∏_{ℓ ∈ S \\ {p}} κ_ℓ) · ε_p · s_N = 1 with κ_ℓ from the checker."""
    dv = ", ".join(str(x) for x in w["diag_V"])
    dn = ", ".join(str(x) for x in w["diag_N"])
    prims = ", ".join(str(x) for x in w["S"])
    return (
        f"/-- Wall ({w['p']}, {w['t']}): the local identity of the Alien Hodge calculus. -/\n"
        f"theorem {name} :\n"
        f"    ([{prims}].map (fun l => GaiMua.Attack.hasse [{dv}] l * GaiMua.Attack.hasse [{dn}] l *\n"
        f"      GaiMua.Attack.hilbert ({w['dA']}) ({w['dN']}) l)).foldl (· * ·) 1 * ({w['eps_p']}) * "
        f"({w['s_N']}) = 1 := by\n  decide\n"
    )


__all__ = ["certificate", "diag_ints", "primes_of", "wall"]
