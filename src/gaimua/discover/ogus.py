"""The crystal world W12 (E65) and the local-data localization (E66): plan v15, domain library (D71).

At a wall point of a weight-4 rank-5 motive V with Hodge slopes (0, 1, 2, 3, 4):
* `hodge_newton_touch` — the Newton polygon of V meets the Hodge polygon at x = 1 and x = 4. Then Katz's Hodge–Newton
  decomposition (Slope filtration of F-crystals, Thm 1.6.1) splits the crystal integrally as M = M₀ ⊕ M_mid ⊕ M₄. The
  middle part M_mid is a rank-3 crystal, isoclinic of slope 2, with Hodge slopes (1, 2, 3) and a perfect pairing: a
  K3-type crystal of rank 3 after the twist (Ogus's definition).
* σ — the Tate module T = M_mid^{F = p²} satisfies T ⊗ W ⊊ M_mid ⊂ T^∨ ⊗ W. The inclusion is strict because the Hodge
  slopes are not all 2. dim_{F_p} T^∨/T = 2σ ≤ 3, so σ = 1 and T ≅ ⟨u₁⟩ ⊕ p⟨u₂, u₃⟩.
* Ogus's non-neutrality (Supersingular K3 crystals, Astérisque 64, 1979): the form on T^∨/T is non-neutral, i.e.
  −u₂u₃ is a non-residue. Then ε_p(T) = −1 (RSLTheory.ogus_hasse, Lean). The extension of Ogus's statement to rank 3
  and to this motive is the conjecture C-OGUS-HGM.
* Away from p — for odd ℓ outside B = {2, 3} ∪ {p} ∪ primes(num(P_W(1)) · num(P_W(−1))), the lattice V ⊗ Z_ℓ is
  unimodular. For the Dwork-6 invariant part, the symmetry group has order 2^a 3^b, so the projector is integral. The
  Tate factor and the non-Tate factor are coprime mod ℓ, so T ⊗ Z_ℓ is a unimodular orthogonal summand, and its Hasse
  invariant is 1 (O'Meara 92:2). The bit is then ε_∞ = ε_p · ∏_{ℓ ∈ B ∖ {p}} ε_ℓ, by Hilbert reciprocity
  (RSLTheory.bit_by_hasse). The minimal missing data are the ε_ℓ for ℓ ∈ B ∖ {p}.
"""

from __future__ import annotations

from fractions import Fraction as F
from random import Random
from typing import Any

from gaimua.attack import localinv as LI


def primes_of(n: int) -> list[int]:
    n = abs(n)
    out, d = [], 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        out.append(n)
    return out


def hodge_newton_touch(row: dict[str, Any]) -> dict[str, Any]:
    v_slopes = sorted([2.0] + list(row["newton_quartic"]))
    hodge = [0, 1, 2, 3, 4]
    cn, ch = [0.0], [0.0]
    for a, b in zip(v_slopes, hodge, strict=True):
        cn.append(cn[-1] + a)
        ch.append(ch[-1] + b)
    touch = [x for x in range(1, 5) if abs(cn[x] - ch[x]) < 1e-9]
    return {
        "newton_V": v_slopes,
        "touch_at": touch,
        "hn_decomposition": 1 in touch and 4 in touch,
        "middle": {"rank": 3, "slopes": v_slopes[1:4], "hodge": [1, 2, 3]} if (1 in touch and 4 in touch) else None,
    }


def ogus_check(samples: int = 400, seed: int = 15) -> dict[str, Any]:
    """Engine cross-check of `ogus_hasse` with the Hilbert-symbol mirror, plus the contrast: when −u₂u₃ is a residue
    the invariant is +1."""
    rng = Random(seed)
    ok = contrast = 0
    for _ in range(samples):
        p = rng.choice([7, 11, 13, 19, 31, 37, 43, 61, 73, 79])
        u = [rng.choice([x for x in range(-50, 50) if x % p]) for _ in range(3)]
        h = LI.hilbert(u[0], p * u[1], p) * LI.hilbert(u[0], p * u[2], p) * LI.hilbert(p * u[1], p * u[2], p)
        nr = LI.legendre((-u[1] * u[2]) % p, p) == -1
        if nr:
            ok += h == -1
        else:
            contrast += h == 1
    return {"samples": samples, "nonresidue_gives_-1": ok, "residue_gives_+1": contrast}


def localize(row: dict[str, Any], base: tuple[int, ...] = (2, 3)) -> dict[str, Any]:
    p = row["p"]
    W = [F(x) for x in row["non_tate"]]
    c = W[1] if len(W) == 3 else None
    hn = hodge_newton_touch(row)
    out: dict[str, Any] = {"p": p, "t": row["t"], "hn": hn}
    if c is None:
        out["applies"] = False
        return out
    PW1, PWm1 = 2 + c, 2 - c
    bad = set(base) | {p}
    for x in (PW1, PWm1):
        bad |= set(primes_of(x.numerator))
    out.update(
        {
            "applies": True,
            "P_W(1)": str(PW1),
            "P_W(-1)": str(PWm1),
            "bad_set": sorted(bad),
            "eps_p": -1 if hn["hn_decomposition"] else None,
            "eps_p_source": "C-OGUS-HGM + RSLTheory.ogus_hasse" if hn["hn_decomposition"] else "no HN decomposition",
            "eps_l_trivial_outside": "unimodular Z_ℓ summand (O'Meara 92:2)",
            "missing": [f"ε_{l}" for l in sorted(bad - {p})] + ([] if hn["hn_decomposition"] else [f"ε_{p}"]),
        }
    )
    return out


def campaign(rows: list[dict[str, Any]]) -> dict[str, Any]:
    walls = [r for r in rows if r.get("ok") and r.get("m", 1) >= 3]
    loc = [localize(r) for r in walls]
    return {
        "walls": len(walls),
        "hn_walls": sum(1 for x in loc if x["hn"]["hn_decomposition"]),
        "non_hn": [(x["p"], x["t"], x["hn"]["newton_V"]) for x in loc if not x["hn"]["hn_decomposition"]],
        "localized": loc,
        "missing_union": sorted({m for x in loc for m in x.get("missing", [])}),
    }


__all__ = ["campaign", "hodge_newton_touch", "localize", "ogus_check", "primes_of"]
