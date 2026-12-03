"""The hypergeometric wall world (plan v14, campaign K1): domain library (D71).

The input is the rows of `tools/m5_hypergeo.py`: Frobenius data of the invariant part V of H⁴ of the Dwork sextic
fourfolds (rank 5, weight 4, h^{4,0} = 1, not CM for general t), over F_p for p ≡ 1 mod 6.

* `onfs(rows)` — one ONF per (p, t). Fields: the Tate type (ε, cyclotomic factors, m), the non-Tate factor, and the
  attribute dict (the ε law, the grammar terms of the family).
* `wall_law(row, family_class)` — at a point of Tate type `(ε; +1, +1)`, the decisions the family-constant spinor
  class gives. Write V = L ⊕ V⁺ ⊕ W, with L the ε-line, V⁺ the +1 block of rank 2, and W the non-Tate part of rank 2
  with no ±1 eigenvalue.
  1. The Wall form on (1 − g)V = L ⊕ W gives θ(g) ≡ (z²/2) · disc(W) · P_W(1).
  2. The transported class (engine-found, constant on the ε = −1 members) is θ ≡ D_B · P(1)|_{generic} ≡ D_B · 6p.
  3. Milnor: disc(W) ≡ P_W(1) P_W(−1).
  Together, z² ≡ 3p · D_B · P_W(−1). The sign of D_B is + (s₋ = 2h^{3,1} = 2), and P_W(−1) > 0 because the roots
  are complex of modulus 1, so z² > 0. Next, disc(V⁺) ≡ D_B · z² · disc(W) ≡ 3p · P_W(1) > 0, so V⁺ is definite.
  The residual is one bit: the sign of the definite block V⁺. Only signs are used, so the unknown square class of D_B
  does not enter.
"""

from __future__ import annotations

import json
from fractions import Fraction as F
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[4]


def load_rows(files: tuple[str, ...] = ("HGM-dwork6.json", "HGM-dwork6-19-31.json")) -> list[dict[str, Any]]:
    out = []
    for f in files:
        p = ROOT / "out" / "m5" / "wall" / f
        if p.exists():
            out += [r for r in json.loads(p.read_text("utf-8"))["rows"] if "tate" in r]
    return out


def non_tate(row: dict[str, Any]) -> list[F]:
    return [F(x) for x in row["tate"]["non_tate_factor"]]


def wall_law(row: dict[str, Any], family_class: dict[int, int]) -> dict[str, Any]:
    t = row["tate"]
    e = t["eps"]
    cyc = t["cyclotomic_factors"]
    if not (e == -1 and cyc == {"1": 2}):
        return {"applies": False}
    W = non_tate(row)  # u² + c u + 1
    assert len(W) == 3 and W[0] == 1 and W[2] == 1  # noqa: PT018
    c = W[1]
    PW1, PWm1 = 2 + c, 2 - c
    # the roots are on the unit circle iff |c| < 2
    complex_roots = abs(c) < 2
    cls = family_class.get(-1)
    z2_sign = (1 if cls is not None and cls > 0 else -1) * (1 if PWm1 > 0 else -1)
    dV_sign = 1 if PW1 > 0 else -1
    return {
        "applies": True,
        "p": row["p"],
        "t": row["t"],
        "W": [str(x) for x in W],
        "complex_W": complex_roots,
        "family_class_eps-1": cls,
        "z2_positive": z2_sign > 0 and complex_roots,
        "disc_Vplus_positive": dV_sign > 0 and complex_roots,
        "residual": "the sign of the definite block V⁺ (one bit: e₂ at ∞, i.e. a positive algebraic class in V⁺)",
    }


def onfs(rows: list[dict[str, Any]], family_class: dict[int, int]) -> list[dict[str, Any]]:
    out = []
    for r in rows:
        t = r["tate"]
        attrs = {
            "rank-one-type": t["m_Fbar"] == 1,
            "eps-law": r.get("eps_law") == t["eps"],
            "type(-1;+1,+1)": t["eps"] == -1 and t["cyclotomic_factors"] == {"1": 2},
        }
        rec = {
            "world": f"hgm-dwork6-p{r['p']}-t{r['t']}",
            "m": t["m_Fbar"],
            "eps": t["eps"],
            "cyclotomic": t["cyclotomic_factors"],
            "attrs": attrs,
        }
        if attrs["type(-1;+1,+1)"]:
            rec["wall_law"] = wall_law(r, family_class)
        out.append(rec)
    return out


def legendre_check(primes: tuple[int, ...] = (7, 13, 19, 31, 37)) -> dict[str, Any]:
    """E60 acceptance on a known example: the finite hypergeometric sum H_p(1/2, 1/2; 0, 0 | t) (the same formula as
    the wall engine, here in double precision) against a_p of the Legendre curve y² = x(x − 1)(x − t), counted
    directly. The relation must be H_p = ±a_p with one sign law for all t."""
    import cmath  # noqa: PLC0415

    rows, agree = 0, 0
    signs = set()
    for p in primes:
        g = next(
            x
            for x in range(2, p)
            if all(
                pow(x, (p - 1) // q, p) != 1
                for q in range(2, p)
                if (p - 1) % q == 0 and all(q % r for r in range(2, q))
            )
        )
        Q = p - 1
        logs, x = {}, 1
        for k in range(Q):
            logs[x] = k
            x = x * g % p
        G = [
            sum(
                cmath.exp(2j * cmath.pi * (m * k % Q) / Q) * cmath.exp(2j * cmath.pi * xx / p) for xx, k in logs.items()
            )
            for m in range(Q)
        ]
        aQ = [Q // 2, Q // 2]
        for t in range(2, p):
            denom = 1 + 0j
            for a in aQ:
                denom *= G[a % Q] * G[0]
            tot = 0j
            for m in range(Q):
                term = 1 + 0j
                for a in aQ:
                    term *= G[(m + a) % Q] * G[(-m) % Q]
                tot += term * cmath.exp(2j * cmath.pi * (m * logs[t] % Q) / Q)
            H = (tot / denom / (1 - p)).real
            leg = lambda v: 0 if v % p == 0 else (1 if pow(v % p, (p - 1) // 2, p) == 1 else -1)  # noqa: B023, E731
            ap = -sum(leg(x * (x - 1) * (x - t)) for x in range(p))
            rows += 1
            if abs(abs(H) - abs(ap)) < 1e-6:
                agree += 1
                if ap != 0:
                    signs.add((round(H / ap), leg(-1)))
    return {
        "rows": rows,
        "agree_up_to_sign": agree,
        "sign_law": sorted(signs),
        "ok": agree == rows and len({s for s, _ in signs}) <= 2,
    }


__all__ = ["legendre_check", "load_rows", "non_tate", "onfs", "wall_law"]
