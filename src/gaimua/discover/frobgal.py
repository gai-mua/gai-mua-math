"""Galois groups of Frobenius polynomials, and the genericity certificate of the End-type world (M5, P5.6).

The End-type theorem (`EndTypeAlg.endtype_alg_pos`) needs a *generic* Frobenius on the transcendental part `T` of a
surface: distinct eigenvalues, none a root of unity, no ratio of two distinct eigenvalues a root of unity. For a
reciprocal polynomial `R` of degree `2n` with roots `α_i^{±1}`, the Galois group `G` embeds in the signed permutation
group `W_{2n}`. If `G = W_{2n}`, the relation module is `G`-stable, hence `0` (`SignedPerm.no_relation`), and `R` is
generic.

This module certifies `G = W_{2n}` from factorization patterns modulo primes `ℓ`. Dedekind: for `ℓ` not dividing the
discriminant, the degrees of the irreducible factors of `R mod ℓ` are the cycle lengths of a Frobenius element of `G`
on the roots. A signed permutation with `S_n`-image of cycle type `(k_1, …)` acts on the roots as follows: a positive
`k`-cycle gives two root cycles of length `k`, a negative one gives one root cycle of length `2k`.

* `ddf` — distinct-degree factorization over `F_ℓ` (exact, pure Python).
* `certify_wn` — collects patterns until it holds:
  1. a pattern `[2n]` (a negative `n`-cycle: `ρ(G)` is transitive);
  2. an `(n−1)`-cycle fixing one pair (2-transitivity, hence primitivity); the `n`-cycle (`n` even) or the
     `(n−1)`-cycle (`n` odd) is an odd permutation;
  3. a prime `p` with `n/2 < p ≤ n − 3` occurring as exactly one cycle, with every other cycle length prime to `p`
     (a power of the element is a `p`-cycle; Jordan: `ρ(G) ⊇ A_n`; with the odd permutation, `ρ(G) = S_n`);
  4. an element all of whose `S_n`-cycles have odd length, with an odd number of points on its negative cycles
     (a power lies in `K = G ∩ (ℤ/2)ⁿ` and has odd weight; `K` is `S_n`-stable, so `K = (ℤ/2)ⁿ`).
  Then `|G| = 2ⁿ n!` and `G = W_{2n}`.
"""

from __future__ import annotations

import re
from fractions import Fraction as F
from math import gcd
from typing import Any

from gaimua.discover import endworld as EW

IPoly = list[int]  # low degree first, coefficients mod ℓ


def _trim(a: IPoly) -> IPoly:
    while len(a) > 1 and a[-1] == 0:
        a = a[:-1]
    return a


def _mulmod(a: IPoly, b: IPoly, m: IPoly, ell: int) -> IPoly:
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] = (out[i + j] + x * y) % ell
    return _rem(out, m, ell)


def _rem(a: IPoly, m: IPoly, ell: int) -> IPoly:
    a = list(a)
    dm = len(m) - 1
    inv = pow(m[-1], -1, ell)
    for k in range(len(a) - 1, dm - 1, -1):
        c = a[k] * inv % ell
        if c:
            for j in range(dm + 1):
                a[k - dm + j] = (a[k - dm + j] - c * m[j]) % ell
    return _trim(a[:dm] or [0])


def _gcd(a: IPoly, b: IPoly, ell: int) -> IPoly:
    a, b = _trim([x % ell for x in a]), _trim([x % ell for x in b])
    while not (len(b) == 1 and b[0] == 0):
        a, b = b, _rem(a, b, ell)
    inv = pow(a[-1], -1, ell)
    return [x * inv % ell for x in a]


def _powmod(base: IPoly, e: int, m: IPoly, ell: int) -> IPoly:
    result: IPoly = [1]
    b = _rem(base, m, ell)
    while e:
        if e & 1:
            result = _mulmod(result, b, m, ell)
        b = _mulmod(b, b, m, ell)
        e >>= 1
    return result


def _divexact(a: IPoly, b: IPoly, ell: int) -> IPoly:
    a = list(a)
    db = len(b) - 1
    q = [0] * (len(a) - db)
    inv = pow(b[-1], -1, ell)
    for k in range(len(a) - 1, db - 1, -1):
        c = a[k] * inv % ell
        q[k - db] = c
        for j in range(db + 1):
            a[k - db + j] = (a[k - db + j] - c * b[j]) % ell
    assert all(x == 0 for x in a[:db]), "not exact"
    return _trim(q)


def squarefree_mod(f: IPoly, ell: int) -> bool:
    df = _trim([(i * f[i]) % ell for i in range(1, len(f))] or [0])
    return len(_gcd(f, df, ell)) == 1


def ddf(f: IPoly, ell: int) -> list[int]:
    """The degrees of the irreducible factors of the squarefree `f` over `F_ℓ` (with multiplicity), sorted."""
    f = _trim([x % ell for x in f])
    degs: list[int] = []
    x = [0, 1]
    h = x
    d = 0
    while len(f) - 1 >= 2 * (d + 1):
        d += 1
        h = _powmod(h, ell, f, ell)
        diff = list(h) + [0] * max(0, 2 - len(h))
        diff[1] = (diff[1] - 1) % ell
        g = _gcd(f, _trim(diff), ell)
        if len(g) > 1:
            degs += [d] * ((len(g) - 1) // d)
            f = _divexact(f, g, ell)
            h = _rem(h, f, ell) if len(f) > 1 else [0]
    if len(f) > 1:
        degs.append(len(f) - 1)
    return sorted(degs)


def parse_costa_quintic(text: str) -> dict[str, Any]:
    """The degree-52 factor of Costa's Example 1.24 (thesis, NYU 2015): `p⁴t⁵² − 3979p³t⁵¹ − … − 271950696213613t²⁴ +
    …`, palindromic; returns the integer coefficients `a_0 … a_52` and `p`."""
    i = text.index("Q(t/p) = 1 (1 - t)(p4t52")
    j = text.index(". . . )", i)
    body = text[i + len("Q(t/p) = 1 (1 - t)(") : j]
    body = body.replace("\n", " ").replace("p4 ", " ").replace("−", "-")
    p = 4099
    coeffs: dict[int, int] = {}
    for sgn, num, pp, pe, te in re.findall(r"([+-]?)\s*(\d*)(p(\d*))?t(\d+)", body):
        c = int(num) if num else 1
        c *= p ** (int(pe) if pe else 1) if pp else 1
        coeffs[int(te)] = -c if sgn == "-" else c
    if sorted(coeffs) != list(range(24, 53)):
        raise ValueError(f"unexpected exponents {sorted(coeffs)}")
    a = [0] * 53
    for k, c in coeffs.items():
        a[k] = c
    for k in range(24):
        a[k] = a[52 - k]
    # the printed middle is symmetric: a_25 = a_27, a_24 = a_28
    return {"p": p, "a": a, "symmetric_middle": a[25] == a[27] and a[24] == a[28]}


def checks(a: list[int], p: int) -> dict[str, Any]:
    """Exact consistency checks of the data: reciprocity, purity (all roots on the unit circle), Hodge/Newton
    (`v_p(a_k) ≥ max(0, k − 4, 2k − 52)` for the Hodge numbers 4, 44, 4), `R(±1) ≠ 0`."""
    R = [F(x, p**4) for x in a]
    pure = EW.pure(R)

    def vp(x: int) -> int:
        if x == 0:
            return 10**6
        v = 0
        while x % p == 0:
            x //= p
            v += 1
        return v

    # unnormalized e_k(α) = p^k · coefficient of the normalized polynomial; here coefficient = a_{52−k}/p⁴ up to sign
    hodge = all(vp(a[52 - k]) + k - 4 >= max(0, k - 4, 2 * k - 52) for k in range(53))
    r1 = sum(R)
    rm1 = sum(c * (-1) ** k for k, c in enumerate(R))
    return {
        "reciprocal": a == a[::-1],
        "pure": pure,
        "hodge_newton": hodge,
        "R(1)": str(r1),
        "R(-1)": str(rm1),
        "no_pm1": r1 != 0 and rm1 != 0,
    }


def _cycles(pattern: list[int]) -> list[tuple[int, bool]] | None:
    """The signed `S_n`-cycle type determined by a root-cycle pattern, when unambiguous: odd degrees come in pairs
    (positive cycles); an even degree `2k` occurring once is a negative `k`-cycle. Returns `None` when ambiguous."""
    from collections import Counter  # noqa: PLC0415

    cnt = Counter(pattern)
    out: list[tuple[int, bool]] = []
    for deg, c in cnt.items():
        if deg % 2:
            if c % 2:
                return None
            out += [(deg, True)] * (c // 2)
        else:
            if c == 1:
                out.append((deg // 2, False))
            else:
                return None
    return out


def _is_prime(x: int) -> bool:
    return x > 1 and all(x % d for d in range(2, int(x**0.5) + 1))


def certify_wn(a: list[int], p: int, ell_max: int = 6000) -> dict[str, Any]:
    """Collect factorization patterns of `R mod ℓ` (`ℓ ≠ p`, `ℓ ∤ disc`) until the four conditions hold."""
    n2 = len(a) - 1
    n = n2 // 2
    found: dict[str, Any] = {}
    tried = 0
    for ell in range(3, ell_max):
        if not _is_prime(ell) or ell == p:
            continue
        f = [x % ell for x in a]
        if f[-1] == 0 or not squarefree_mod(f, ell):
            continue
        tried += 1
        pat = ddf(f, ell)
        cyc = _cycles(pat)
        if pat == [n2] and "n_cycle" not in found:
            found["n_cycle"] = {"ell": ell, "pattern": pat}
        if cyc is not None:
            lens = sorted(k for k, _ in cyc)
            if lens == [1, n - 1] and "n1_cycle" not in found:
                found["n1_cycle"] = {"ell": ell, "pattern": pat, "signed": cyc}
            for q in range(n // 2 + 1, n - 2):
                if (
                    _is_prime(q)
                    and lens.count(q) == 1
                    and all(k == q or k % q for k in lens)
                    and "p_cycle" not in found
                ):
                    found["p_cycle"] = {"ell": ell, "pattern": pat, "signed": cyc, "prime": q}
            if all(k % 2 for k in lens) and sum(k for k, pos in cyc if not pos) % 2 == 1 and "odd_sign" not in found:
                found["odd_sign"] = {
                    "ell": ell,
                    "pattern": pat,
                    "signed": cyc,
                    "weight": sum(k for k, pos in cyc if not pos),
                }
        if all(k in found for k in ("n_cycle", "n1_cycle", "p_cycle", "odd_sign")):
            break
    ok = all(k in found for k in ("n_cycle", "n1_cycle", "p_cycle", "odd_sign"))
    return {
        "n": n,
        "primes_tried": tried,
        "certificate": found,
        "W_2n": ok,
        "parity_note": "an odd permutation: the n-cycle (n even) or the (n−1)-cycle (n odd)",
    }


__all__ = ["certify_wn", "checks", "ddf", "parse_costa_quintic", "squarefree_mod"]
_ = gcd
