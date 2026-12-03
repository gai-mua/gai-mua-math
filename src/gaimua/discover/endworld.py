"""The End-type world and the purity source (M5, P5.2; plan v5 stage 3.3, layer three).

Corank `≥ 4` over the liftable classes is out of reach of every finite local datum (T2-A-29): an archimedean input is
needed. In characteristic `p` one archimedean statement is always available, Deligne's purity: the Frobenius
eigenvalues have absolute value one, after the twist, under every complex embedding. It acts on Tate classes of
**End type**, the classes of `T ⊗ T^∨` for a Frobenius-stable piece `T` of the cohomology of a surface. On such a
class the form is `tr(A^†A)`, so the unknown archimedean signs of `T` enter squared and cancel
(`PurityToeplitz.purity_hodge`). This module is the engine side:

* **exact polynomial checks** — `pure` (all roots on the unit circle: the polynomial is palindromic and its trace
  polynomial has all roots real in `[−2, 2]`, counted by Sturm sequences with multiplicity); `generic` (squarefree,
  no cyclotomic factor, no two roots whose ratio is a root of unity — the power polynomials `P_m`, roots `λ^m`, are
  squarefree for every `m` with `φ(m) ≤ d(d−1)`). Then the Tate classes of `T ⊗ T` over every finite extension are
  the Frobenius polynomials (the commutant of a cyclic endomorphism), all algebraic;
* **the Toeplitz Gram** of the Frobenius classes, `G_ij = s_{|j−i|}`, from power sums by Newton's identities, and
  its exact inertia (LDL over `ℚ`);
* **the decider** `selfprod_decider` for the refinement ring (worlds created from data);
* **the sign calculus** `invent` — the engine's proposer of new worlds. Constructions over base motives (surface
  pieces with unknown signs, abelian pieces and Lefschetz pieces with known signs) are enumerated; the sign monomial
  of the Tate part is computed with the similitude relations (dominant maps, finite quotients); a construction is
  *purity-decidable* when the monomial is trivial. The proposals are worlds, not theorems: a proposal enters the
  catalogue only through the Lean edge and the admission check;
* **the twin** `twin` — a form with four negative squares and the same local invariants as a positive definite Gram
  matrix at every listed prime (the kernel judges it, `local_invariant_obstruction`): the certificate that local data
  are blind where purity decides.
"""

from __future__ import annotations

import random
from fractions import Fraction as F
from math import comb, gcd
from typing import Any

from gaimua.attack import localinv as LI
from gaimua.discover import motive as MO

Poly = list[F]  # low degree first


def monic(p: Poly) -> Poly:
    p = MO.p_trim([F(x) for x in p])
    return [x / p[-1] for x in p]


def power_sums(p: Poly, kmax: int) -> list[F]:
    """`s_0 … s_kmax` of the roots of the monic `p` (Newton's identities)."""
    p = monic(p)
    d = len(p) - 1
    s = [F(d)] + [F(0)] * kmax
    for k in range(1, kmax + 1):
        acc = sum((p[d - i] * s[k - i] for i in range(1, min(k - 1, d) + 1)), F(0))
        if k <= d:
            acc += k * p[d - k]
        s[k] = -acc
    return s


def from_power_sums(s: list[F], d: int) -> Poly:
    """The monic polynomial of degree `d` with power sums `s_1 … s_d`."""
    c = [F(0)] * d + [F(1)]
    for k in range(1, d + 1):
        acc = s[k] + sum((c[d - i] * s[k - i] for i in range(1, k)), F(0))
        c[d - k] = -acc / k
    return c


def squarefree(p: Poly) -> bool:
    return len(MO.p_gcd(monic(p), MO.p_deriv(monic(p)))) == 1


def phi(m: int) -> int:
    return sum(1 for k in range(1, m + 1) if gcd(k, m) == 1)


def _sign_changes(vals: list[F]) -> int:
    v = [x for x in vals if x != 0]
    return sum(1 for a, b in zip(v, v[1:], strict=False) if (a > 0) != (b > 0))


def _eval(p: Poly, x: F) -> F:
    out = F(0)
    for co in reversed(p):
        out = out * x + co
    return out


def sturm_count(p: Poly, a: F, b: F) -> int:
    """Distinct real roots in `(a, b]` of a nonzero polynomial."""
    p = monic(p)
    if len(p) == 1:
        return 0
    seq = [p, MO.p_deriv(p)]
    while len(seq[-1]) > 1 or seq[-1][0] != 0:
        r = MO.p_divmod(seq[-2], seq[-1])[1]
        if len(r) == 1 and r[0] == 0:
            break
        seq.append([-x for x in r])
    return _sign_changes([_eval(f, a) for f in seq]) - _sign_changes([_eval(f, b) for f in seq])


def real_roots_in(p: Poly, a: F, b: F) -> int:
    """Real roots in `(a, b]` counted with multiplicity: distinct ones plus those of `gcd(p, p')`."""
    p = monic(p)
    if len(p) == 1:
        return 0
    g = MO.p_gcd(p, MO.p_deriv(p))
    return sturm_count(p, a, b) + (real_roots_in(g, a, b) if len(g) > 1 else 0)


def trace_poly(p: Poly) -> Poly | None:
    """For a palindromic `p` of even degree `2e`, the `h` with `p(x) = x^e h(x + 1/x)`; `None` otherwise."""
    p = monic(p)
    d = len(p) - 1
    if d % 2 or any(p[k] != p[d - k] for k in range(d + 1)):
        return None
    e = d // 2

    # x^{-e} p(x) = p_e + Σ_{k≥1} p_{e+k} (x^k + x^{-k}); x^k + x^{-k} = D_k(t), D_0 = 2, D_1 = t, D_k = t D_{k−1} − D_{k−2}
    def padd(a: Poly, b: Poly, c: F = F(1)) -> Poly:
        n = max(len(a), len(b))
        return MO.p_trim([(a[i] if i < len(a) else F(0)) + c * (b[i] if i < len(b) else F(0)) for i in range(n)])

    dk: list[Poly] = [[F(2)], [F(0), F(1)]]
    for _ in range(2, e + 1):
        dk.append(padd([F(0)] + dk[-1], dk[-2], F(-1)))
    h: Poly = [p[e]]
    for k in range(1, e + 1):
        h = padd(h, dk[k], p[e + k])
    return h


def strip_pm1(p: Poly) -> tuple[Poly, int]:
    """Divide out the factors `x ∓ 1`; returns the quotient and the number removed."""
    p, n = monic(p), 0
    for r in (F(1), F(-1)):
        while len(p) > 1 and _eval(p, r) == 0:
            p = MO.p_divmod(p, [-r, F(1)])[0]
            n += 1
    return p, n


def pure(p: Poly) -> bool:
    """All complex roots of `p` on the unit circle (exact)."""
    rest, _ = strip_pm1(p)
    if len(rest) == 1:
        return True
    h = trace_poly(rest)
    if h is None:
        return False
    return real_roots_in(h, F(-2), F(2)) == len(h) - 1 and _eval(h, F(-2)) != 0


def integral_model(p: Poly) -> tuple[list[int], int]:
    """`(Q, N)` with `Q(x) = N^d p(x/N)` monic with integer coefficients (roots `N λ`, the same ratios)."""
    p = monic(p)
    d = len(p) - 1
    n = 1
    for c in p:
        n = n * c.denominator // gcd(n, c.denominator)
    qq = [p[k] * n ** (d - k) for k in range(d + 1)]
    assert all(c.denominator == 1 for c in qq)
    return [int(c) for c in qq], n


def int_power_sums(qq: list[int], kmax: int) -> list[int]:
    d = len(qq) - 1
    s = [d] + [0] * kmax
    for k in range(1, kmax + 1):
        acc = sum(qq[d - i] * s[k - i] for i in range(1, min(k - 1, d) + 1))
        if k <= d:
            acc += k * qq[d - k]
        s[k] = -acc
    return s


def _modp_sqfree(ps: list[int], d: int, ell: int) -> bool:
    """The monic polynomial with integer power sums `ps` is squarefree modulo `ell > d` (hence over `ℚ`)."""
    c = [0] * d + [1]
    for k in range(1, d + 1):
        acc = ps[k] + sum(c[d - i] * ps[k - i] for i in range(1, k))
        c[d - k] = (-acc * pow(k, -1, ell)) % ell
    f = [x % ell for x in c]
    g = [(i * f[i]) % ell for i in range(1, len(f))]

    def trim(u: list[int]) -> list[int]:
        while len(u) > 1 and u[-1] == 0:
            u = u[:-1]
        return u

    f, g = trim(f), trim(g)
    while not (len(g) == 1 and g[0] == 0):
        r = list(f)
        inv = pow(g[-1], -1, ell)
        while len(r) >= len(g) and not (len(r) == 1 and r[0] == 0):
            co = r[-1] * inv % ell
            sh = len(r) - len(g)
            for i in range(len(g)):
                r[sh + i] = (r[sh + i] - co * g[i]) % ell
            r = trim(r)
            if len(r) < len(g):
                break
        f, g = g, trim(r)
    return len(f) == 1


def _sqfree_fast(ps: list[int], d: int) -> bool:
    """Exact: a squarefree reduction proves squarefree; otherwise decide over `ℚ`."""
    for ell in (1000003, 1000033, 1000037):
        if _modp_sqfree(ps, d, ell):
            return True
    return squarefree(from_power_sums([F(x) for x in ps], d))


def generic(p: Poly) -> dict[str, Any]:
    """Squarefree, no root of unity among the roots, no two roots with a root of unity as ratio (exact). A ratio
    `λ_i/λ_j = ζ_m` lies in a field of degree `≤ d(d − 1)`, so `φ(m) ≤ d(d − 1)`; it makes `P_m` (roots `λ^m`) have a
    repeated root. `φ(m) ≥ √(m/2)` bounds the search."""
    p = monic(p)
    d = len(p) - 1
    out: dict[str, Any] = {"degree": d, "squarefree": squarefree(p)}
    cyc = [m for m in range(1, 2 * d * d + 3) if phi(m) <= d and len(MO.p_gcd(p, MO.cyclotomic(m))) > 1]
    out["cyclotomic_factors"] = cyc
    big = 2 * (d * (d - 1)) ** 2 + 3
    ph = list(range(big + 1))
    for i in range(2, big + 1):
        if ph[i] == i:
            for j in range(i, big + 1, i):
                ph[j] -= ph[j] // i
    ms = [m for m in range(2, big + 1) if ph[m] <= d * (d - 1)]
    qq, _ = integral_model(p)
    s = int_power_sums(qq, max(ms, default=1) * d)
    bad = [m for m in ms if not _sqfree_fast([s[k * m] for k in range(d + 1)], d)]
    out["ratio_orders"] = bad
    out["generic"] = out["squarefree"] and not cyc and not bad
    return out


def toeplitz(p: Poly, n: int) -> list[list[F]]:
    """`G_ij = s_{j−i}`; for a palindromic `p`, `s_{−k} = s_k`."""
    s = power_sums(p, n)
    return [[s[abs(j - i)] for j in range(n)] for i in range(n)]


def ldl_inertia(g: list[list[F]]) -> tuple[int, int, int]:
    """`(pos, neg, zero)` of a rational symmetric matrix (symmetric Gaussian elimination with pivoting)."""
    a = [list(r) for r in g]
    n = len(a)
    pos = neg = 0
    alive = list(range(n))
    while alive:
        piv = next((i for i in alive if a[i][i] != 0), None)
        if piv is None:
            pair = next(((i, j) for i in alive for j in alive if i < j and a[i][j] != 0), None)
            if pair is None:
                break
            i, j = pair
            for k in range(n):  # row/column i += row/column j
                a[i][k] += a[j][k]
            for k in range(n):
                a[k][i] += a[k][j]
            continue
        dv = a[piv][piv]
        pos, neg = (pos + 1, neg) if dv > 0 else (pos, neg + 1)
        alive.remove(piv)
        for i in alive:
            f = a[i][piv] / dv
            for j in alive:
                a[i][j] -= f * a[piv][j]
    return pos, neg, n - pos - neg


def diagonalize(g: list[list[F]]) -> list[F]:
    """Rational diagonal entries of a positive definite (or nondegenerate with nonzero leading minors) Gram matrix."""
    a = [list(r) for r in g]
    n = len(a)
    out = []
    for c in range(n):
        dv = a[c][c]
        out.append(dv)
        for i in range(c + 1, n):
            f = a[i][c] / dv
            for j in range(c, n):
                a[i][j] -= f * a[c][j]
    return out


def is_prime(n: int) -> bool:
    """Deterministic Miller–Rabin for `n < 3.3·10²⁴`; for larger `n` the same bases (a strong probable prime test),
    followed by the exact check that the product of the factors is `n` in `factor`."""
    if n < 2:
        return False
    bases = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41)
    for p in bases:
        if n % p == 0:
            return n == p
    d, s_ = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s_ += 1
    for a in bases:
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s_ - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def _brent(n: int, seed: int) -> int:
    rng = random.Random(seed)
    y, c, m = rng.randrange(1, n), rng.randrange(1, n), 256
    g = r = q = 1
    x = ys = y
    while g == 1:
        x = y
        for _ in range(r):
            y = (y * y + c) % n
        k = 0
        while k < r and g == 1:
            ys = y
            for _ in range(min(m, r - k)):
                y = (y * y + c) % n
                q = q * abs(x - y) % n
            g = gcd(q, n)
            k += m
        r *= 2
    if g == n:
        g = 1
        while g == 1:
            ys = (ys * ys + c) % n
            g = gcd(abs(x - ys), n)
    return g


def factor(n: int) -> dict[int, int]:
    """The prime factorization of `n ≥ 1` (trial division, then Pollard–Brent); checked by multiplication."""
    n0, out = n, {}
    for p in range(2, 10**4):
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
        if p * p > n:
            break
    stack = [n] if n > 1 else []
    seed = 1
    while stack:
        m_ = stack.pop()
        if is_prime(m_):
            out[m_] = out.get(m_, 0) + 1
            continue
        f = _brent(m_, seed)
        seed += 1
        if f in (1, m_):
            stack.append(m_)
            continue
        stack += [f, m_ // f]
    prod = 1
    for p, e in out.items():
        prod *= p**e
    assert prod == n0
    return out


def sqfree_int(x: F) -> int:
    """The squarefree integer in the square class of the rational `x ≠ 0`."""
    n = x.numerator * x.denominator
    out = 1
    for p, e in factor(abs(n)).items():
        if e % 2:
            out *= p
    return (-1 if n < 0 else 1) * out


def primes_of(xs: list[int]) -> list[int]:
    ps = {2}
    for x in xs:
        if x:
            ps.update(factor(abs(x)))
    return sorted(ps)


def twin(diag: list[int]) -> dict[str, Any]:
    """The local twin of a positive definite diagonal form `⟨a₁, …, a_n⟩`, `n ≥ 4`: replace `A₄ = ⟨a₁, …, a₄⟩` by
    `−d·A₄`, `d = a₁a₂a₃a₄`. The discriminant is unchanged up to squares (`d⁴·d`), and for a form of rank 4,
    `ε_p(λA₄) = ε_p(A₄)·(λ, d)_p`, so with `λ = −d` every Hasse invariant is unchanged (`(−d, d)_p = 1`). The twin
    has four negative squares. The local data agree at every prime dividing `2·Π aᵢ` (the listed primes) and
    trivially elsewhere."""
    a = list(diag)
    d = sqfree_int(F(a[0] * a[1] * a[2] * a[3]))
    other = [-d * x for x in a[:4]] + a[4:]
    ps = primes_of(a)
    return {
        "form": a,
        "other": other,
        "primes": ps,
        "mirror_agrees": LI.local_data(tuple(a), ps) == LI.local_data(tuple(other), ps),
        "signatures": [LI.signature(tuple(a)), LI.signature(tuple(other))],
    }


# ---------------------------------------------------------------- the decider and the data worlds


def selfprod_decider(pi: MO.Mat) -> bool:
    """Refinement ring decider for `selfprod4-Fp`: the Frobenius on `T` (normalized) is pure and generic."""
    p = MO.charpoly(pi)
    return pure(p) and generic(p)["generic"]


def weil_poly(rng: random.Random, e: int, q: int, entries: int = 2) -> Poly:
    """`P(x) = x^e h(x + 1/x)` normalized, `h` the characteristic polynomial of `A / q`, `A` a random symmetric integer
    matrix with entries in `[−entries, entries]`, spectral radius `< 2q` (Gershgorin: `q > e · entries`)."""
    a = [[F(0)] * e for _ in range(e)]
    for i in range(e):
        for j in range(i, e):
            a[i][j] = a[j][i] = F(rng.randint(-entries, entries))
    h = MO.charpoly(MO.scale(a, F(1, q)))  # monic, roots real in (−2, 2)
    # x^e h(x + 1/x): expand Σ h_k (x + 1/x)^k x^e
    out = [F(0)] * (2 * e + 1)
    for k, hk in enumerate(h):
        for i in range(k + 1):  # (x + 1/x)^k = Σ C(k,i) x^{k−2i}
            out[e + k - 2 * i] += hk * comb(k, i)
    return monic(out)


def impure_poly(c: F = F(5, 2)) -> Poly:
    """`x² − c x + 1` with `c > 2`: real roots `λ, 1/λ`, an isometry of a hyperbolic plane, not pure."""
    return [F(1), -c, F(1)]


# ---------------------------------------------------------------- the sign calculus (the proposer of worlds)

BASE = {
    "T": {"kind": "surface", "sign": "unknown", "dim": 2, "note": "transcendental piece of h²(S), p_g(S) > 0"},
    "T'": {"kind": "surface", "sign": "unknown", "dim": 2, "note": "a second surface S'"},
    "A": {"kind": "abelian", "sign": "known", "dim": 1, "note": "h¹ of a curve (Weil positivity)"},
    "L": {"kind": "lefschetz", "sign": "known", "dim": 0, "note": "Néron–Severi / Lefschetz classes (Hodge index)"},
}

CONSTRUCTIONS = [
    ("End", ("T",), "S × S", "T ⊗ T^∨ ⊂ h⁴(S × S)"),
    ("Sym2", ("T",), "S^[2]", "Sym² T ⊂ h⁴(S^[2])"),
    ("Alt2", ("T",), "S × S (antisymmetric part)", "∧² T ⊂ h⁴(S × S)"),
    ("Quot", ("End", "T"), "(S × S)/G, G finite", "(T ⊗ T^∨)^G"),
    ("Hom", ("T", "T'"), "S × S'", "Hom(T, T') ⊂ h⁴(S × S')"),
    ("HomDom", ("T", "T'"), "S × S', S ⇢ S' dominant", "Hom(T, T'), T' ↪ T by a positive similitude"),
    ("HomTwist", ("T", "T'"), "S × S^(σ), Frobenius twist / Galois conjugate", "Hom(T, T^(σ)), relative Frobenius"),
    ("TAA", ("T", "A", "A"), "S × C × C'", "T ⊗ h¹(C) ⊗ h¹(C')"),
    ("TL", ("T", "L"), "S × P² or S-bundles", "T ⊗ Lefschetz"),
    ("Intr", ("X",), "a fourfold X (intrinsic)", "the Tate part of h⁴_prim(X)"),
]


def sign_monomial(kind: str, args: tuple[str, ...]) -> dict[str, int]:
    """Exponents mod 2 of the unknown signs on the Tate part of the construction (after the similitude relations)."""
    mono: dict[str, int] = {}

    def add(v: str, k: int = 1) -> None:
        if BASE.get(v, {"sign": "unknown"})["sign"] == "unknown":
            mono[v] = (mono.get(v, 0) + k) % 2

    if kind in ("End", "Sym2", "Alt2", "Quot"):
        add("T", 2)
    elif kind == "Hom":
        add("T")
        add("T'")
    elif kind in ("HomDom", "HomTwist"):
        add("T", 2)  # T' is identified with a piece of T up to a positive similitude
    elif kind == "TAA":
        add("T")
    elif kind == "TL":
        add("T")
    elif kind == "Intr":
        add("X")
    return {k: v for k, v in mono.items() if v}


def invent() -> list[dict[str, Any]]:
    """Enumerate the constructions, compute the sign monomial, and propose the purity-decidable worlds."""
    out = []
    for kind, args, realization, piece in CONSTRUCTIONS:
        mono = sign_monomial(kind, args)
        verdict = "purity-decidable" if not mono else "sign-blocked"
        note = ""
        if kind == "TL":
            verdict, note = "vacuous", "no Tate class in T ⊗ Lefschetz: T has no Frobenius-fixed vector (Tate for S)"
        if kind == "TAA":
            note = "decidable only when T is of abelian type (then the abelian world, Milne 2002 + OpenAI)"
        if kind == "Hom":
            note = (
                "vacuous if the Frobenius spectra of T and T' are disjoint; otherwise the signs of T and T' at the "
                "common eigenvalues must agree — not available"
            )
        out.append(
            {
                "construction": kind,
                "realization": realization,
                "piece": piece,
                "monomial": mono,
                "verdict": verdict,
                "needs": "the Frobenius on T pure (Deligne) and generic (cyclic over every finite extension)"
                if verdict == "purity-decidable"
                else "",
                "note": note,
                "h40_positive": kind != "TL",
            }
        )
    return out


def frob_matrix_of(p: Poly) -> MO.Mat:
    """The companion matrix (a Frobenius with characteristic polynomial `p`)."""
    p = monic(p)
    d = len(p) - 1
    m = [[F(0)] * d for _ in range(d)]
    for i in range(1, d):
        m[i][i - 1] = F(1)
    for i in range(d):
        m[i][d - 1] = -p[i]
    return m


def derogatory_world(rng: random.Random, e: int, q: int) -> MO.Mat:
    """A pure but derogatory Frobenius: two equal companion blocks (the configuration of `nogo_commutant`)."""
    c = frob_matrix_of(weil_poly(rng, max(1, e // 2), q))
    return MO.block_diag([c, c])


__all__ = [
    "BASE",
    "CONSTRUCTIONS",
    "diagonalize",
    "generic",
    "invent",
    "ldl_inertia",
    "power_sums",
    "pure",
    "selfprod_decider",
    "sign_monomial",
    "toeplitz",
    "twin",
    "weil_poly",
]


# ---------------------------------------------------------------- the relative-sign mechanism (Hom worlds)

PYTH = [
    (3, 4, 5),
    (5, 12, 13),
    (8, 15, 17),
    (7, 24, 25),
    (20, 21, 29),
    (12, 35, 37),
    (9, 40, 41),
    (28, 45, 53),
    (11, 60, 61),
    (33, 56, 65),
    (48, 55, 73),
    (13, 84, 85),
    (39, 80, 89),
    (65, 72, 97),
]


def plane_world(triples: list[tuple[int, int, int]], signs: list[int]) -> tuple[MO.Mat, MO.Mat]:
    """`T = ⊕ planes`, the Frobenius a rotation by `(a + b i)/c` on each plane (a pure isometry), the form `ε_k · I₂`
    on plane `k` (the archimedean signs, unknown in characteristic `p`)."""
    pi = MO.block_diag([[[F(a, c), F(-b, c)], [F(b, c), F(a, c)]] for a, b, c in triples])
    q = MO.block_diag([[[F(s), F(0)], [F(0), F(s)]] for s in signs])
    return pi, q


def hom_tate(pi1: MO.Mat, pi2: MO.Mat) -> list[MO.Mat]:
    """A basis of `{X : X π₁ = π₂ X}` (the Tate classes of `Hom(T₁, T₂)`)."""
    n1, n2 = len(pi1), len(pi2)
    rows = []
    for i in range(n2):
        for j in range(n1):
            r = [F(0)] * (n2 * n1)
            for k in range(n1):
                r[i * n1 + k] += pi1[k][j]
            for k in range(n2):
                r[k * n1 + j] -= pi2[i][k]
            rows.append(r)
    return [[[v[i * n1 + j] for j in range(n1)] for i in range(n2)] for v in MO.nullspace(rows, n2 * n1)]


def hom_form(basis: list[MO.Mat], q1: MO.Mat, q2: MO.Mat) -> list[list[F]]:
    """The Gram matrix of `Q₂ ⊗ Q₁` on `Hom(T₁, T₂) ≅ T₂ ⊗ T₁`: `F(X, Y) = tr(Xᵀ Q₂ Y Q₁⁻¹)`."""
    q1i = MO.inv(q1)
    return [[MO.trace(MO.mul(MO.mul(MO.mul(MO.tr(x), q2), y), q1i)) for y in basis] for x in basis]


# ---------------------------------------------------------------- the Hilbert square S^[2] (q(S) = 0)


def hilb2_known(ns: list[F]) -> list[list[F]]:
    """The Gram matrix of the known part `K ⊂ Z²(S^[2])` for `NS(S)` diagonal `ns` (signature `(1, ρ − 1)`), from
    `h(S^[2]) = Sym² h(S) ⊕ h(S)(−1)` (de Cataldo–Migliorini) and the double cover `Bl_Δ(S × S) → S^[2]`:
    `Sym² NS` with half the product form, the class `1 ⊗ pt + pt ⊗ 1` (value `1`), and `NS(S)(−1)` with `−2 Q_S`
    (`E|_E` has degree `−2` on the fibres). The three parts are orthogonal."""
    r = len(ns)
    pairs = [(i, j) for i in range(r) for j in range(i, r)]
    blocks: list[list[list[F]]] = []
    sym = [[F(0)] * len(pairs) for _ in pairs]
    for a, (i, j) in enumerate(pairs):
        for b, (k, l) in enumerate(pairs):
            # the symmetric tensor v_i v_j = (v_i ⊗ v_j + v_j ⊗ v_i) / 2 (or v_i ⊗ v_i)
            def comp(u: tuple[int, int]) -> dict[tuple[int, int], F]:
                return {(u[0], u[0]): F(1)} if u[0] == u[1] else {(u[0], u[1]): F(1, 2), (u[1], u[0]): F(1, 2)}

            val = F(0)
            for (x1, y1), c1 in comp((i, j)).items():
                for (x2, y2), c2 in comp((k, l)).items():
                    val += c1 * c2 * (ns[x1] if x1 == x2 else 0) * (ns[y1] if y1 == y2 else 0)
            sym[a][b] = val / 2
    blocks.append(sym)
    blocks.append([[F(1)]])
    blocks.append([[F(-2) * ns[i] if i == j else F(0) for j in range(r)] for i in range(r)])
    return MO.block_diag(blocks)


def sym_tate_gram(p: Poly) -> list[list[F]]:
    """The Gram matrix of the Tate classes of `Sym² T` for a generic Frobenius: `c_k = π^k + π^{−k}`,
    `k = 0 … d/2 − 1`, `Q(c_j, c_k) = 2 (s_{j−k} + s_{j+k})`, halved by the double cover."""
    d = len(monic(p)) - 1
    s = power_sums(p, d)
    m = d // 2
    return [[(s[abs(j - k)] + s[j + k]) for k in range(m)] for j in range(m)]


# ---------------------------------------------------------------- the join X_f = {f(x) = f(y)}: μ_6-equivariant End type


def eisenstein_units(count: int) -> list[tuple[int, int, int]]:
    """Primitive `(a, b, c)` with `a² + 3b² = c²`, `b ≠ 0`, `α = (a + b√−3)/c` not a root of unity."""
    out: list[tuple[int, int, int]] = []
    for s_ in range(2, 60):
        for v in range(1, s_):
            u = s_ - v
            a, b, c = abs(u * u - 3 * v * v), 2 * u * v, u * u + 3 * v * v
            g = gcd(gcd(a, b), c)
            t = (a // g, b // g, c // g)
            if t[1] and t[2] > 2 and t not in out:
                out.append(t)
            if len(out) >= count:
                return out
    return out


def z6(a: int) -> MO.Mat:
    """`ζ₆^a` on `ℤ[ζ₆]` in the basis `(1, ζ)`."""
    z = [[F(0), F(-1)], [F(1), F(1)]]
    o = MO.eye(2)
    for _ in range(a % 6):
        o = MO.mul(o, z)
    return o


def join_world(units: list[tuple[int, int, int]], chars: list[int], signs: list[int]) -> dict[str, MO.Mat]:
    """`T = ⊕` Eisenstein planes; `μ₆` acts by `ζ^{a_k}` on plane `k`, the Frobenius by `α_k = (a + b√−3)/c`
    (`√−3 = 2ζ − 1`), the form `ε_k` times the norm form `x² + xy + y²`."""
    pis, gs, qs = [], [], []
    for (a, b, c), ch, s_ in zip(units, chars, signs, strict=True):
        pis.append(MO.scale(MO.add(MO.scale(MO.eye(2), a - b), z6(1), 2 * b), F(1, c)))
        gs.append(z6(ch))
        qs.append(MO.scale([[F(1), F(1, 2)], [F(1, 2), F(1)]], s_))
    return {"pi": MO.block_diag(pis), "g": MO.block_diag(gs), "q": MO.block_diag(qs)}


def equivariant_tate(w1: dict[str, MO.Mat], w2: dict[str, MO.Mat]) -> list[MO.Mat]:
    """A basis of `{X : X π₁ = π₂ X, X g₁ = g₂ X}`: the Tate classes of `Hom(T₁, T₂)^{μ₆}`."""
    n1, n2 = len(w1["pi"]), len(w2["pi"])
    rows = []
    for key in ("pi", "g"):
        a1, a2 = w1[key], w2[key]
        for i in range(n2):
            for j in range(n1):
                r = [F(0)] * (n2 * n1)
                for k in range(n1):
                    r[i * n1 + k] += a1[k][j]
                for k in range(n2):
                    r[k * n1 + j] -= a2[i][k]
                rows.append(r)
    return [[[v[i * n1 + j] for j in range(n1)] for i in range(n2)] for v in MO.nullspace(rows, n2 * n1)]


def join_dims(m: int) -> dict[str, int]:
    """`b⁴_prim(X_f)` for the join of a smooth plane curve of degree `m` with itself, against
    `Σ_{a ≠ 0} dim V_a · dim V_{−a} + (2g)²`, `dim V_a = m² − 3m + 3` (the cyclic cover `z^m = f`), `g = (m−1)(m−2)/2`."""
    b4 = ((m - 1) ** 6 + (m - 1)) // m
    va = m * m - 3 * m + 3
    g = (m - 1) * (m - 2) // 2
    b2s = ((m - 1) ** 4 + (m - 1)) // m
    return {
        "m": m,
        "b4_prim_X": b4,
        "join_sum": (m - 1) * va * va + (2 * g) ** 2,
        "b2_prim_S": b2s,
        "sum_Va": (m - 1) * va,
        "h40_X": max(0, comb(m - 1, 5)),
    }
