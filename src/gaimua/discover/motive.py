"""Motive blocks and motive structures (D59; `work/m5/T3-ATTACK-PLAN.md` §12.3, U4–U5, P2.4, P4.4).

A world here is the transcendental motive of `H²` as data: the Frobenius `π` (a rational matrix), the cup product `Q`
(`πᵀ Q π = q² Q`) and `q`. The engine reads its structure the way Grothendieck reads a motive — by its endomorphisms:

* **U4 — the block router.** The characteristic polynomial of `π` is factored exactly over `ℚ` (numerical roots,
  recombined into factors that are checked by exact division); each irreducible factor `f` of multiplicity `m` cuts out
  the isotypic block `W_f = ker f(π)`, a module of rank `m` over `E = ℚ[x]/f`. Every block gets a type:
  `tate` (the roots are `q` times roots of unity: after a finite extension these classes are Tate classes, divisors),
  `rosati` (`m = 1`: the commutant is `E` itself, positive by `Rosati.rosati_weil`), and for `m ≥ 2` the exact
  trace form `tr(φ²)` on the self-adjoint commutant decides `definite` (the polarizing central element of
  `MotiveBlocks.center_polarization` exists) or `indefinite` (a negative class exists, as in `Rosati.nogo_commutant`);
  `window` marks blocks whose classes outside the centre have rank ≤ 3. The per-block verdicts glue by
  `MotiveBlocks.hodge_of_blocks`; the engine checks the glued verdict against the exact global inertia.
* **U5 — the motive structure of a derogatory block.** `W_f` is an `E`-module with a hermitian form `h` whose real
  form is `Q`; at each real place `v` of the totally real subfield `E₀` it has a signature `(p_v, q_v)`. The engine
  mines, on worlds created from data, the law that relates this structure to positivity, tests it on held-out worlds,
  and derives what the signature modulo 4 (Ancona–Marmora) can and cannot force.
* **P2.4 — abelian-type bookkeeping.** The Kuga–Satake dimension of a transcendental block of rank `r`.

Exact rational arithmetic throughout, except the place-wise signatures of `h` (complex floating point, ring R2
evidence, recorded as such).
"""

from __future__ import annotations

import itertools
import random
from dataclasses import asdict, dataclass, field
from fractions import Fraction as F
from typing import Any

from gaimua.discover.hodge_mine import inertia, nullspace

Mat = list[list[F]]
Poly = list[F]  # low → high


# ---------------------------------------------------------------------------------------------- exact linear algebra


def eye(n: int) -> Mat:
    return [[F(int(i == j)) for j in range(n)] for i in range(n)]


def mul(a: Mat, b: Mat) -> Mat:
    return [[sum((a[i][k] * b[k][j] for k in range(len(b))), F(0)) for j in range(len(b[0]))] for i in range(len(a))]


def add(a: Mat, b: Mat, c: F | int = 1) -> Mat:
    return [[a[i][j] + c * b[i][j] for j in range(len(a[0]))] for i in range(len(a))]


def tr(a: Mat) -> Mat:
    return [list(r) for r in zip(*a)]  # noqa: B905


def trace(a: Mat) -> F:
    return sum((a[i][i] for i in range(len(a))), F(0))


def scale(a: Mat, c: F | int) -> Mat:
    return [[c * x for x in r] for r in a]


def charpoly(a: Mat) -> Poly:
    """Faddeev–LeVerrier, exact: the monic characteristic polynomial, low → high."""
    n = len(a)
    c = [F(0)] * (n + 1)
    c[n] = F(1)
    m = [[F(0)] * n for _ in range(n)]
    for k in range(1, n + 1):
        m = add(mul(a, m), eye(n), c[n - k + 1])
        c[n - k] = -trace(mul(a, m)) / k
    return c


def p_trim(p: Poly) -> Poly:
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def p_mul(p: Poly, r: Poly) -> Poly:
    out = [F(0)] * (len(p) + len(r) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(r):
            out[i + j] += x * y
    return p_trim(out)


def p_divmod(p: Poly, d: Poly) -> tuple[Poly, Poly]:
    p, d = p_trim(p), p_trim(d)
    if len(p) < len(d):
        return [F(0)], p
    q = [F(0)] * (len(p) - len(d) + 1)
    r = list(p)
    for k in range(len(q) - 1, -1, -1):
        c = r[k + len(d) - 1] / d[-1]
        q[k] = c
        for j in range(len(d)):
            r[k + j] -= c * d[j]
    return p_trim(q), p_trim(r[: len(d) - 1] or [F(0)])


def p_gcd(a: Poly, b: Poly) -> Poly:
    a, b = p_trim(a), p_trim(b)
    while not (len(b) == 1 and b[0] == 0):
        a, b = b, p_divmod(a, b)[1]
    return [x / a[-1] for x in a]


def p_deriv(p: Poly) -> Poly:
    return p_trim([i * p[i] for i in range(1, len(p))] or [F(0)])


def p_at_mat(p: Poly, a: Mat) -> Mat:
    n = len(a)
    out = [[F(0)] * n for _ in range(n)]
    for c in reversed(p):
        out = add(mul(out, a), eye(n), c)
    return out


def roots(p: Poly, iters: int = 4000) -> list[complex]:
    """Durand–Kerner on the monic polynomial (complex floating point; the factors are checked exactly)."""
    p = p_trim(p)
    n = len(p) - 1
    co = [complex(x / p[-1]) for x in p]
    zs = [complex(0.4, 0.9) ** k * (1 + max(abs(c) for c in co)) for k in range(n)]
    for _ in range(iters):
        new = []
        for i, z in enumerate(zs):
            num = sum(c * z**k for k, c in enumerate(co))
            den = complex(1)
            for j, w in enumerate(zs):
                if j != i:
                    den *= z - w
            new.append(z - num / den if den != 0 else z + 1e-9)
        if max(abs(a - b) for a, b in zip(new, zs, strict=True)) < 1e-14:
            zs = new
            break
        zs = new
    return zs


def factor_squarefree(p: Poly) -> list[Poly]:
    """The monic irreducible factors over `ℚ` of a squarefree polynomial with rational coefficients: products of
    conjugation-closed sets of numerical roots, rounded, accepted only by exact division, smallest first."""
    p = [x / p_trim(p)[-1] for x in p_trim(p)]
    rs = roots(p)
    used = [False] * len(rs)
    # conjugation classes: a real root, or a pair z, z̄
    classes: list[list[int]] = []
    for i, z in enumerate(rs):
        if used[i]:
            continue
        used[i] = True
        if abs(z.imag) < 1e-7:
            classes.append([i])
            continue
        j = min((k for k in range(len(rs)) if not used[k]), key=lambda k: abs(rs[k] - z.conjugate()))
        used[j] = True
        classes.append([i, j])
    left = list(range(len(classes)))
    rest = p
    out: list[Poly] = []
    size = 1
    while left and size <= len(left):
        found = False
        for combo in itertools.combinations(left, size):
            idx = [i for c in combo for i in classes[c]]
            cand = [complex(1)]
            for i in idx:
                cand = [a - rs[i] * b for a, b in zip([0j, *cand], [*cand, 0j], strict=True)]
            cq = [F(round(c.real * 10**6), 10**6).limit_denominator(10**4) for c in cand]
            qq, rr = p_divmod(rest, cq)
            if len(rr) == 1 and rr[0] == 0:
                out.append(cq)
                rest = qq
                left = [c for c in left if c not in combo]
                found = True
                break
        if not found:
            size += 1
    if len(rest) > 1:
        out.append(rest)
    return out


def factor(p: Poly) -> list[tuple[Poly, int]]:
    """Irreducible factors with multiplicities (exact)."""
    sq = p_divmod(p, p_gcd(p, p_deriv(p)))[0]
    out = []
    for f in factor_squarefree(sq):
        m, r = 0, list(p)
        while True:
            qq, rr = p_divmod(r, f)
            if len(rr) == 1 and rr[0] == 0:
                m, r = m + 1, qq
            else:
                break
        out.append((f, m))
    return out


def cyclotomic(n: int) -> Poly:
    p: Poly = [F(-1)] + [F(0)] * (n - 1) + [F(1)]
    for d in range(1, n):
        if n % d == 0:
            p = p_divmod(p, cyclotomic(d))[0]
    return p


def is_tate(f: Poly, q: int) -> int:
    """`n` if the roots of `f` are `q` times primitive `n`-th roots of unity, else 0."""
    deg = len(f) - 1
    g = [c / F(q) ** (deg - k) for k, c in enumerate(f)]  # f(q x) / q^deg, low → high
    for n in range(1, 241):
        cy = cyclotomic(n)
        if len(cy) == len(g) and cy == g:
            return n
    return 0


# ---------------------------------------------------------------------------------------------- blocks (U4, P4.4)


def restrict(a: Mat, basis: list[list[F]]) -> Mat:
    """The matrix of `a` on the invariant subspace spanned by `basis` (columns)."""
    k = len(basis)
    cols = [[sum((a[i][j] * v[j] for j in range(len(v))), F(0)) for i in range(len(v))] for v in basis]
    # solve basis · c = col
    bt = tr(basis)  # n × k
    out = [[F(0)] * k for _ in range(k)]
    for j, col in enumerate(cols):
        rows = [bt[i] + [col[i]] for i in range(len(col))]
        sol = nullspace([r[:k] + [-r[k]] for r in rows], k + 1)
        s = next(v for v in sol if v[k] != 0)
        for i in range(k):
            out[i][j] = s[i] / s[k]
    return out


def gram(q: Mat, basis: list[list[F]]) -> Mat:
    return [
        [sum((u[i] * q[i][j] * v[j] for i in range(len(u)) for j in range(len(v))), F(0)) for v in basis] for u in basis
    ]


def commutant_sa(pi: Mat, q: Mat) -> list[Mat]:
    """A basis of `{φ : φ π = π φ, φᵀ Q = Q φ}` (exact)."""
    n = len(pi)
    rows = []
    for i in range(n):
        for j in range(n):
            r1 = [F(0)] * (n * n)
            r2 = [F(0)] * (n * n)
            for k in range(n):
                r1[i * n + k] += pi[k][j]
                r1[k * n + j] -= pi[i][k]
                r2[k * n + i] += q[k][j]  # (φᵀ Q)_{ij} = Σ_k φ_{ki} Q_{kj}
                r2[k * n + j] -= q[i][k]  # (Q φ)_{ij} = Σ_k Q_{ik} φ_{kj}
            rows += [r1, r2]
    return [[[v[i * n + j] for j in range(n)] for i in range(n)] for v in nullspace(rows, n * n)]


def trace_form(basis: list[Mat]) -> Mat:
    return [[trace(mul(a, b)) for b in basis] for a in basis]


@dataclass(slots=True)
class Block:
    factor: list[str]
    degree: int
    multiplicity: int
    dim: int
    kind: str
    tate_order: int
    commutant_sa: int
    centre_sa: int
    extra: int
    inertia: tuple[int, int, int]
    window: bool
    expert: str
    places: list[tuple[int, int]] = field(default_factory=list[tuple[int, int]])


EXPERT = {
    "tate": "tate classes → NS after a finite extension (Tate conjecture for divisors, Charles / Yang)",
    "rosati": "Rosati.rosati_weil / edge_rosati (Frobenius algebra)",
    "definite": "MotiveBlocks.center_polarization (polarizing central element)",
    "indefinite": "residual: no positive structure on the block (Rosati.nogo_commutant type)",
}


def blocks(pi: Mat, q: Mat, qq: int, places: bool = True) -> list[Block]:
    """The motive blocks of `(π, Q)` and their types."""
    out = []
    for f, _ in factor(charpoly(pi)):
        basis = nullspace(p_at_mat(f, pi), len(pi))
        deg = len(f) - 1
        m = len(basis) // deg
        pib, qb = restrict(pi, basis), gram(q, basis)
        csa = commutant_sa(pib, qb)
        ine = inertia(trace_form(csa)) if csa else (0, 0, 0)
        to = is_tate(f, qq)
        centre = 1 if deg == 1 else deg // 2
        extra = len(csa) - centre
        if to:
            kind = "tate"
        elif m == 1:
            kind = "rosati"
        else:
            kind = "definite" if ine[1] == 0 and ine[2] == 0 else "indefinite"
        b = Block(
            [str(c) for c in f], deg, m, len(basis), kind, to, len(csa), centre, extra, ine, extra <= 3, EXPERT[kind]
        )
        if places and m >= 2 and not to:
            b.places = place_signatures(f, pib, qb)
        out.append(b)
    return out


def place_signatures(f: Poly, pib: Mat, qb: Mat) -> list[tuple[int, int]]:
    """The signature `(p_v, q_v)` of the hermitian form at each real place of `E₀` (complex floating point): `Q` on the
    real isotypic piece of a conjugate pair of roots, halved."""
    n = len(pib)
    out = []
    seen: list[complex] = []
    for z in roots(f):
        if z.imag <= 1e-9 or any(abs(z - w) < 1e-6 for w in seen):
            continue
        seen.append(z)
        # the real piece: kernel of (π − z)(π − z̄) = π² − 2 Re z π + |z|²
        a = [[complex(x) for x in r] for r in pib]
        a2 = [
            [
                sum(a[i][k] * a[k][j] for k in range(n)) - 2 * z.real * a[i][j] + (abs(z) ** 2) * (i == j)
                for j in range(n)
            ]
            for i in range(n)
        ]
        ker = _float_kernel(a2)
        if not ker:
            continue
        g = [[sum(u[i] * float(qb[i][j]) * v[j] for i in range(n) for j in range(n)) for v in ker] for u in ker]
        p, qn = _float_inertia(g)
        out.append((p // 2, qn // 2))
    return out


def _float_kernel(a: list[list[complex]]) -> list[list[float]]:
    n = len(a)
    m = [[x.real for x in r] for r in a]
    piv, r = [], 0
    for c in range(n):
        best = max(range(r, n), key=lambda i: abs(m[i][c]), default=None)
        if best is None or abs(m[best][c]) < 1e-7:
            continue
        m[r], m[best] = m[best], m[r]
        pv = m[r][c]
        m[r] = [x / pv for x in m[r]]
        for i in range(n):
            if i != r and abs(m[i][c]) > 0:
                f = m[i][c]
                m[i] = [x - f * y for x, y in zip(m[i], m[r], strict=True)]
        piv.append(c)
        r += 1
    out = []
    for fc in (c for c in range(n) if c not in piv):
        v = [0.0] * n
        v[fc] = 1.0
        for i, pc in enumerate(piv):
            v[pc] = -m[i][fc]
        out.append(v)
    return out


def _float_inertia(g: list[list[float]], tol: float = 1e-8) -> tuple[int, int]:
    """Positive and negative index of a small real symmetric matrix (symmetric elimination, floating point)."""
    a = [list(r) for r in g]
    n = len(a)
    pos = neg = 0
    alive = list(range(n))
    while alive:
        i = max(alive, key=lambda k: abs(a[k][k]))
        if abs(a[i][i]) < tol:
            pair = max(((abs(a[x][y]), x, y) for x in alive for y in alive if x < y), default=(0.0, 0, 0))
            if pair[0] < tol:
                break
            _, x, y = pair
            for t in range(n):
                a[x][t] += a[y][t]
            for t in range(n):
                a[t][x] += a[t][y]
            i = x
        d = a[i][i]
        if d > 0:
            pos += 1
        else:
            neg += 1
        alive.remove(i)
        for x in alive:
            f = a[x][i] / d
            for t in alive:
                a[x][t] -= f * a[i][t]
        for x in alive:
            a[i][x] = a[x][i] = 0.0
    return pos, neg


def route(pi: Mat, q: Mat, qq: int) -> dict[str, Any]:
    """U4: blocks, experts, the glued verdict (`MotiveBlocks.hodge_of_blocks`) and its check against the exact global
    inertia of the trace form on the self-adjoint commutant of `π`."""
    bs = blocks(pi, q, qq)
    glued = all(b.kind in ("tate", "rosati", "definite") for b in bs)
    g = commutant_sa(pi, q)
    ine = inertia(trace_form(g)) if g else (0, 0, 0)
    exact = ine[1] == 0 and ine[2] == 0
    return {
        "blocks": [asdict(b) for b in bs],
        "glued_positive": glued,
        "global_inertia": ine,
        "exact_positive": exact,
        "consistent": glued == exact,
        "residual": [i for i, b in enumerate(bs) if b.kind == "indefinite"],
    }


# ---------------------------------------------------------------------------------------------- worlds created from data


def rot(a: int, b: int) -> Mat:
    return [[F(a), F(-b)], [F(b), F(a)]]


def herm_block(s: list[list[int]], t: list[list[int]]) -> Mat:
    """The real form `[[S, T], [−T, S]]` (per 2-plane) of the hermitian `H = S + i T` (`S` symmetric, `T` skew)."""
    m = len(s)
    out = [[F(0)] * (2 * m) for _ in range(2 * m)]
    for i in range(m):
        for j in range(m):
            out[2 * i][2 * j], out[2 * i][2 * j + 1] = F(s[i][j]), F(t[i][j])
            out[2 * i + 1][2 * j], out[2 * i + 1][2 * j + 1] = F(-t[i][j]), F(s[i][j])
    return out


def block_diag(ms: list[Mat]) -> Mat:
    n = sum(len(m) for m in ms)
    out = [[F(0)] * n for _ in range(n)]
    o = 0
    for m in ms:
        for i in range(len(m)):
            for j in range(len(m)):
                out[o + i][o + j] = m[i][j]
        o += len(m)
    return out


def random_herm(rng: random.Random, m: int, sig: int) -> tuple[list[list[int]], list[list[int]]]:
    """An integral hermitian `m × m` matrix with `sig` negative eigenvalues: `U* D U` for a random unimodular-ish `U`."""
    d = [1] * (m - sig) + [-1] * sig
    # U = upper unitriangular with small Gaussian-integer entries
    ur = [[(1 if i == j else (rng.randint(-1, 1) if j > i else 0)) for j in range(m)] for i in range(m)]
    ui = [[(0 if i == j else (rng.randint(-1, 1) if j > i else 0)) for j in range(m)] for i in range(m)]
    s = [[0] * m for _ in range(m)]
    t = [[0] * m for _ in range(m)]
    for i in range(m):
        for j in range(m):
            for k in range(m):
                # (U* D U)_{ij} = Σ_k conj(U_{ki}) d_k U_{kj}
                ar, ai = ur[k][i], -ui[k][i]
                br, bi = ur[k][j], ui[k][j]
                s[i][j] += d[k] * (ar * br - ai * bi)
                t[i][j] += d[k] * (ar * bi + ai * br)
    return s, t


def quartic_field(qq: int, u: int, w: int) -> dict[str, Any]:
    """`E = ℚ(α)`, `α² − β α + q² = 0`, `β² − u β + w = 0`: `f = x⁴ − u x³ + (2q² + w) x² − u q² x + q⁴`. The
    multiplication by `α` (companion), the conjugation `σ(α) = q²/α` and the field trace, on the basis `1, α, α², α³`."""
    f = [F(qq**4), F(-u * qq * qq), F(2 * qq * qq + w), F(-u), F(1)]
    comp = [[F(0)] * 4 for _ in range(4)]
    for i in range(3):
        comp[i + 1][i] = F(1)
    for i in range(4):
        comp[i][3] = -f[i]
    # α⁻¹ = −(α³ − u α² + (2q²+w) α − u q²) / q⁴
    ainv = [F(u * qq * qq) / qq**4, F(-(2 * qq * qq + w)) / qq**4, F(u) / qq**4, F(-1) / qq**4]

    def mulv(x: list[F], y: list[F]) -> list[F]:
        mx = [[F(0)] * 4 for _ in range(4)]
        col = list(x)
        for j in range(4):
            for i in range(4):
                mx[i][j] = col[i]
            col = [sum((comp[i][k] * col[k] for k in range(4)), F(0)) for i in range(4)]
        return [sum((mx[i][k] * y[k] for k in range(4)), F(0)) for i in range(4)]

    def mat_of(x: list[F]) -> Mat:
        return tr([mulv(x, [F(int(i == j)) for i in range(4)]) for j in range(4)])

    sig_cols = []
    pw = [F(1), F(0), F(0), F(0)]
    s_a = [qq * qq * c for c in ainv]
    for _ in range(4):
        sig_cols.append(pw)
        pw = mulv(pw, s_a)
    sigma = tr(sig_cols)
    return {"f": f, "comp": comp, "mulv": mulv, "mat_of": mat_of, "sigma": sigma, "tr": lambda x: trace(mat_of(x))}


def quartic_world(qq: int, u: int, w: int, m: int, hs: list[list[list[F]]], c: list[F]) -> tuple[Mat, Mat]:
    """`π = α` on `E^m`, `Q(x, y) = Tr_{E/ℚ}(c Σ xᵢ Hᵢⱼ σ(yⱼ))` with `H` hermitian over `E` (entries as `E`-vectors)."""
    E = quartic_field(qq, u, w)
    pi = block_diag([E["comp"]] * m)
    n = 4 * m
    q = [[F(0)] * n for _ in range(n)]
    basis = [[F(int(k == s)) for k in range(4)] for s in range(4)]
    for i in range(m):
        for j in range(m):
            for s in range(4):
                for t in range(4):
                    y = [sum((E["sigma"][k][l] * basis[t][l] for l in range(4)), F(0)) for k in range(4)]
                    z = E["mulv"](E["mulv"](E["mulv"](c, basis[s]), hs[i][j]), y)
                    q[4 * i + s][4 * j + t] = E["tr"](z)
    return pi, q


# ---------------------------------------------------------------------------------------------- U5: the law of the block


LAWS = {
    "2·Σ_v p_v q_v": lambda m, pl: 2 * sum(p * qn for p, qn in pl),
    "2·P·Q (totals)": lambda m, pl: 2 * sum(p for p, _ in pl) * sum(qn for _, qn in pl),
    "min(P, Q)·m": lambda m, pl: min(sum(p for p, _ in pl), sum(qn for _, qn in pl)) * m,
    "Σ_v (p_v q_v)": lambda m, pl: sum(p * qn for p, qn in pl),
    "2·#indefinite places": lambda m, pl: 2 * sum(1 for p, qn in pl if p and qn),
}


def mod4_forcing(m: int, r: int) -> dict[str, Any]:
    """The values `2 Σ_v p_v q_v` over all signature vectors of a block of rank `m` over a CM field with `r` real places
    of `E₀`; positivity is forced by `4 | s₋` iff no nonzero value is divisible by 4."""
    vals = sorted({2 * sum(p * (m - p) for p in ps) for ps in itertools.product(range(m + 1), repeat=r)})
    return {"m": m, "r": r, "values": vals, "forced": all(v % 4 for v in vals if v)}


def ks_bookkeeping(rank_t: int) -> dict[str, Any]:
    """P2.4: the Kuga–Satake abelian variety of a transcendental block of rank `r` (`Cl⁺` of a rank-`r` lattice) has
    dimension `2^{r−2}`; the Hodge conjecture is known for abelian varieties of dimension ≤ 3 in general and for some
    types beyond (Moonen–Zarhin; Markman for Weil fourfolds of discriminant 1)."""
    dim = 2 ** (rank_t - 2)
    return {
        "rank_T": rank_t,
        "KS_dimension": dim,
        "within_dim_le_3": dim <= 3,
        "reading": "within the known range"
        if dim <= 3
        else f"needs the Hodge conjecture for a {dim}-dimensional abelian variety of KS type (CM case: Milne)",
    }


def e_vec(E: dict[str, Any], xs: list[int]) -> list[F]:
    return [F(x) for x in xs]


def beta_vec(E: dict[str, Any], qq: int) -> list[F]:
    """`β = α + q²/α` in the basis `1, α, α², α³`."""
    sa = [sum((E["sigma"][k][l] * F(int(l == 1)) for l in range(4)), F(0)) for k in range(4)]
    return [F(int(k == 1)) + sa[k] for k in range(4)]


def random_world(seed: int, qq: int = 5) -> tuple[Mat, Mat, list[dict[str, Any]]]:
    """A transcendental motive created from data: one to three isotypic components over imaginary quadratic fields
    (rotation similitudes of `q = 5`) of rank 1–3, and possibly one component over the quartic CM field
    `E = ℚ(α)`, `α² − β α + 25 = 0`, `β² − β − 11 = 0` (two real places of `E₀`) of rank 1–2; every component carries a
    random hermitian form, so its signature at each real place is random."""
    rng = random.Random(seed)
    pairs = [(3, 4), (-3, 4), (4, 3), (-4, 3)]
    rng.shuffle(pairs)
    pis: list[Mat] = []
    qs: list[Mat] = []
    meta: list[dict[str, Any]] = []
    for a, b in pairs[: rng.randint(1, 3)]:
        m = rng.randint(1, 3)
        sig = rng.randint(0, m)
        s, t = random_herm(rng, m, sig)
        pis.append(block_diag([rot(a, b)] * m))
        qs.append(herm_block(s, t))
        meta.append({"field": f"Q(√-{b * b})", "pair": (a, b), "m": m, "places": 1, "planted_negative": sig})
    if rng.random() < 0.5:
        E = quartic_field(qq, 1, -11)
        bv = beta_vec(E, qq)
        m = rng.randint(1, 2)
        hs: list[list[list[F]]] = [[[F(0)] * 4 for _ in range(m)] for _ in range(m)]
        for i in range(m):
            x, y = rng.choice([(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (2, -1), (-2, 1)])
            hs[i][i] = [F(x) * (1 if k == 0 else 0) + F(y) * bv[k] for k in range(4)]
            for j in range(i + 1, m):
                z = [F(rng.randint(-1, 1)) for _ in range(4)] if rng.random() < 0.6 else [F(0)] * 4
                hs[i][j] = z
                hs[j][i] = [sum((E["sigma"][k][l] * z[l] for l in range(4)), F(0)) for k in range(4)]
        pi4, q4 = quartic_world(qq, 1, -11, m, hs, [F(1), F(0), F(0), F(0)])
        pis.append(pi4)
        qs.append(q4)
        meta.append({"field": "quartic CM, E₀ = Q(√45)", "m": m, "places": 2})
    return block_diag(pis), block_diag(qs), meta


def law_observations(seeds: list[int]) -> list[dict[str, Any]]:
    """For each world and each derogatory block: `(m, place signatures, exact s₋ of the trace form)`."""
    obs = []
    for sd in seeds:
        pi, q, _ = random_world(sd)
        for b in blocks(pi, q, 5):
            if b.multiplicity >= 2 and b.kind != "tate" and b.inertia[2] == 0 and b.places:
                obs.append(
                    {"seed": sd, "m": b.multiplicity, "places": b.places, "s_minus": b.inertia[1], "degree": b.degree}
                )
    return obs


def mine_laws(train: list[dict[str, Any]], held: list[dict[str, Any]]) -> dict[str, Any]:
    """Keep the candidate laws consistent with every training observation; test the survivors on held-out ones."""
    out: dict[str, Any] = {"train": len(train), "held_out": len(held), "laws": {}}
    for name, law in LAWS.items():
        tr_ok = all(law(o["m"], o["places"]) == o["s_minus"] for o in train)
        ho = [law(o["m"], o["places"]) == o["s_minus"] for o in held]
        out["laws"][name] = {"train_consistent": tr_ok, "held_out_agree": sum(ho), "held_out": len(ho)}
    out["survivors"] = [
        k for k, v in out["laws"].items() if v["train_consistent"] and v["held_out_agree"] == v["held_out"]
    ]
    return out


# ---------------------------------------------------------------------------------------------- U4 with correspondences


def adjoint(q: Mat, x: Mat) -> Mat:
    """The `Q`-adjoint `Q⁻¹ xᵀ Q`."""
    from gaimua.discover.refine import _rank  # noqa: F401, PLC0415

    return mul(mul(inv(q), tr(x)), q)


def inv(a: Mat) -> Mat:
    n = len(a)
    m = [list(r) + e for r, e in zip(a, eye(n), strict=True)]
    for c in range(n):
        piv = next(i for i in range(c, n) if m[i][c] != 0)
        m[c], m[piv] = m[piv], m[c]
        f = m[c][c]
        m[c] = [x / f for x in m[c]]
        for i in range(n):
            if i != c and m[i][c] != 0:
                g = m[i][c]
                m[i] = [x - g * y for x, y in zip(m[i], m[c], strict=True)]
    return [r[n:] for r in m]


def span_basis(ms: list[Mat]) -> list[Mat]:
    n = len(ms[0])
    rows: list[list[F]] = []
    out: list[Mat] = []
    for x in ms:
        v = [x[i][j] for i in range(n) for j in range(n)]
        cand = rows + [v]
        if _rank_rows(cand) > len(rows):
            rows.append(v)
            out.append(x)
    return out


def _rank_rows(rows: list[list[F]]) -> int:
    from gaimua.discover.refine import _rank  # noqa: PLC0415

    return _rank([list(r) for r in rows]) if rows else 0


def algebra(gens: list[Mat], cap: int = 64) -> list[Mat]:
    """A basis of the unital algebra generated by `gens` (exact; closure under products)."""
    n = len(gens[0])
    basis = span_basis([eye(n), *gens])
    grew = True
    while grew and len(basis) < cap:
        grew = False
        for a in list(basis):
            for g in gens:
                new = span_basis([*basis, mul(a, g)])
                if len(new) > len(basis):
                    basis = new
                    grew = True
    return basis


def sa_part(q: Mat, basis: list[Mat]) -> list[Mat]:
    """A basis of the self-adjoint elements of the span (`x ↦ (x + x†)/2` on the basis, then a span basis)."""
    xs = [scale(add(x, adjoint(q, x)), F(1, 2)) for x in basis]
    xs = [x for x in xs if any(v != 0 for r in x for v in r)]
    return span_basis(xs) if xs else []


def algebra_route(pi: Mat, q: Mat, corrs: list[Mat]) -> dict[str, Any]:
    """U4: the algebra `A` generated by `π` and the given algebraic correspondences (†-closed by adding adjoints);
    its self-adjoint part, the exact inertia of `tr(φ²)` there, and whether `A` lies in `ℝ[π]`."""
    gens = [pi, *corrs, *[adjoint(q, c) for c in corrs]]
    a = algebra(gens)
    s = sa_part(q, a)
    ine = inertia(trace_form(s)) if s else (0, 0, 0)
    fa = algebra([pi])
    return {
        "dim_A": len(a),
        "dim_sa": len(s),
        "inertia": ine,
        "positive": ine[1] == 0 and ine[2] == 0,
        "in_frobenius_algebra": len(span_basis([*fa, *a])) == len(fa),
        "sa_basis": s,
    }


# ---------------------------------------------------------------------------------------------- U5: tori by search


def polarizing_in(q: Mat, gens: list[Mat], rng: random.Random, tries: int = 60) -> Mat | None:
    """Search the commutative †-algebra generated by `gens` (which commute) for a self-adjoint `C` with `Q C`
    positive definite (a polarizing element; `CMEdge.rosati_op` then gives positivity of every self-adjoint element
    commuting with `C`). Exact verification of each candidate."""
    t = algebra(gens)
    s = sa_part(q, t)
    if not s:
        return None
    n = len(q)
    for k in range(tries):
        coeffs = [F(rng.randint(-4, 4)) for _ in s]
        if k == 0:
            coeffs = [F(int(i == 0)) for i in range(len(s))]
        c = [[sum((co * x[i][j] for co, x in zip(coeffs, s, strict=True)), F(0)) for j in range(n)] for i in range(n)]
        qc = mul(q, c)
        if inertia(qc) == (n, 0, 0):
            return c
    return None


def torus_search(pi: Mat, q: Mat, corrs: list[Mat], seed: int = 0) -> dict[str, Any]:
    """U5: for every self-adjoint element `φ` of the basis of the algebra generated by `π` and the correspondences,
    a torus `ℝ[π, φ]` with a polarizing element; a found torus certifies `tr(φ²) > 0`."""
    rng = random.Random(seed)
    ar = algebra_route(pi, q, corrs)
    found, missing = 0, 0
    contradictions = 0
    for phi in ar["sa_basis"]:
        if mul(phi, pi) != mul(pi, phi):
            missing += 1
            continue
        c = polarizing_in(q, [pi, phi], rng)
        if c is None:
            missing += 1
        else:
            found += 1
            if trace(mul(phi, phi)) <= 0 and any(v != 0 for r in phi for v in r):
                contradictions += 1
    return {
        "algebra": {k: v for k, v in ar.items() if k != "sa_basis"},
        "tori_found": found,
        "tori_missing": missing,
        "contradictions": contradictions,
    }


def derived_isometry(pi: Mat, q: Mat, rng: random.Random) -> Mat | None:
    """The cohomological shadow of an autoequivalence: a `Q`-isometry commuting with `π` (Cayley transform of a random
    skew element of the commutant). Its self-adjoint part `g + g†` is the class the engine tests."""
    n = len(pi)
    csa = commutant_sa(pi, q)
    # skew elements: π-commuting x with x† = −x; build from products of two self-adjoint ones
    if len(csa) < 2:
        return None
    a, b = rng.sample(csa, 2)
    x = add(mul(a, b), mul(b, a), -1)
    if all(v == 0 for r in x for v in r):
        return None
    try:
        return mul(add(eye(n), x), inv(add(eye(n), x, -1)))
    except StopIteration:
        return None
