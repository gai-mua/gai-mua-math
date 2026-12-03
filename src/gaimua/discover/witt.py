"""The Witt / L-theory calculus of plan v9 (E21), the Wu / Steenrod mod-2 module (E24) and the local-symbol window (E26).

E21 works with exact rational quadratic spaces `(V, Q)` and isometries `g`:
* square classes, discriminants and Hasse invariants (through `attack.localinv`);
* the **spinor norm** `θ(g)`, defined as the determinant of Wall's form on `(1 − g)V`, `[u, v] = Q(u, w)` with
  `v = (1 − g)w` (Zassenhaus 1962). With this convention `θ(r_v) = [Q(v, v)/2]`, so a reflection in a vector of
  square 2 (a vanishing cycle of a fourfold) has trivial spinor norm;
* the type-(1, 1) formulas of `SpinorTate`:
  - `disc(V⁻) ≡ 2 θ(g) P_W(−1)`,
  - `disc(V⁺) disc(V⁻) ≡ disc(V) det(1 − g² | W)`,
  - `θ(g₀) ≡ det(1 + g₀)` when `g₀` has no eigenvalue ±1.

`spinor_checks` tests all of this on exact data worlds, and checks that sign-flipped fakes are refused:
* random block worlds in a hidden basis: rational rotations of binary forms, plus the two Tate lines;
* random products of reflections;
* the root lattices `E₈` and `D_n`, whose reflections in roots model Picard–Lefschetz monodromy.

E24: for a smooth ample hypersurface fourfold in a product of projective spaces, the class `v₄ = c₂ + c₁²` is
characteristic for the unimodular lattice `H⁴(X, ℤ)` (Wu's formula: `v₄ = w₄ + w₂²`, `w_{2i} = c_i mod 2`). So
`σ ≡ v₄² (mod 8)` (van der Blij). `wu_check` compares, for every family of the universe, `σ` from the Hodge numbers
(`intersect.hodge4`) with `v₄²` from the Chern classes: an independent gate on both computations. For integral
algebraic classes the same formula gives `z² ≡ v₄ · z (mod 2)` (Brosnan's Steenrod squares on Chow groups), the
2-adic constraint used by E28.

E26: `smod4_from_local` reads `s₋ mod 4` of a rational form from its discriminant and its finite Hasse invariants (the
product formula), as Ancona–Marmora do. `window_check` tests it on random forms. The crystalline input (the Hilbert
symbol at `p` of a Tate space from a Frobenius matrix) is an interface. No Frobenius matrices are computed in this
version (stated, not hidden).
"""

from __future__ import annotations

from fractions import Fraction as F
from random import Random
from typing import Any

from gaimua.attack import localinv as LI
from gaimua.discover import endworld as EW
from gaimua.discover import intersect as I

Mat = list[list[F]]


# ------------------------------------------------------------------ exact linear algebra


def mat(rows: list[list[Any]]) -> Mat:
    return [[F(x) for x in r] for r in rows]


def eye(n: int) -> Mat:
    return [[F(int(i == j)) for j in range(n)] for i in range(n)]


def mul(A: Mat, B: Mat) -> Mat:
    return [[sum((A[i][k] * B[k][j] for k in range(len(B))), F(0)) for j in range(len(B[0]))] for i in range(len(A))]


def tr(A: Mat) -> Mat:
    return [list(r) for r in zip(*A, strict=True)]


def add(A: Mat, B: Mat, s: int = 1) -> Mat:
    return [[a + s * b for a, b in zip(r, t, strict=True)] for r, t in zip(A, B, strict=True)]


def det(A: Mat) -> F:
    M = [list(r) for r in A]
    n, d = len(M), F(1)
    for c in range(n):
        piv = next((r for r in range(c, n) if M[r][c] != 0), None)
        if piv is None:
            return F(0)
        if piv != c:
            M[c], M[piv] = M[piv], M[c]
            d = -d
        d *= M[c][c]
        for r in range(c + 1, n):
            f = M[r][c] / M[c][c]
            if f:
                M[r] = [x - f * y for x, y in zip(M[r], M[c], strict=True)]
    return d


def inv(A: Mat) -> Mat:
    n = len(A)
    M = [list(r) + [F(int(i == j)) for j in range(n)] for i, r in enumerate(A)]
    for c in range(n):
        piv = next(r for r in range(c, n) if M[r][c] != 0)
        M[c], M[piv] = M[piv], M[c]
        pv = M[c][c]
        M[c] = [x / pv for x in M[c]]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c]
                M[r] = [x - f * y for x, y in zip(M[r], M[c], strict=True)]
    return [r[n:] for r in M]


def kernel(A: Mat) -> list[list[F]]:
    """A basis of `{x : A x = 0}`."""
    m, n = len(A), len(A[0])
    M = [list(r) for r in A]
    pivcols, row = [], 0
    for c in range(n):
        piv = next((r for r in range(row, m) if M[r][c] != 0), None)
        if piv is None:
            continue
        M[row], M[piv] = M[piv], M[row]
        pv = M[row][c]
        M[row] = [x / pv for x in M[row]]
        for r in range(m):
            if r != row and M[r][c] != 0:
                f = M[r][c]
                M[r] = [x - f * y for x, y in zip(M[r], M[row], strict=True)]
        pivcols.append(c)
        row += 1
        if row == m:
            break
    free = [c for c in range(n) if c not in pivcols]
    basis = []
    for fc in free:
        v = [F(0)] * n
        v[fc] = F(1)
        for i, pc in enumerate(pivcols):
            v[pc] = -M[i][fc]
        basis.append(v)
    return basis


def charpoly(A: Mat) -> list[F]:
    """Coefficients of `det(t − A)`, highest first (Faddeev–LeVerrier)."""
    n = len(A)
    c = [F(1)]
    Mk = eye(n)
    AM = mul(A, Mk)
    for k in range(1, n + 1):
        AM = mul(A, Mk)
        ck = -sum((AM[i][i] for i in range(n)), F(0)) / k
        c.append(ck)
        Mk = [[AM[i][j] + (ck if i == j else 0) for j in range(n)] for i in range(n)]
    return c


def peval(c: list[F], x: F) -> F:
    s = F(0)
    for a in c:
        s = s * x + a
    return s


def pdiv_root(c: list[F], r: F) -> tuple[list[F], F]:
    """Synthetic division of the polynomial by `t − r`: quotient and remainder."""
    out, acc = [], F(0)
    for a in c:
        acc = acc * r + a
        out.append(acc)
    return out[:-1], out[-1]


def split_pm1(c: list[F]) -> tuple[int, int, list[F]]:
    """`P = (t − 1)^a (t + 1)^b P_W`: returns `(a, b, P_W)`."""
    a = b = 0
    while len(c) > 1:
        q, rem = pdiv_root(c, F(1))
        if rem != 0:
            break
        c, a = q, a + 1
    while len(c) > 1:
        q, rem = pdiv_root(c, F(-1))
        if rem != 0:
            break
        c, b = q, b + 1
    return a, b, c


# ------------------------------------------------------------------ square classes and spinor norms


def sq(x: F) -> int:
    """The squarefree integer in the square class of `x ≠ 0`."""
    return EW.sqfree_int(F(x))


def gram(Q: Mat, vecs: list[list[F]]) -> Mat:
    return [
        [sum((u[i] * Q[i][j] * v[j] for i in range(len(u)) for j in range(len(v))), F(0)) for v in vecs] for u in vecs
    ]


def disc_sub(Q: Mat, vecs: list[list[F]]) -> int:
    return sq(det(gram(Q, vecs)))


def spinor(Q: Mat, g: Mat) -> int:
    """`θ(g)` as the determinant of Wall's form on `(1 − g)V` (1 if `g = 1`)."""
    n = len(Q)
    one_g = add(eye(n), g, -1)
    cols, ws = [], []
    for j in range(n):
        u = [one_g[i][j] for i in range(n)]
        trial = [*cols, u]
        if len(kernel(trial)) == n - len(trial):  # independent
            cols, ws = trial, [*ws, [F(int(i == j)) for i in range(n)]]
    if not cols:
        return 1
    B = [[sum((u[i] * Q[i][k] * w[k] for i in range(n) for k in range(n)), F(0)) for w in ws] for u in cols]
    return sq(det(B))


def reflection(Q: Mat, v: list[F]) -> Mat:
    n = len(Q)
    qv = sum((v[i] * Q[i][j] * v[j] for i in range(n) for j in range(n)), F(0))
    Qv = [sum((Q[i][j] * v[j] for j in range(n)), F(0)) for i in range(n)]
    return [[F(int(i == j)) - 2 * v[i] * Qv[j] / qv for j in range(n)] for i in range(n)]


def is_isometry(Q: Mat, g: Mat) -> bool:
    return mul(tr(g), mul(Q, g)) == Q


def type11_data(Q: Mat, g: Mat) -> dict[str, Any]:
    """The Tate structure and the invariants of `SpinorTate` for an isometry `g`."""
    n = len(Q)
    a, b, PW = split_pm1(charpoly(g))
    Vp = kernel(add(g, eye(n), -1))
    Vm = kernel(add(g, eye(n), 1))
    g2 = mul(g, g)
    out: dict[str, Any] = {"a": a, "b": b, "dimVp": len(Vp), "dimVm": len(Vm)}
    out["theta"] = spinor(Q, g)
    out["PW1"], out["PWm1"] = peval(PW, F(1)), peval(PW, F(-1))
    out["detW1mg2"] = out["PW1"] * out["PWm1"]
    out["discV"] = sq(det(Q))
    out["discVp"] = disc_sub(Q, Vp) if Vp else 1
    out["discVm"] = disc_sub(Q, Vm) if Vm else 1
    _ = g2
    return out


# ------------------------------------------------------------------ data worlds


def _rot(d: int, t: F) -> tuple[Mat, Mat]:
    c = (1 - d * t * t) / (1 + d * t * t)
    s = 2 * t / (1 + d * t * t)
    return mat([[1, 0], [0, d]]), [[c, -d * s], [s, c]]


def _blockdiag(blocks: list[Mat]) -> Mat:
    n = sum(len(b) for b in blocks)
    M = [[F(0)] * n for _ in range(n)]
    o = 0
    for b in blocks:
        for i in range(len(b)):
            for j in range(len(b)):
                M[o + i][o + j] = b[i][j]
        o += len(b)
    return M


def block_world(rng: Random, kW: int, tate: tuple[int, int]) -> tuple[Mat, Mat]:
    """A hidden-basis world: `tate = (a, b)` lines with eigenvalues +1, −1 and `kW` rotation blocks without roots of
    unity, conjugated by a random integral change of basis."""
    Qs, gs = [], []
    for _ in range(tate[0]):
        Qs.append(mat([[rng.choice([1, 2, 3, 5, 6, 7, -1, -2, -3])]]))
        gs.append(mat([[1]]))
    for _ in range(tate[1]):
        Qs.append(mat([[rng.choice([1, 2, 3, 5, 6, 7, -1, -2, -3])]]))
        gs.append(mat([[-1]]))
    while len(gs) < tate[0] + tate[1] + kW:
        d = rng.choice([1, 2, 3, 5, 6, 7, 10, -1, -2, -3])
        t = F(rng.randint(1, 7), rng.randint(1, 7))
        if 1 + d * t * t == 0:
            continue
        Qb, gb = _rot(d, t)
        c = gb[0][0]
        if 2 * c in (F(0), F(1), F(-1), F(2), F(-2)):
            continue
        sgn = rng.choice([1, -1, 2, 3])
        Qs.append([[x * sgn for x in r] for r in Qb])
        gs.append(gb)
    Q, g = _blockdiag(Qs), _blockdiag(gs)
    n = len(Q)
    while True:
        P = [[F(rng.randint(-2, 2) + (3 if i == j else 0)) for j in range(n)] for i in range(n)]
        if det(P) != 0:
            break
    return mul(tr(P), mul(Q, P)), mul(inv(P), mul(g, P))


def e8() -> Mat:
    """The Cartan matrix of `E₈`: the Gram matrix of the simple roots (square 2)."""
    edges = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (2, 7)]
    M = [[F(2 if i == j else 0) for j in range(8)] for i in range(8)]
    for i, j in edges:
        M[i][j] = M[j][i] = F(-1)
    return M


def dn(n: int) -> Mat:
    M = [[F(2 if i == j else 0) for j in range(n)] for i in range(n)]
    for i in range(n - 2):
        M[i][i + 1] = M[i + 1][i] = F(-1)
    M[n - 3][n - 1] = M[n - 1][n - 3] = F(-1)
    return M


# ------------------------------------------------------------------ the checks


def spinor_checks(worlds: int = 40, seed: int = 69) -> dict[str, Any]:
    rng = Random(seed)
    out: dict[str, Any] = {}
    # T1: θ(r_v) = [Q(v, v)/2]; = 1 for roots.
    t1 = ok1 = 0
    for _ in range(worlds):
        Q, _g = block_world(rng, 2, (1, 1))
        n = len(Q)
        v = [F(rng.randint(-3, 3)) for _ in range(n)]
        qv = sum((v[i] * Q[i][j] * v[j] for i in range(n) for j in range(n)), F(0))
        if qv == 0:
            continue
        r = reflection(Q, v)
        t1 += 1
        ok1 += is_isometry(Q, r) and spinor(Q, r) == sq(qv / 2)
    out["T1_reflection"] = (ok1, t1)
    # T2: multiplicativity on products of reflections.
    t2 = ok2 = 0
    for _ in range(worlds):
        Q, _g = block_world(rng, 2, (0, 0))
        n = len(Q)
        refl, expect = eye(n), 1
        for _k in range(rng.randint(1, 4)):
            v = [F(rng.randint(-2, 2)) for _ in range(n)]
            qv = sum((v[i] * Q[i][j] * v[j] for i in range(n) for j in range(n)), F(0))
            if qv == 0:
                continue
            refl = mul(refl, reflection(Q, v))
            expect = sq(F(expect) * qv / 2)
        t2 += 1
        ok2 += spinor(Q, refl) == expect
    out["T2_homomorphism"] = (ok2, t2)
    # T3: type-(1, 1) formulas in hidden bases.
    t3 = ok3 = fake = 0
    for _ in range(worlds):
        Q, g = block_world(rng, rng.randint(1, 3), (1, 1))
        d = type11_data(Q, g)
        if (d["a"], d["b"]) != (1, 1):
            continue
        t3 += 1
        f1 = d["discVm"] == sq(2 * F(d["theta"]) * d["PWm1"])
        f2 = sq(F(d["discVp"]) * d["discVm"]) == sq(F(d["discV"]) * d["detW1mg2"])
        ok3 += f1 and f2
        fake += d["discVm"] == sq(-2 * F(d["theta"]) * d["PWm1"])  # the sign-flipped law
    out["T3_type11"] = (ok3, t3)
    out["T3_fake_accepted"] = fake
    # T4: transport — root reflections do not move θ (E₈, D₅, D₇).
    t4 = ok4 = 0
    for Q in (e8(), dn(5), dn(7)):
        n = len(Q)
        for _ in range(worlds // 2):
            g0 = eye(n)
            for _k in range(2):
                v = [F(rng.randint(-2, 2)) for _ in range(n)]
                qv = sum((v[i] * Q[i][j] * v[j] for i in range(n) for j in range(n)), F(0))
                if qv:
                    g0 = mul(g0, reflection(Q, v))
            g = g0
            for _k in range(rng.randint(1, 6)):
                i = rng.randrange(n)
                g = mul(g, reflection(Q, [F(int(j == i)) for j in range(n)]))
            t4 += 1
            ok4 += spinor(Q, g) == spinor(Q, g0)
    out["T4_transport"] = (ok4, t4)
    # T5: θ(g₀) ≡ det(1 + g₀) for Tate-free g₀.
    t5 = ok5 = 0
    for _ in range(worlds):
        Q, g = block_world(rng, rng.randint(1, 3), (0, 0))
        n = len(Q)
        t5 += 1
        ok5 += spinor(Q, g) == sq(det(add(eye(n), g)))
    out["T5_tatefree"] = (ok5, t5)
    out["all"] = ok1 == t1 and ok2 == t2 and ok3 == t3 and ok4 == t4 and ok5 == t5 and t3 > 0 and fake < t3
    return out


def wu_check(max_deg: int = 6) -> dict[str, Any]:
    """`σ ≡ v₄² (mod 8)` on every ample hypersurface fourfold of the universe."""
    from gaimua.discover import universe as U  # noqa: PLC0415

    tot = ok = 0
    bad = []
    for f in U.enumerate_universe(max_deg):
        dims, D = f["dims"], f["deg"]
        if any(x == 0 for x in D):
            continue
        h = I.hodge4(dims, D)
        h11 = len(dims)
        sigma = 2 * h["h40"] - 2 * h["h31"] + h["h22"] + 2 - 2 * h11
        c = I.chern_ci(dims, [D])
        c1 = {k: v for k, v in c.items() if sum(k) == 1}
        c2 = {k: v for k, v in c.items() if sum(k) == 2}
        v4 = dict(c2)
        for k, x in I._mul(c1, c1, dims).items():
            v4[k] = v4.get(k, 0) + x
        vv = I.integral(dims, [D], I._mul(v4, v4, dims))
        tot += 1
        if (sigma - vv) % 8 == 0:
            ok += 1
        else:
            bad.append((dims, D, sigma, vv))
    return {"families": tot, "consistent": ok, "bad": bad[:10]}


def smod4_from_local(f: tuple[int, ...]) -> int:
    """`s₋ mod 4` of a diagonal integral form from its discriminant and its finite Hasse invariants."""
    d = 1
    for x in f:
        d *= x
    primes = {2}
    for x in f:
        primes |= set(EW.factor(abs(x)).keys())
    prod_fin = 1
    for p in primes:
        prod_fin *= LI.hasse(f, p)
    eps_inf = prod_fin  # product formula: ∏_v ε_v = 1
    m2 = 0 if d > 0 else 1  # s₋ mod 2
    # ε_∞ = (−1)^{s₋(s₋−1)/2}: s₋ ≡ 0, 1 → +1; 2, 3 → −1
    return (0 if eps_inf == 1 else 2) + m2 if m2 == 0 else (1 if eps_inf == 1 else 3)


def window_check(trials: int = 300, seed: int = 26) -> dict[str, Any]:
    rng = Random(seed)
    ok = 0
    for _ in range(trials):
        f = tuple(rng.choice([1, 2, 3, 5, 6, 7, 10, 11, 13, -1, -2, -3, -5, -6, -7]) for _ in range(rng.randint(1, 7)))
        s_minus = sum(1 for x in f if x < 0)
        ok += smod4_from_local(f) == s_minus % 4
    return {"trials": trials, "agree": ok}


__all__ = [
    "block_world",
    "charpoly",
    "dn",
    "e8",
    "reflection",
    "smod4_from_local",
    "spinor",
    "spinor_checks",
    "split_pm1",
    "type11_data",
    "window_check",
    "wu_check",
]
