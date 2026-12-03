"""Total Lie algebras of graded rings (plan v19.1 U1, D82): engine-general.

Looijenga–Lunts (1997): on the cohomology H* of a compact Kähler manifold of dimension d, every Lefschetz class
x ∈ H² gives an sl₂-triple (L_x, H, Λ_x), H = (j − d) on H^j; the Lie algebra they generate is the total Lie algebra
g_tot, semisimple. For hyperkähler manifolds it is so(4, b₂ − 2) (Looijenga–Lunts, Verbitsky), and its decomposition of
H* is known (Green–Kim–Laza–Robles). This module computes all of it from ring data alone, so the engine can find
hidden symmetry in any world whose cohomology ring it has, and cut a block of H^d into smaller pieces.

* Rings (`Ring`): graded pieces H^j and the multiplication operators L_i by a basis of H², as blocks H^j → H^{j+2}.
  Constructors: `gorenstein(F)` (the ring Sym/Ann(F) of a form F, realised as the span of the derivatives of F; the
  hyperkähler case is F = q^n, the Verbitsky component), `exterior(b1)` (complex tori), `b2_one(d, middle)` (b₂ = 1,
  e.g. hypersurfaces), `tensor(A, B)` (products, even cohomology).
* `analyse(ring)`: Lefschetz classes; Λ_x from the primitive decomposition; the bracket closure graded by H-degree; the
  trace form tr(XY) on H* and its signature; the rank (centraliser of a generic element); the root system (joint
  eigenvalues of that Cartan subalgebra, simple roots, Cartan matrix, Dynkin type); the isotypic decomposition of H*
  and of H^d under the degree-0 part g₀ (Casimir eigenspaces).

Numerics: float64 (numpy). Every rank decision records its singular-value gap; the result says whether all gaps are
≥ 10⁶. The computation is a discovery, not a proof: a structure found here enters the knowledge layer with its gaps,
and with the literature card that states the theorem.
"""
# pyright: reportOptionalMemberAccess=false, reportMissingImports=false

from __future__ import annotations

import itertools
import math
import random
from dataclasses import dataclass, field
from typing import Any

try:
    import numpy as np
except ImportError:  # the engine environment has no numpy; the stage runs this module in the system Python
    np = None  # type: ignore[assignment]

Blocks = dict[int, Any]  # source degree j -> matrix H^j -> H^{j+k}


@dataclass
class Op:
    k: int
    b: Blocks

    def __add__(self, o: Op) -> Op:
        out = dict(self.b)
        for j, m in o.b.items():
            out[j] = out[j] + m if j in out else m
        return Op(self.k, out)

    def scale(self, c: float) -> Op:
        return Op(self.k, {j: c * m for j, m in self.b.items()})


def mul(a: Op, b: Op) -> Op:
    out: Blocks = {}
    for j, m in b.b.items():
        t = j + b.k
        if t in a.b:
            out[j] = a.b[t] @ m
    return Op(a.k + b.k, out)


def bracket(a: Op, b: Op) -> Op:
    x, y = mul(a, b), mul(b, a)
    out = dict(x.b)
    for j, m in y.b.items():
        out[j] = out[j] - m if j in out else -m
    return Op(a.k + b.k, out)


@dataclass
class Ring:
    name: str
    d: int  # complex dimension
    size: dict[int, int]  # cohomological degree j -> dim H^j
    L: list[Op]  # multiplication by a basis of H² (degree 2)
    note: str = ""

    def degrees(self) -> list[int]:
        return sorted(j for j, s in self.size.items() if s > 0)

    def total(self) -> int:
        return sum(self.size.values())


# ---------------------------------------------------------------------------------------------- rings


def _monos(n: int, m: int) -> list[tuple[int, ...]]:
    out = []
    for c in itertools.combinations_with_replacement(range(n), m):
        e = [0] * n
        for i in c:
            e[i] += 1
        out.append(tuple(e))
    return out


def gorenstein(F: dict[tuple[int, ...], float], n: int, name: str = "", note: str = "") -> Ring:
    """Sym(V)/Ann(F) for a form F of degree N on V = Q^n: H^{2k} = span of the k-th derivatives of F (forms of
    degree N − k), multiplication by x_i = ∂_i. Here d = N and H² = V (if the first derivatives are independent)."""
    N = sum(next(iter(F)))
    idx = {m: {e: i for i, e in enumerate(_monos(n, m))} for m in range(N + 1)}

    def vec(p: dict[tuple[int, ...], float], m: int) -> Any:
        v = np.zeros(len(idx[m]))
        for e, c in p.items():
            v[idx[m][e]] = c
        return v

    def deriv_mat(m: int, i: int) -> Any:  # ∂_i : forms of degree m -> degree m − 1
        D = np.zeros((len(idx[m - 1]), len(idx[m])))
        for e, col in idx[m].items():
            if e[i]:
                e2 = list(e)
                e2[i] -= 1
                D[idx[m - 1][tuple(e2)], col] = e[i]
        return D

    Q = [vec(F, N)[:, None] / np.linalg.norm(vec(F, N))]
    L: list[Blocks] = [{} for _ in range(n)]
    for k in range(N):
        m = N - k
        Ds = [deriv_mat(m, i) for i in range(n)]
        imgs = np.hstack([D @ Q[k] for D in Ds])
        u, s, _ = np.linalg.svd(imgs, full_matrices=False)
        r = int((s > s[0] * 1e-9).sum()) if s.size else 0
        Qn = u[:, :r]
        Q.append(Qn)
        for i in range(n):
            L[i][2 * k] = Qn.T @ (Ds[i] @ Q[k])
    size = {2 * k: Q[k].shape[1] for k in range(N + 1)}
    return Ring(name or f"Gorenstein(deg {N}, n={n})", N, size, [Op(2, b) for b in L], note)


def verbitsky(A: list[list[int]], n: int, name: str = "") -> Ring:
    """F = q^n with q(x) = xᵀAx: the subring generated by H² of a hyperkähler 2n-fold with BBF form A (Verbitsky);
    for K3^[n], n ≤ 2, and K3 (n = 1) it is all of H*."""
    b = len(A)
    q: dict[tuple[int, ...], float] = {}
    for i in range(b):
        for j in range(b):
            if A[i][j]:
                e = [0] * b
                e[i] += 1
                e[j] += 1
                q[tuple(e)] = q.get(tuple(e), 0) + A[i][j]
    F = {tuple([0] * b): 1.0}
    for _ in range(n):
        G: dict[tuple[int, ...], float] = {}
        for e1, c1 in F.items():
            for e2, c2 in q.items():
                e = tuple(x + y for x, y in zip(e1, e2, strict=True))
                G[e] = G.get(e, 0) + c1 * c2
        F = G
    return gorenstein(F, b, name or f"Verbitsky(b2={b}, n={n})", "F = q^n (Fujiki relation)")


def exterior(b1: int, name: str = "") -> Ring:
    """H* = ∧*V, V = H¹ of dimension b1 = 2g (complex torus of dimension g); H² = ∧²V."""
    subs = {k: list(itertools.combinations(range(b1), k)) for k in range(b1 + 1)}
    pos = {k: {s: i for i, s in enumerate(v)} for k, v in subs.items()}
    L = []
    for a, c in itertools.combinations(range(b1), 2):
        bl: Blocks = {}
        for k in range(b1 - 1):
            M = np.zeros((len(subs[k + 2]), len(subs[k])))
            for s, col in pos[k].items():
                if a in s or c in s:
                    continue
                t = tuple(sorted((a, c, *s)))
                sign = (-1) ** (sum(1 for x in s if x < a) + sum(1 for x in s if x < c))
                M[pos[k + 2][t], col] = sign
            bl[k] = M
        L.append(Op(2, bl))
    return Ring(name or f"torus(b1={b1})", b1 // 2, {k: len(v) for k, v in subs.items()}, L, "exterior algebra")


def b2_one(d: int, middle: int, name: str = "") -> Ring:
    """b₂ = 1, even d: H^{2k} = ⟨h^k⟩ except H^d = ⟨h^{d/2}⟩ ⊕ primitive (dim middle − 1); h · primitive = 0."""
    size = {2 * k: 1 for k in range(d + 1)}
    size[d] = middle
    bl: Blocks = {}
    for j in range(0, 2 * d, 2):
        M = np.zeros((size[j + 2], size[j]))
        M[0, 0] = 1.0
        bl[j] = M
    return Ring(name or f"b2=1(d={d}, b_d={middle})", d, size, [Op(2, bl)], "b2 = 1")


def tensor(A: Ring, B: Ring, name: str = "") -> Ring:
    """X × Y with only even cohomology: H^n = ⊕ H^i(X) ⊗ H^{n−i}(Y); L of H²(X) ⊗ 1 and 1 ⊗ H²(Y)."""
    assert all(j % 2 == 0 for j in A.size) and all(j % 2 == 0 for j in B.size)  # noqa: PT018
    pieces: dict[int, list[tuple[int, int]]] = {}
    for i in A.degrees():
        for j in B.degrees():
            pieces.setdefault(i + j, []).append((i, j))
    off: dict[int, dict[tuple[int, int], int]] = {}
    size: dict[int, int] = {}
    for n, prs in sorted(pieces.items()):
        o = 0
        off[n] = {}
        for pr in prs:
            off[n][pr] = o
            o += A.size[pr[0]] * B.size[pr[1]]
        size[n] = o
    L = []
    for side, R in ((0, A), (1, B)):
        for op in R.L:
            bl: Blocks = {}
            for n, prs in pieces.items():
                if n + 2 not in size:
                    continue
                M = np.zeros((size[n + 2], size[n]))
                for i, j in prs:
                    src = off[n][(i, j)]
                    if side == 0 and i in op.b:
                        tgt = off[n + 2].get((i + 2, j))
                        if tgt is not None:
                            blk = np.kron(op.b[i], np.eye(B.size[j]))
                            M[tgt : tgt + blk.shape[0], src : src + blk.shape[1]] += blk
                    if side == 1 and j in op.b:
                        tgt = off[n + 2].get((i, j + 2))
                        if tgt is not None:
                            blk = np.kron(np.eye(A.size[i]), op.b[j])
                            M[tgt : tgt + blk.shape[0], src : src + blk.shape[1]] += blk
                bl[n] = M
            L.append(Op(2, bl))
    return Ring(name or f"{A.name} x {B.name}", A.d + B.d, size, L, "product (even cohomology)")


# ---------------------------------------------------------------------------------------------- sl2 triples


@dataclass
class Gaps:
    worst: float = math.inf
    log: list[tuple[str, float]] = field(default_factory=list[tuple[str, float]])

    def add(self, what: str, s: Any, r: int) -> None:
        """Record the gap of a rank decision r on singular values s (descending)."""
        if s.size == 0:
            return
        hi = s[r - 1] if r > 0 else s[0]
        lo = s[r] if r < s.size else 0.0
        g = (hi / lo) if lo > 0 else math.inf
        if r == 0:
            g = math.inf if s[0] < 1e-12 else 1.0 / (s[0] + 1e-300)
        self.worst = min(self.worst, g)
        if g < 1e6:
            self.log.append((what, g))


def _rank(M: Any, gaps: Gaps, what: str, rel: float = 1e-9) -> int:
    if M.size == 0:
        return 0
    s = np.linalg.svd(M, compute_uv=False)
    r = int((s > max(s[0], 1e-300) * rel).sum()) if s[0] > 1e-12 else 0
    gaps.add(what, s, r)
    return r


def L_of(ring: Ring, x: Any) -> Op:
    out = Op(2, {})
    for c, op in zip(x, ring.L, strict=True):
        if c:
            out = out + op.scale(float(c))
    return out


def power(op: Op, m: int, d_src: int) -> Any:
    """The block of op^m starting at degree d_src (identity if m = 0)."""
    M = None
    j = d_src
    for _ in range(m):
        B = op.b.get(j)
        if B is None:
            return None
        M = B if M is None else B @ M
        j += op.k
    return M


def is_lefschetz(ring: Ring, x: Any, gaps: Gaps) -> bool:
    Lx = L_of(ring, x)
    for j in ring.degrees():
        if j >= ring.d:
            break
        P = power(Lx, ring.d - j, j)
        n = ring.size[j]
        if P is None or P.shape != (ring.size.get(2 * ring.d - j, 0), n) or _rank(P, gaps, f"HL deg {j}") < n:
            return False
    return True


def null(M: Any) -> Any:
    if M.shape[0] == 0:
        return np.eye(M.shape[1])
    _, s, vt = np.linalg.svd(M)
    r = int((s > max(s[0], 1e-300) * 1e-9).sum()) if s.size and s[0] > 1e-12 else 0
    return vt[r:].T


def lam(ring: Ring, Lx: Op) -> Op:
    """Λ_x of the sl₂-triple (L_x, H, Λ_x), from the primitive decomposition: on L^r α, α ∈ P^m primitive,
    Λ L^r α = r (d − m − r + 1) L^{r−1} α."""
    d = ring.d
    prim: dict[int, Any] = {}
    for m in ring.degrees():
        if m > d:
            break
        P = power(Lx, d - m + 1, m)
        prim[m] = null(P) if P is not None else np.eye(ring.size[m])
    basis: dict[int, list[tuple[int, int, Any]]] = {}  # degree -> [(m, r, vectors)]
    for m, Pm in prim.items():
        if Pm.shape[1] == 0:
            continue
        v = Pm
        for r in range(0, d - m + 1):
            basis.setdefault(m + 2 * r, []).append((m, r, v))
            if r < d - m:
                v = Lx.b[m + 2 * r] @ v
    out: Blocks = {}
    for j, parts in basis.items():
        if j - 2 not in basis:
            continue
        Bj = np.hstack([v for _, _, v in parts])
        Bt = np.hstack([v for _, _, v in basis[j - 2]])
        coords = np.zeros((Bt.shape[1], Bj.shape[1]))
        col = 0
        tcols = {}
        tc = 0
        for m, r, v in basis[j - 2]:
            tcols[(m, r)] = tc
            tc += v.shape[1]
        for m, r, v in parts:
            w = v.shape[1]
            if r >= 1:
                c = r * (d - m - r + 1)
                t0 = tcols[(m, r - 1)]
                coords[t0 : t0 + w, col : col + w] = c * np.eye(w)
            col += w
        out[j] = Bt @ coords @ np.linalg.inv(Bj)
    return Op(-2, out)


def Hop(ring: Ring) -> Op:
    return Op(0, {j: (j - ring.d) * np.eye(s) for j, s in ring.size.items() if s})


# ---------------------------------------------------------------------------------------------- closure


@dataclass
class Algebra:
    ring: Ring
    keys: dict[int, list[int]]  # degree -> source degrees of its flattening
    Q: dict[int, Any]  # degree -> orthonormal basis (columns) of g_k, flattened
    gaps: Gaps

    def dim(self) -> int:
        return sum(q.shape[1] for q in self.Q.values())

    def unflat(self, k: int, v: Any) -> Op:
        out: Blocks = {}
        o = 0
        for j in self.keys[k]:
            r, c = self.ring.size[j + k], self.ring.size[j]
            out[j] = v[o : o + r * c].reshape(r, c)
            o += r * c
        return Op(k, out)

    def basis(self) -> list[Op]:
        return [self.unflat(k, self.Q[k][:, i]) for k in sorted(self.Q) for i in range(self.Q[k].shape[1])]


def _keys(ring: Ring, k: int) -> list[int]:
    return [j for j in ring.degrees() if (j + k) in ring.size and ring.size[j + k] > 0]


def flat(ring: Ring, op: Op, keys: list[int]) -> Any:
    parts = []
    for j in keys:
        m = op.b.get(j)
        parts.append(m.ravel() if m is not None else np.zeros(ring.size[j + op.k] * ring.size[j]))
    return np.concatenate(parts) if parts else np.zeros(0)


def closure(ring: Ring, gens: list[Op], gaps: Gaps, max_rounds: int = 12, chunk: int = 128) -> Algebra:
    """The Lie algebra generated by `gens`: brackets of the generators with the elements found in the previous
    round, streamed in chunks (each chunk is reduced against the basis found so far before the next is formed, so
    memory stays at one chunk). A bracket whose degree has no room (no pair of degrees j, j + k) is skipped."""
    keys: dict[int, list[int]] = {}
    Q: dict[int, Any] = {}
    full_dim = {}

    def room(k: int) -> int:
        if k not in keys:
            keys[k] = _keys(ring, k)
            full_dim[k] = sum(ring.size[j + k] * ring.size[j] for j in keys[k])
        return full_dim[k]

    def add(ops: list[Op]) -> list[Op]:
        new: list[Op] = []
        by: dict[int, list[Any]] = {}
        for op in ops:
            if room(op.k) == 0:
                continue
            if op.k in Q and Q[op.k].shape[1] >= full_dim[op.k]:
                continue
            by.setdefault(op.k, []).append(flat(ring, op, keys[op.k]))
        for k, vs in by.items():
            V = np.stack(vs, axis=1)
            nr = np.linalg.norm(V, axis=0)
            V = V[:, nr > 1e-9 * ref[0]]  # a bracket that vanishes up to rounding is zero (absolute scale)
            if not V.size:
                continue
            V = V / np.linalg.norm(V, axis=0)
            if k in Q and Q[k].shape[1]:
                V = V - Q[k] @ (Q[k].T @ V)
                V = V - Q[k] @ (Q[k].T @ V)
            nrm = np.linalg.norm(V, axis=0)
            keep = nrm > 1e-8
            gaps.add(f"closure g_{k} (residual norms)", np.sort(nrm)[::-1], int(keep.sum()))
            if not keep.any():
                continue
            u, s_, _ = np.linalg.svd(V[:, keep], full_matrices=False)
            r = int((s_ > 1e-8).sum())
            gaps.add(f"closure g_{k}", s_, r)
            if r:
                Q[k] = np.hstack([Q[k], u[:, :r]]) if k in Q else u[:, :r]
                alg = Algebra(ring, keys, Q, gaps)
                new += [alg.unflat(k, u[:, i]) for i in range(r)]
        return new

    ref = [max((float(np.linalg.norm(flat(ring, g, _keys(ring, g.k)))) for g in gens), default=1.0) ** 2]
    frontier = []
    for c0 in range(0, len(gens), chunk):
        frontier += add(gens[c0 : c0 + chunk])
    for _ in range(max_rounds):
        if not frontier:
            break
        nxt: list[Op] = []
        buf: list[Op] = []
        for f in frontier:
            for g in gens:
                if room(g.k + f.k) == 0:
                    continue
                buf.append(bracket(g, f))
                if len(buf) >= chunk:
                    nxt += add(buf)
                    buf = []
        if buf:
            nxt += add(buf)
        frontier = nxt
    for k in list(Q):
        keys.setdefault(k, _keys(ring, k))
    return Algebra(ring, keys, Q, gaps)


# ---------------------------------------------------------------------------------------------- invariants


def trace_form(alg: Algebra) -> tuple[Any, list[Op]]:
    """tr(XY) on the basis (ordered by degree): g_k pairs with g_{−k}; one matrix product per pair of degrees."""
    basis = alg.basis()
    ks = sorted(alg.Q)
    start, o = {}, 0
    for k in ks:
        start[k] = o
        o += alg.Q[k].shape[1]
    G = np.zeros((o, o))
    for k in ks:
        if -k not in alg.Q:
            continue
        n_mk = alg.Q[-k].shape[0]
        idx = alg.unflat(-k, np.arange(n_mk, dtype=float))
        perm = np.concatenate([idx.b[j + k].T.ravel() for j in alg.keys[k]]).astype(int)
        blk = alg.Q[k].T @ alg.Q[-k][perm, :]
        G[start[k] : start[k] + blk.shape[0], start[-k] : start[-k] + blk.shape[1]] = blk
    return (G + G.T) / 2, basis


def signature(G: Any, gaps: Gaps) -> tuple[int, int, int]:
    w = np.linalg.eigvalsh(G)
    a = np.abs(w)
    tol = a.max() * 1e-9 if a.size else 0.0
    srt = np.sort(a)
    z = int((a <= tol).sum())
    if z < srt.size and z > 0:
        gaps.add("trace form", srt[::-1], srt.size - z)
    return int((w > tol).sum()), int((w < -tol).sum()), z


def coords(alg: Algebra, op: Op) -> Any:
    out = []
    for k in sorted(alg.Q):
        if k == op.k:
            out.append(alg.Q[k].T @ flat(alg.ring, op, alg.keys[k]))
        else:
            out.append(np.zeros(alg.Q[k].shape[1]))
    return np.concatenate(out)


def by_degree(alg: Algebra, basis: list[Op], c: Any) -> list[Op]:
    """Σ c_i basis_i as one operator per degree."""
    out: dict[int, Op] = {}
    for b_, ci in zip(basis, c, strict=True):
        if abs(ci) > 1e-14:
            out[b_.k] = out[b_.k] + b_.scale(float(ci)) if b_.k in out else b_.scale(float(ci))
    return list(out.values())


def ad_matrix(alg: Algebra, X: list[Op], basis: list[Op]) -> Any:
    """ad of X = Σ X_parts (one per degree) on g, in the basis."""
    n = len(basis)
    A = np.zeros((n, n))
    for j, B in enumerate(basis):
        col = np.zeros(n)
        for x in X:
            col += coords(alg, bracket(x, B))
        A[:, j] = col
    return A


class AdRep:
    """The adjoint representation in one shot: the basis as full matrices on H* (orthonormal when flattened, since
    the closure basis is orthonormal blockwise), ad(X) = Bflat · vec(XF − FX)."""

    def __init__(self, ring: Ring, basis: list[Op]) -> None:
        self.F = np.stack([full(ring, b) for b in basis])
        self.n = len(basis)
        self.Bflat = self.F.reshape(self.n, -1)

    def ad(self, c: Any) -> Any:
        X = np.tensordot(c, self.F, axes=(0, 0))
        C = np.matmul(X[None], self.F) - np.matmul(self.F, X[None])
        return self.Bflat @ C.reshape(self.n, -1).T


def roots(alg: Algebra, basis: list[Op], rng: random.Random, gaps: Gaps) -> dict[str, Any]:
    n = len(basis)
    rep = AdRep(alg.ring, basis)
    c = np.array([rng.uniform(-1, 1) for _ in range(n)])
    A = rep.ad(c)
    cart = null(A)  # centraliser of a generic element: a Cartan subalgebra
    r = cart.shape[1]
    _rank(A, gaps, "ad generic")
    if r == 0:
        return {"rank": 0}
    adH = [rep.ad(cart[:, t]) for t in range(r)]
    gen = sum(rng.uniform(-1, 1) * M for M in adH)
    w, V = np.linalg.eig(gen)
    rts = []
    for i in range(n):
        if abs(w[i]) < 1e-7 * max(1.0, float(np.abs(w).max())):
            continue
        v = V[:, i]
        rts.append(np.array([(v.conj() @ (M @ v)) / (v.conj() @ v) for M in adH]))
    if not rts:
        return {"rank": r, "roots": 0, "type": "abelian", "semisimple_rank": 0}
    R = np.array(rts)
    kappa = R.T @ R  # Killing form on the Cartan, restricted to the root part
    # the semisimple part: the span of the roots
    u, s, _ = np.linalg.svd(R.T, full_matrices=False)
    ss = int((s > s[0] * 1e-8).sum())
    P = u[:, :ss]
    Rr = R @ P.conj()
    K = P.T.conj() @ kappa @ P.conj()
    Kinv = np.linalg.inv(K)

    def ip(a: Any, b: Any) -> complex:
        return complex(a @ Kinv @ b)

    phi = np.array([complex(rng.uniform(-1, 1), rng.uniform(-1, 1)) for _ in range(ss)])
    val = np.real(Rr @ phi)
    pos = [i for i in range(len(Rr)) if val[i] > 0]
    posset = [Rr[i] for i in pos]

    def is_root(v: Any) -> bool:
        return any(np.abs(v - x).max() < 1e-6 * (1 + np.abs(x).max()) for x in posset)

    simple = [a for a in posset if not any(is_root(a - b) for b in posset if np.abs(a - b).max() > 1e-9)]
    m = len(simple)
    C = np.zeros((m, m))
    for i in range(m):
        for j in range(m):
            C[i, j] = (2 * ip(simple[i], simple[j]) / ip(simple[j], simple[j])).real
    Ci = np.rint(C).astype(int)
    off = float(np.abs(C - Ci).max()) if m else 0.0
    lens = [ip(a, a).real for a in simple]
    return {
        "rank": r,
        "semisimple_rank": ss,
        "roots": len(Rr),
        "simple": m,
        "cartan_matrix": Ci.tolist(),
        "cartan_integrality": off,
        "type": dynkin(Ci, lens),
    }


def dynkin(C: Any, lens: list[float]) -> str:
    m = len(C)
    adj = {i: [j for j in range(m) if j != i and C[i][j] != 0] for i in range(m)}
    seen: set[int] = set()
    comps = []
    for i in range(m):
        if i in seen:
            continue
        st, comp = [i], []
        while st:
            x = st.pop()
            if x in seen:
                continue
            seen.add(x)
            comp.append(x)
            st += adj[x]
        comps.append(sorted(comp))
    names = []
    for comp in comps:
        n = len(comp)
        bonds = [max(abs(C[i][j]), abs(C[j][i])) for i in comp for j in comp if i < j and C[i][j] != 0]
        deg = [len(adj[i]) for i in comp]
        mx = max(bonds) if bonds else 0
        if n == 1:
            names.append("A1")
        elif mx == 3:
            names.append("G2")
        elif mx == 2:
            ls = [lens[i] for i in comp]
            short = sum(1 for x in ls if x < max(ls) * 0.75)
            if n == 4 and short == 2:
                names.append("F4")
            elif n == 2:
                names.append("B2")
            else:
                names.append(f"B{n}" if short == 1 else f"C{n}")
        elif max(deg) <= 2:
            names.append(f"A{n}")
        else:
            br = comp[deg.index(max(deg))]
            legs = []
            for nb in adj[br]:
                ln, prev, cur = 1, br, nb
                while True:
                    nxt = [y for y in adj[cur] if y != prev]
                    if not nxt:
                        break
                    prev, cur = cur, nxt[0]
                    ln += 1
                legs.append(ln)
            legs.sort()
            if legs[:2] == [1, 1]:
                names.append(f"D{n}")
            else:
                names.append({(1, 2, 2): "E6", (1, 2, 3): "E7", (1, 2, 4): "E8"}.get(tuple(legs), f"?{legs}"))
    return " + ".join(sorted(names, key=lambda s: (s[0], int(s[1:]) if s[1:].isdigit() else 0)))


def real_form(typ: str, sig: tuple[int, int, int]) -> str:
    """so(p, q) for a simple D_n / B_n (trace form on the standard representation: positive on the noncompact part)."""
    if " + " in typ or typ[0] not in "BD":
        return ""
    n = int(typ[1:])
    m = 2 * n + (1 if typ[0] == "B" else 0)
    for p in range(m // 2 + 1):
        q = m - p
        if p * q == sig[0] and (p * (p - 1) + q * (q - 1)) // 2 == sig[1]:
            return f"so({p},{q})"
    return ""


def full(ring: Ring, op: Op) -> Any:
    degs = ring.degrees()
    off, o = {}, 0
    for j in degs:
        off[j] = o
        o += ring.size[j]
    M = np.zeros((o, o))
    for j, B in op.b.items():
        t = j + op.k
        M[off[t] : off[t] + B.shape[0], off[j] : off[j] + B.shape[1]] = B
    return M


def casimir_spaces(mats: list[Any], G: Any) -> list[dict[str, Any]]:
    """Eigenspaces of the Casimir Σ X_a X^a (dual basis for the trace form G) on the representation."""
    if not mats:
        return []
    S = np.stack(mats)
    dual = np.tensordot(np.linalg.pinv(G), S, axes=(1, 0))
    Cm = np.einsum("aij,ajk->ik", S, dual, optimize=True)
    w = np.linalg.eigvals(Cm).real
    vals: list[list[float]] = []
    for x in sorted(w):
        if vals and abs(x - vals[-1][0]) < 1e-6 * max(1.0, abs(x)):
            vals[-1].append(x)
        else:
            vals.append([x])
    return [{"casimir": round(float(np.mean(v)), 6), "dim": len(v)} for v in vals]


def analyse(ring: Ring, n_lambda: int | None = None, seed: int = 5) -> dict[str, Any]:
    rng = random.Random(seed)
    gaps = Gaps()
    b2 = len(ring.L)
    xs = []
    tries = 0
    while len(xs) < (n_lambda or 2) and tries < 20 * (b2 + 2):
        tries += 1
        x = [rng.randint(-3, 3) for _ in range(b2)]
        if any(x) and is_lefschetz(ring, x, gaps):
            xs.append(x)
    if not xs:
        return {"ring": ring.name, "error": "no Lefschetz class found"}
    H = Hop(ring)
    lams = [lam(ring, L_of(ring, x)) for x in xs]
    chk = max(
        float(np.abs(full(ring, bracket(L_of(ring, x), lm)) - full(ring, H)).max())
        for x, lm in zip(xs, lams, strict=True)
    )
    alg = closure(ring, [*ring.L, *lams], gaps)
    G, basis = trace_form(alg)
    sig = signature(G, gaps)
    rt = roots(alg, basis, rng, gaps)
    typ = rt.get("type", "")
    mats = [full(ring, b) for b in basis]
    iso = casimir_spaces(mats, G)
    # degree-0 part on the middle degree
    zero = [i for i, b in enumerate(basis) if b.k == 0]
    mid = []
    if ring.size.get(ring.d):
        G0 = G[np.ix_(zero, zero)]
        mats0 = [basis[i].b[ring.d] for i in zero if ring.d in basis[i].b]
        if len(mats0) == len(zero):
            mid = casimir_spaces(mats0, G0)
    return {
        "ring": ring.name,
        "note": ring.note,
        "d": ring.d,
        "betti": {str(k): v for k, v in sorted(ring.size.items())},
        "b2": b2,
        "lefschetz_classes": len(xs),
        "sl2_residual": chk,
        "dim": alg.dim(),
        "graded_dims": {str(k): int(q.shape[1]) for k, q in sorted(alg.Q.items())},
        "trace_form_signature": list(sig),
        "root_system": rt,
        "type": typ,
        "real_form": real_form(typ, sig),
        "isotypic_Hstar": iso,
        "g0_on_middle": mid,
        "worst_gap": gaps.worst,
        "weak_gaps": gaps.log[:6],
        "gaps_ok": gaps.worst >= 1e6,
    }


# ---------------------------------------------------------------------------------------------- the worlds of U1


def diag(sig: tuple[int, int], extra: list[int] | None = None) -> list[list[int]]:
    v = [1] * sig[0] + [-1] * sig[1] + list(extra or [])
    return [[v[i] if i == j else 0 for j in range(len(v))] for i in range(len(v))]


def standard_rings(which: list[str] | None = None) -> dict[str, Ring]:
    """Ring data of the U1 worlds; the forms are the lattice forms over Q (Hodge index (3, b₂ − 3))."""
    mk = {
        "K3": lambda: verbitsky(diag((3, 19)), 1, "K3"),
        "K3[2]": lambda: verbitsky(diag((3, 19), [-2]), 2, "K3^[2]"),
        "Kum2": lambda: verbitsky(diag((3, 3), [-6]), 2, "Kum^2 (Verbitsky component)"),
        "A2": lambda: exterior(4, "abelian surface"),
        "A4": lambda: exterior(8, "abelian fourfold"),
        "A3": lambda: exterior(6, "abelian threefold"),
        "cubic4": lambda: b2_one(4, 23, "cubic fourfold"),
        "sextic4": lambda: b2_one(4, 2606, "Dwork sextic fourfold"),
    }
    return {k: f() for k, f in mk.items() if which is None or k in which}


__all__ = [
    "Algebra",
    "Op",
    "Ring",
    "analyse",
    "b2_one",
    "bracket",
    "closure",
    "exterior",
    "gorenstein",
    "lam",
    "standard_rings",
    "tensor",
    "verbitsky",
]
