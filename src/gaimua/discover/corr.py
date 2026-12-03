"""Worlds of correspondences and the generation search against span obstructions (M4-3; GM-TGD-005, GM-TGD-006).

The finite form of Lefschetz's standard conjecture B for a world `X` asks whether the operator `Λ` (the inverse of
`L^{d−i}: Hⁱ → H^{2d−i}`, zero on `H^{≤d}`) is a ℚ-combination of algebraic correspondences. Ring R1 constructs the
world from its term (`GaiMua.Discover.WTerm`), evaluates every proposed generator from its term
(`GaiMua.Discover.evalC`) and judges the span (`judge corr_span`): either `Λ` is reached and `checkB` certifies the
combination (`b_sound`), or a dual vector certifies that it is not (`span_sound`).

This module is the engine's side (rings R2/R3):

* a **mirror** of the R1 constructions, exact over ℚ and sparse, used to search on the shadow before anything is
  sent to the kernel, and checked against the kernel's construction (`mirror_matches`, `judge corr_world`);
* the **generation search**: every round asks R1; a certified span obstruction goes to the ledger and through the gate
  (`Gate.authorize(·, "newGenerator")`); the candidates of the generation space — terms of the language, and terms of
  the engine's own invented operators (`gaimua.discover.invent`) — are ranked by their pairing with the obstruction's
  dual certificate, so the certificate itself says which direction is missing; when no term of the language up to
  the bound pairs with it, R1 is asked for a **language gap** (`judge language_gap`), which ends the campaign with a
  certified gap and the action `forgeDefinition`;
* the **Aha record**: when `Λ` is reached, every certified obstruction of the campaign is removed by the generators
  added in response to it that carry a nonzero coefficient; each removal is an Aha event, `invented` when the
  resolving term came from an invented operator, `generated` otherwise.

Nothing here decides: the verdicts are the kernel's.
"""

from __future__ import annotations

from collections.abc import Callable, Iterator
from dataclasses import dataclass, field
from fractions import Fraction
from itertools import product as iproduct
from typing import Any, cast

from gaimua.attack.obstruction import CertifiedObstruction, ObstructionLedger, certify
from gaimua.discover.aha import Aha, AhaLedger
from gaimua.discover.trigger import Gate
from gaimua.trace import implements

Call = Callable[[str, dict[str, Any]], dict[str, Any]]
F = Fraction
Sparse = dict[tuple[int, int], Fraction]  # a class on X × X, or an operator on H, by its nonzero entries
Term = tuple[Any, ...]

# ------------------------------------------------------------------------------------------------------- worlds


@dataclass(frozen=True, slots=True)
class WTerm:
    """A world as a term: `proj d`, `curve g`, `prod x y`, `abelian g`, or `extend x (pull μ k)`."""

    op: str
    arg: int = 0
    left: WTerm | None = None
    right: WTerm | None = None
    morph: str = ""

    @property
    def genus(self) -> int | None:
        """The dimension of the abelian variety the term is built on, if it is one."""
        if self.op == "abelian":
            return self.arg
        if self.op == "extend" and self.left is not None:
            return self.left.genus
        return None

    def wire(self) -> dict[str, Any]:
        """The term as the kernel reads it."""
        if self.op == "given":
            from gaimua.discover import given  # noqa: PLC0415 (worlds given by data, D54)

            return given.wire_given(given.REGISTRY[self.morph])
        if self.op == "proj":
            return {"op": "proj", "dim": self.arg}
        if self.op == "curve":
            return {"op": "curve", "genus": self.arg}
        if self.op == "abelian":
            return {"op": "abelian", "genus": self.arg}
        if self.op == "extend":
            if self.left is None:
                raise ValueError("an extension extends a world")
            return {
                "op": "extend",
                "world": self.left.wire(),
                "construction": {"op": "pull", "morphism": self.morph, "class": self.arg},
            }
        if self.left is None or self.right is None:
            raise ValueError("a product has two factors")
        return {"op": "prod", "left": self.left.wire(), "right": self.right.wire()}

    def __str__(self) -> str:
        if self.op == "given":
            return self.morph
        if self.op == "proj":
            return f"P{self.arg}"
        if self.op == "curve":
            return f"C{self.arg}"
        if self.op == "abelian":
            return f"A{self.arg}"
        if self.op == "extend":
            return f"{self.left}+{self.morph}*c{self.arg}"
        return f"{self.left}×{self.right}"


def proj(d: int) -> WTerm:
    """`Pᵈ`."""
    return WTerm("proj", d)


def curve(g: int) -> WTerm:
    """A curve of genus `g`."""
    return WTerm("curve", g)


def prod(x: WTerm, y: WTerm) -> WTerm:
    """`X × Y`."""
    return WTerm("prod", 0, x, y)


def abelian(g: int) -> WTerm:
    """A simple abelian variety of dimension `g` with its principal polarization."""
    return WTerm("abelian", g)


def extend(x: WTerm, morph: str, k: int) -> WTerm:
    """`x` with the pullback of its declared class `k` along `morph: A × A → A` (`add` or `sub`) as a new class."""
    return WTerm("extend", k, x, None, morph)


def _ksign(a: int, b: int) -> int:
    return -1 if (a * b) % 2 == 1 else 1


@dataclass(slots=True)
class World:
    """The mirror of `GaiMua.Discover.KWorld`, with sparse structure constants."""

    n: int
    deg: list[int]
    mult: list[list[dict[int, Fraction]]]
    unit: dict[int, Fraction]
    top: int
    classes: list[dict[int, Fraction]]
    diag: Sparse
    fdiags: list[Sparse]
    ample: list[int]  # indices of the declared classes whose sum is the hyperplane class
    term: WTerm
    _pair_col: dict[int, list[tuple[int, Fraction]]] = field(default_factory=dict[int, list[tuple[int, Fraction]]])

    @property
    def dim(self) -> int:
        """The dimension `d` (the top degree is `2d`)."""
        return self.deg[self.top] // 2

    def pairing_col(self, i: int) -> list[tuple[int, Fraction]]:
        """The nonzero `∫ e_k ∪ e_i`, as `(k, value)`."""
        if i not in self._pair_col:
            self._pair_col[i] = [(k, self.mult[k][i].get(self.top, F(0))) for k in range(self.n)]
            self._pair_col[i] = [(k, v) for k, v in self._pair_col[i] if v != 0]
        return self._pair_col[i]


def _unit(k: int) -> dict[int, Fraction]:
    return {k: F(1)}


def world_proj(d: int) -> World:
    """The mirror of `KWorld.proj`."""
    n = d + 1
    mult = [[_unit(a + b) if a + b <= d else {} for b in range(n)] for a in range(n)]
    classes = [_unit(0)] if d == 0 else [_unit(0), _unit(1)]
    diag = {(a, d - a): F(1) for a in range(n)}
    return World(n, [2 * k for k in range(n)], mult, _unit(0), d, classes, diag, [], [] if d == 0 else [1], proj(d))


def world_curve(g: int) -> World:
    """The mirror of `KWorld.curve`."""
    n, pt = 2 * g + 2, 2 * g + 1
    deg = [0] + [1] * (2 * g) + [2]
    mult: list[list[dict[int, Fraction]]] = [[{} for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i == 0:
                mult[i][j] = _unit(j)
            elif j == 0:
                mult[i][j] = _unit(i)
            elif 1 <= i <= g and j == i + g:
                mult[i][j] = {pt: F(1)}
            elif g + 1 <= i <= 2 * g and i == j + g:
                mult[i][j] = {pt: F(-1)}
    diag: Sparse = {(0, pt): F(1), (pt, 0): F(1)}
    for i in range(1, g + 1):
        diag[(i, i + g)] = F(-1)
        diag[(i + g, i)] = F(1)
    return World(n, deg, mult, _unit(0), pt, [_unit(0), {pt: F(1)}], diag, [], [1], curve(g))


def _vtensor(u: dict[int, Fraction], v: dict[int, Fraction], ny: int) -> dict[int, Fraction]:
    return {a * ny + b: x * y for a, x in u.items() for b, y in v.items() if x * y != 0}


def world_product(x: World, y: World) -> World:
    """The mirror of `KWorld.product`."""
    ny = y.n
    n = x.n * ny
    deg = [x.deg[a // ny] + y.deg[a % ny] for a in range(n)]
    mult: list[list[dict[int, Fraction]]] = [[{} for _ in range(n)] for _ in range(n)]
    for a in range(n):
        i, j = divmod(a, ny)
        for b in range(n):
            k, l_ = divmod(b, ny)
            s = _ksign(y.deg[j], x.deg[k])
            mult[a][b] = {c: s * v for c, v in _vtensor(x.mult[i][k], y.mult[j][l_], ny).items()}

    def pull_x(g: Sparse) -> Sparse:
        return {
            (i * ny + j, k * ny + l_): v * uj * ul
            for (i, k), v in g.items()
            for j, uj in y.unit.items()
            for l_, ul in y.unit.items()
        }

    def pull_y(g: Sparse) -> Sparse:
        return {
            (i * ny + j, k * ny + l_): ui * uk * v
            for (j, l_), v in g.items()
            for i, ui in x.unit.items()
            for k, uk in x.unit.items()
        }

    diag: Sparse = {}
    for (i, k), vx in x.diag.items():
        for (j, l_), vy in y.diag.items():
            diag[(i * ny + j, k * ny + l_)] = _ksign(x.deg[k], y.deg[j]) * vx * vy
    classes = [_vtensor(c, y.unit, ny) for c in x.classes] + [_vtensor(x.unit, c, ny) for c in y.classes]
    fdiags = [pull_x(x.diag), pull_y(y.diag), *(pull_x(g) for g in x.fdiags), *(pull_y(g) for g in y.fdiags)]
    ample = x.ample + [a + len(x.classes) for a in y.ample]
    return World(
        n,
        deg,
        mult,
        _vtensor(x.unit, y.unit, ny),
        x.top * ny + y.top,
        classes,
        diag,
        fdiags,
        ample,
        prod(x.term, y.term),
    )


def _wedge_sign(s: tuple[int, ...], u: tuple[int, ...]) -> int:
    if set(s) & set(u):
        return 0
    return -1 if sum(1 for x in s for y in u if y < x) % 2 else 1


def world_abelian(g: int) -> World:
    """The mirror of `KWorld.abelian`."""
    from itertools import combinations  # noqa: PLC0415 (only the abelian worlds need it)

    m = 2 * g
    basis = [c for k in range(m + 1) for c in combinations(range(m), k)]
    ix = {s: i for i, s in enumerate(basis)}
    n = len(basis)
    mult: list[list[dict[int, Fraction]]] = [[{} for _ in range(n)] for _ in range(n)]
    for i, s in enumerate(basis):
        for j, u in enumerate(basis):
            sg = _wedge_sign(s, u)
            if sg:
                mult[i][j] = {ix[tuple(sorted(s + u))]: F(sg)}
    top = n - 1
    w = World(n, [len(s) for s in basis], mult, _unit(0), top, [], {}, [], [1], abelian(g))
    theta: dict[int, Fraction] = {ix[(i, g + i)]: F(1) for i in range(g)}
    powers = [_unit(0)]
    for _ in range(g):
        powers.append(_cup1(w, powers[-1], theta))
    w.classes = powers
    full = tuple(range(m))
    for j, u in enumerate(basis):
        c = tuple(x for x in full if x not in u)
        i = ix[c]
        pij = w.mult[j][i].get(top, F(0))
        w.diag[(i, j)] = 1 / pij
    return w


def _cup1(w: World, u: dict[int, Fraction], v: dict[int, Fraction]) -> dict[int, Fraction]:
    out: dict[int, Fraction] = {}
    for i, x in u.items():
        for j, y in v.items():
            for k, z in w.mult[i][j].items():
                out[k] = out.get(k, F(0)) + x * y * z
    return {k: c for k, c in out.items() if c != 0}


def pull_along(w: World, g: int, morph: str, c: dict[int, Fraction]) -> Sparse:
    """The mirror of `KWorld.pullAlong`: `μ*` of a class of `A`, a class on `A × A`."""
    from itertools import combinations  # noqa: PLC0415

    m = 2 * g
    basis = [s for k in range(m + 1) for s in combinations(range(m), k)]
    ix = {s: i for i, s in enumerate(basis)}
    sign = F(1) if morph == "add" else F(-1)
    acc: Sparse = {}
    for i, coef in c.items():
        img: Sparse = {(0, 0): F(1)}
        for k in basis[i]:
            e = ix[(k,)]
            img = cup2(w, img, {(e, 0): F(1), (0, e): sign})
        acc = _sadd(acc, {key: coef * v for key, v in img.items()})
    return acc


def build(t: WTerm) -> World:
    """The mirror of `WTerm.eval`."""
    if t.op == "given":
        from gaimua.discover import given  # noqa: PLC0415

        return given.REGISTRY[t.morph]
    if t.op == "proj":
        return world_proj(t.arg)
    if t.op == "curve":
        return world_curve(t.arg)
    if t.op == "abelian":
        return world_abelian(t.arg)
    if t.op == "extend":
        if t.left is None or t.left.genus is None:
            raise ValueError("an extension needs a world with a group law")
        base = build(t.left)
        new = pull_along(base, t.left.genus, t.morph, base.classes[t.arg])
        return World(
            base.n,
            base.deg,
            base.mult,
            base.unit,
            base.top,
            base.classes,
            base.diag,
            [*base.fdiags, new],
            base.ample,
            t,
        )
    if t.left is None or t.right is None:
        raise ValueError("a product has two factors")
    return world_product(build(t.left), build(t.right))


# -------------------------------------------------------------------------------------------- terms and values

DIAG: Term = ("diag",)


def fdiag(s: int) -> Term:
    """The pullback of the diagonal of factor `s`."""
    return ("fdiag", s)


def pull1(a: int) -> Term:
    """`pr₁*` of the declared class `a`."""
    return ("pull1", a)


def pull2(a: int) -> Term:
    """`pr₂*` of the declared class `a`."""
    return ("pull2", a)


def cup(s: Term, t: Term) -> Term:
    """The cup product on `X × X`."""
    return ("cup", s, t)


def add(s: Term, t: Term) -> Term:
    """The sum of two classes."""
    return ("add", s, t)


def act(k: Term) -> Term:
    """The correspondence of a class."""
    return ("act", k)


def comp(u: Term, v: Term) -> Term:
    """The composite of two correspondences."""
    return ("comp", u, v)


def wire(t: Term) -> dict[str, Any]:
    """A term as the kernel reads it."""
    op = t[0]
    if op == "diag":
        return {"op": "diag"}
    if op == "fdiag":
        return {"op": "fdiag", "factor": t[1]}
    if op in ("pull1", "pull2"):
        return {"op": op, "class": t[1]}
    if op in ("cup", "add", "comp"):
        return {"op": op, "left": wire(t[1]), "right": wire(t[2])}
    if op == "act":
        return {"op": "act", "class": wire(t[1])}
    raise ValueError(op)


def show(t: Term) -> str:
    """A readable rendering."""
    op = t[0]
    if op == "diag":
        return "Δ"
    if op == "fdiag":
        return f"Δ{t[1]}"
    if op == "pull1":
        return f"p1*c{t[1]}"
    if op == "pull2":
        return f"p2*c{t[1]}"
    if op == "cup":
        return f"({show(t[1])} ∪ {show(t[2])})"
    if op == "add":
        return f"({show(t[1])} + {show(t[2])})"
    if op == "act":
        return f"[{show(t[1])}]"
    if op == "hole":
        return f"?{t[1]}"
    return f"{show(t[1])}∘{show(t[2])}"


def size(t: Term) -> int:
    """The number of constructors."""
    return 1 + sum(size(cast(Term, c)) for c in t[1:] if isinstance(c, tuple))


def _sadd(a: Sparse, b: Sparse) -> Sparse:
    out = dict(a)
    for k, v in b.items():
        out[k] = out.get(k, F(0)) + v
    return {k: v for k, v in out.items() if v != 0}


def cup2(w: World, g: Sparse, h: Sparse) -> Sparse:
    """The mirror of `KWorld.cup2`."""
    out: dict[tuple[int, int], Fraction] = {}
    for (i, j), x in g.items():
        for (i2, j2), y in h.items():
            s = _ksign(w.deg[j], w.deg[i2]) * x * y
            for k, a in w.mult[i][i2].items():
                for l_, b in w.mult[j][j2].items():
                    out[(k, l_)] = out.get((k, l_), F(0)) + s * a * b
    return {k: v for k, v in out.items() if v != 0}


def eval_k(w: World, t: Term) -> Sparse:
    """The mirror of `evalK`."""
    op = t[0]
    if op == "diag":
        return dict(w.diag)
    ix = int(t[1]) if op in ("fdiag", "pull1", "pull2") else 0
    if op == "fdiag":
        return dict(w.fdiags[ix]) if ix < len(w.fdiags) else {}
    if op == "pull1":
        c: dict[int, Fraction] = w.classes[ix] if ix < len(w.classes) else {}
        return {(i, j): a * b for i, a in c.items() for j, b in w.unit.items() if a * b != 0}
    if op == "pull2":
        c2: dict[int, Fraction] = w.classes[ix] if ix < len(w.classes) else {}
        return {(i, j): a * b for i, a in w.unit.items() for j, b in c2.items() if a * b != 0}
    if op == "add":
        return _sadd(eval_k(w, t[1]), eval_k(w, t[2]))
    if op == "cup":
        return cup2(w, eval_k(w, t[1]), eval_k(w, t[2]))
    raise ValueError(op)


def act_of(w: World, g: Sparse) -> Sparse:
    """The mirror of `KWorld.act`: entry `(j, k)` is `Σᵢ γᵢⱼ ∫ e_k ∪ eᵢ`."""
    out: dict[tuple[int, int], Fraction] = {}
    for (i, j), x in g.items():
        for k, p in w.pairing_col(i):
            out[(j, k)] = out.get((j, k), F(0)) + x * p
    return {k: v for k, v in out.items() if v != 0}


def mmul(a: Sparse, b: Sparse) -> Sparse:
    """The composite of two operators."""
    rows: dict[int, list[tuple[int, Fraction]]] = {}
    for (j, k), v in b.items():
        rows.setdefault(j, []).append((k, v))
    out: dict[tuple[int, int], Fraction] = {}
    for (i, j), x in a.items():
        for k, y in rows.get(j, []):
            out[(i, k)] = out.get((i, k), F(0)) + x * y
    return {k: v for k, v in out.items() if v != 0}


def eval_c(w: World, t: Term) -> Sparse:
    """The mirror of `evalC`."""
    if t[0] == "act":
        return act_of(w, eval_k(w, t[1]))
    if t[0] == "comp":
        return mmul(eval_c(w, t[1]), eval_c(w, t[2]))
    raise ValueError(t[0])


def lefschetz(w: World) -> Term:
    """`L = [Δ ∪ pr₁*h]`, `h` the sum of the ample classes."""
    h = pull1(w.ample[0])
    for a in w.ample[1:]:
        h = add(h, pull1(a))
    return act(cup(DIAG, h))


def _inverse(m: list[list[Fraction]]) -> list[list[Fraction]]:
    n = len(m)
    a = [[*row, *(F(int(i == j)) for j in range(n))] for i, row in enumerate(m)]
    for c in range(n):
        p = next(r for r in range(c, n) if a[r][c] != 0)
        a[c], a[p] = a[p], a[c]
        piv = a[c][c]
        a[c] = [x / piv for x in a[c]]
        for r in range(n):
            if r != c and a[r][c] != 0:
                f = a[r][c]
                a[r] = [x - f * y for x, y in zip(a[r], a[c], strict=True)]
    return [row[n:] for row in a]


def _power(a: Sparse, k: int, n: int) -> Sparse:
    out: Sparse = {(i, i): F(1) for i in range(n)}
    for _ in range(k):
        out = mmul(a, out)
    return out


def lambda_target(w: World) -> Sparse:
    """`Λ` on the mirror: on `H^{2d−i}` the inverse of `L^{d−i}: Hⁱ → H^{2d−i}`, zero elsewhere."""
    lop = eval_c(w, lefschetz(w))
    d = w.dim
    out: Sparse = {}
    for i in range(d):
        src = [e for e in range(w.n) if w.deg[e] == i]
        dst = [e for e in range(w.n) if w.deg[e] == 2 * d - i]
        if not src:
            continue
        p = _power(lop, d - i, w.n)
        m = [[p.get((r, c), F(0)) for c in src] for r in dst]
        inv = _inverse(m)  # src × dst
        for a, e in enumerate(src):
            for b, f in enumerate(dst):
                if inv[a][b] != 0:
                    out[(e, f)] = inv[a][b]
    return out


def dense(w: World, a: Sparse) -> list[list[Fraction]]:
    """A sparse operator as an `n × n` matrix."""
    return [[a.get((i, j), F(0)) for j in range(w.n)] for i in range(w.n)]


def ratj(x: Fraction) -> list[int]:
    """The kernel's wire form of a rational."""
    return [x.numerator, x.denominator]


def matj(w: World, a: Sparse) -> list[list[list[int]]]:
    """An operator in the kernel's wire form."""
    return [[ratj(x) for x in row] for row in dense(w, a)]


def mirror_matches(call: Call, w: World) -> bool:
    """Whether the mirror's world is the world ring R1 constructs (`judge corr_world`)."""
    rep = call("judge", {"judgment": "corr_world", "world": w.term.wire()})
    v = cast(dict[str, Any], cast(dict[str, Any], rep.get("outcome") or {}).get("value") or {})

    def dmat(rows: list[Any]) -> Sparse:
        return {
            (i, j): F(int(x[0]), int(x[1])) for i, row in enumerate(rows) for j, x in enumerate(row) if int(x[0]) != 0
        }

    def dvec(row: list[Any]) -> dict[int, Fraction]:
        return {j: F(int(x[0]), int(x[1])) for j, x in enumerate(row) if int(x[0]) != 0}

    if not v.get("admitted"):
        return False
    mult_ok = all(dvec(cast(list[Any], v["mult"][i][j])) == w.mult[i][j] for i in range(w.n) for j in range(w.n))
    return (
        int(v["n"]) == w.n
        and [int(d) for d in v["deg"]] == w.deg
        and int(v["top"]) == w.top
        and mult_ok
        and dmat(cast(list[Any], v["diag"])) == w.diag
        and [dmat(cast(list[Any], g)) for g in v["fdiags"]] == w.fdiags
        and [dvec(cast(list[Any], c)) for c in v["classes"]] == w.classes
    )


# ------------------------------------------------------------------------------------------- the search space


def atoms(w: World) -> list[Term]:
    """The atoms of the class language."""
    return [
        DIAG,
        *(fdiag(s) for s in range(len(w.fdiags))),
        *(pull1(a) for a in range(len(w.classes))),
        *(pull2(a) for a in range(len(w.classes))),
    ]


def value_key(a: Sparse) -> tuple[tuple[tuple[int, int], Fraction], ...]:
    """A hashable key of a sparse value."""
    return tuple(sorted(a.items()))


def class_terms(w: World, cups: int) -> list[Term]:
    """The class terms with at most `cups` cup products (left-nested monomials in the atoms), one per value."""
    base = atoms(w)
    seen: dict[Any, Term] = {}
    level: list[tuple[Term, Sparse]] = []
    for t in base:
        v = eval_k(w, t)
        if v and value_key(v) not in seen:
            seen[value_key(v)] = t
            level.append((t, v))
    out = [t for t, _ in level]
    for _ in range(cups):
        nxt: list[tuple[Term, Sparse]] = []
        for t, v in level:
            for a in base:
                u = cup2(w, v, eval_k(w, a))
                if u and value_key(u) not in seen:
                    seen[value_key(u)] = cup(t, a)
                    nxt.append((cup(t, a), u))
        out.extend(t for t, _ in nxt)
        level = nxt
    return out


# --------------------------------------------------------------------------------------------------- campaign


@dataclass(slots=True)
class Round:
    """One round: the generators, the kernel's verdict, and what the gate authorized."""

    generators: int
    verdict: str
    obstruction: str = ""
    action: str = ""
    theorem: str = ""
    added: list[str] = field(default_factory=list[str])
    added_from: list[str] = field(default_factory=list[str])


@dataclass(slots=True)
class Campaign:
    """A B-campaign on one world."""

    world: str
    run: str
    rounds: list[Round] = field(default_factory=list[Round])
    outcome: str = "Unknown"
    combination: list[str] = field(default_factory=list[str])
    kernel_calls: int = 0
    candidates_scored: int = 0
    aha: list[dict[str, Any]] = field(default_factory=list[dict[str, Any]])
    resolving: list[Term] = field(default_factory=list[Term])
    origins: dict[Term, str] = field(default_factory=dict[Term, str])
    gap: str = ""
    gap_dual: list[list[int]] = field(default_factory=list[list[int]])
    final_reply: dict[str, Any] = field(default_factory=dict[str, Any])


Source = Callable[[World], Iterator[tuple[Term, str]]]


def language_source(cups: int) -> Source:
    """The generation space's own candidates: the correspondences of the class terms up to `cups` cups."""

    def gen(w: World) -> Iterator[tuple[Term, str]]:
        for k in class_terms(w, cups):
            yield act(k), "language"

    return gen


def _dot(a: Sparse, w_: dict[int, Fraction], n: int) -> Fraction:
    return sum((v * w_.get(i * n + j, F(0)) for (i, j), v in a.items()), F(0))


@dataclass(frozen=True, slots=True)
class Books:
    """Where a campaign writes: the obstruction ledger, the Aha ledger, and the name of the run."""

    ledger: ObstructionLedger
    aha: AhaLedger
    run: str


@dataclass(frozen=True, slots=True)
class Settings:
    """The budget of a campaign: generators added per round, rounds, and the bound of a language-gap judgment."""

    beam: int = 2
    max_rounds: int = 24
    gap_cups: int = 1


Candidate = tuple[Term, str, Sparse]


class _BSearch:
    """One campaign: the world, its target, the generators so far, and the pool of candidates."""

    def __init__(self, t: WTerm, call: Call, books: Books, sources: list[Source], settings: Settings) -> None:
        self.t, self.books, self.settings = t, books, settings
        self.calls = 0
        self._call = call
        self.w = build(t)
        self.gate = Gate(self.kcall)
        self.camp = Campaign(str(t), books.run)
        self.target = lambda_target(self.w)
        self.lt = lefschetz(self.w)
        self.gens: list[tuple[Term, str]] = [(act(DIAG), "seed")]
        self.pending: list[tuple[CertifiedObstruction, list[Term]]] = []
        used = {value_key(eval_c(self.w, act(DIAG)))}
        self.pool: list[Candidate] = []
        for src in sources:
            for term, origin in src(self.w):
                v = eval_c(self.w, term)
                if v and value_key(v) not in used:
                    used.add(value_key(v))
                    self.pool.append((term, origin, v))

    def kcall(self, method: str, params: dict[str, Any]) -> dict[str, Any]:
        """A kernel call, counted."""
        self.calls += 1
        return self._call(method, params)

    def request(self) -> dict[str, Any]:
        """The `corr_span` request of the current generators."""
        return {
            "judgment": "corr_span",
            "world": self.t.wire(),
            "lefschetz": wire(self.lt),
            "target": matj(self.w, self.target),
            "dim": self.w.dim,
            "terms": [wire(g) for g, _ in self.gens],
        }

    def accept(self, rep: dict[str, Any]) -> None:
        """`Λ` is reached: the combination, and an Aha event for every obstruction a live generator removed."""
        out = cast(dict[str, Any], rep.get("outcome") or {})
        val = cast(dict[str, Any], out.get("value") or {})
        coeffs = [F(int(n), int(d)) for n, d in cast(list[list[int]], val["coefficients"])]
        camp = self.camp
        camp.outcome = "B"
        camp.combination = [f"{c} · {show(g)}" for (g, _), c in zip(self.gens, coeffs, strict=True) if c != 0]
        live = {g for (g, _), c in zip(self.gens, coeffs, strict=True) if c != 0}
        origin = dict(self.gens)
        camp.resolving = [g for g, o in self.gens if g in live and o != "seed"]
        camp.origins = {g: o for g, o in self.gens if g in live}
        camp.final_reply = {
            "tag": str(out.get("tag")),
            "judgment": "corr_span",
            "class": str(val.get("class")),
            "b": bool(val.get("b")),
            "coefficients": val.get("coefficients"),
            "kernel_consistency_hash": str(rep.get("kernel_consistency_hash") or ""),
        }
        for i, (ob, added) in enumerate(self.pending):
            resolving = [g for g in added if g in live]
            if not resolving:
                continue
            obj = "; ".join(show(g) for g in resolving)
            a = Aha(
                "generated",
                self.books.run,
                i,
                ob.digest,
                "span",
                "newGenerator",
                obj,
                "GaiMua.Discover.b_sound",
                camp.final_reply,
                ",".join(sorted({origin[g] for g in resolving})),
                attribution="GMUS",
                claimed=("N1",),
                evidence={"term": obj, "removed_obstruction": ob.digest},
            )
            self.books.aha.admit(a)
            camp.aha.append(
                {
                    "type": a.type,
                    "round": i,
                    "obstruction": ob.digest,
                    "resolving": a.resolving_object,
                    "source": a.source,
                }
            )

    def gap(self, dual: list[list[int]]) -> None:
        """No candidate pairs with the dual vector: ask ring R1 for a language gap against the whole language."""
        req = {
            "judgment": "language_gap",
            "world": self.t.wire(),
            "classes": len(self.w.classes),
            "factors": len(self.w.fdiags),
            "cups": self.settings.gap_cups,
            "compose": False,
            "target": matj(self.w, self.target),
            "dual": dual,
        }
        gob = certify(req, self.kcall("judge", req))
        if not isinstance(gob, CertifiedObstruction):
            self.camp.outcome = "pool-exhausted"
            return
        self.books.ledger.admit(gob)
        self.camp.gap = gob.digest
        self.camp.gap_dual = dual
        auth = self.gate.authorize(gob, "forgeDefinition")
        self.camp.rounds.append(Round(len(self.gens), "language-gap", gob.digest, auth.action, auth.theorem))
        self.camp.outcome = "language-gap"

    def respond(self, ob: CertifiedObstruction, rnd: Round, dual: list[list[int]]) -> bool:
        """The authorized action on a certified span obstruction; False when the pool has no candidate."""
        rnd.obstruction = self.books.ledger.admit(ob).event_id
        auth = self.gate.authorize(ob, "newGenerator")
        rnd.action, rnd.theorem = auth.action, auth.theorem
        u = {i: F(int(n), int(d)) for i, (n, d) in enumerate(dual)}
        scored = [(abs(_dot(v, u, self.w.n)), size(tm), k, tm, o) for k, (tm, o, v) in enumerate(self.pool)]
        self.camp.candidates_scored += len(scored)
        live = sorted((s for s in scored if s[0] != 0), key=lambda s: (s[4] == "language", s[1], -s[0], s[2]))
        if not live:
            return False
        chosen = live[: self.settings.beam]
        taken = {s[2] for s in chosen}
        self.pool = [p for k, p in enumerate(self.pool) if k not in taken]
        added = [s[3] for s in chosen]
        self.gens.extend((s[3], s[4]) for s in chosen)
        rnd.added = [show(g) for g in added]
        rnd.added_from = [s[4] for s in chosen]
        self.pending.append((ob, added))
        return True

    def run(self) -> Campaign:
        """Rounds until `Λ` is reached, a language gap is certified, or the rounds run out."""
        camp = self.camp
        if not mirror_matches(self.kcall, self.w):
            camp.outcome = "mirror-mismatch"
            return camp
        camp.outcome = "rounds exhausted"
        for _ in range(self.settings.max_rounds):
            req = self.request()
            rep = self.kcall("judge", req)
            out = cast(dict[str, Any], rep.get("outcome") or {})
            val = cast(dict[str, Any], out.get("value") or {})
            rnd = Round(len(self.gens), str(val.get("class") or out.get("tag") or out.get("code")))
            camp.rounds.append(rnd)
            if rnd.verdict == "in-span" and val.get("b"):
                self.accept(rep)
                break
            ob = certify(req, rep)
            if not isinstance(ob, CertifiedObstruction):
                camp.outcome = "undetermined"
                break
            dual = cast(list[list[int]], val["dual_certificate"])
            if not self.respond(ob, rnd, dual):
                self.gap(dual)
                break
        camp.kernel_calls = self.calls
        return camp


@implements("GM-TGD-005", "GM-TGD-006")
def run_b(t: WTerm, call: Call, books: Books, sources: list[Source], settings: Settings | None = None) -> Campaign:
    """A B-campaign on `t`: rounds of judgment and authorized generation.

    `sources` are the candidate generators in order of preference (the engine's promoted operators first, then the
    language).
    """
    return _BSearch(t, call, books, sources, settings or Settings()).run()


def worlds_up_to(max_n: int) -> Iterator[WTerm]:
    """Products of two factors from `P¹, P², P³, C₁, C₂` whose cohomology has at most `max_n` basis vectors."""
    fs = [proj(1), proj(2), proj(3), curve(1), curve(2)]
    for a, b in iproduct(fs, fs):
        if build(a).n * build(b).n <= max_n:
            yield prod(a, b)
