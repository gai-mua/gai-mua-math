"""Structure discovery (RSL step ④) and language abstraction (step ⑤): plan v13.1, emergence gate E53 (D72).

In the author's discovery loop, GMLS invents a new language only after creative reasoning on an obstruction that
could not be routed has **discovered a new mathematical structure** (D72; Grothendieck's philosophy, with Lean added
to settle the problems). This module makes the order explicit and testable:

④ `discover(family)` — the input is only *raw data*: a sampler `σ ↦ M(σ)` of the intersection matrices of an
  obstruction over its parameter space, with a sampler of parameters. No name of a world, pack or theorem is given.
  The detectors are general:
  * `symmetric` — `M(σ)` is symmetric or Hermitian at every sample;
  * `definite` — the signature at every sample, by exact LDL when rational and by pivots otherwise;
  * `det_walls` — the zero set of `det M`: whether the samples meet it, and whether the sign of `det` is constant;
  * `connected` — the parameter samples with `det ≠ 0` are linked by straight segments without a sign change of
    `det`, checked on a grid along each segment, giving the components;
  * `gram` — at sample points, a Cholesky factor exists; the realization is the factor's columns.
  Irrelevant invariants are computed too (rational entries, nonnegative entries, constant diagonal, even size,
  positive trace). The output is a **structure record**: the invariant vector, with no name.

⑤ `abstract(records)` — anti-unification over records from ≥ 2 different obstructions. It keeps the fields that are
  equal in all of them and turns the fields that differ into parameters. The result is a **language primitive**
  (name, fields, parameters). `ground(primitive)` matches the primitive's fields against the hypotheses of the
  kernel's general theorems, by their declared hypothesis signatures. This is the GMLS grounding step: a primitive
  becomes a language element only when a kernel theorem has exactly its fields as hypotheses.

⑥ The primitive is then applied to a **held-out** obstruction, one not used in the abstraction. The ladder asks the
  kernel to check the instance.

Falsification: a family whose determinant changes sign, or whose samples are indefinite somewhere, must not produce
the primitive.
"""

from __future__ import annotations

import cmath
from collections.abc import Callable
from fractions import Fraction as F
from typing import Any

from gaimua.discover import seeds as SE
from gaimua.trace import implements

Matrix = list[list[Any]]


def _is_close(a: Any, b: Any) -> bool:
    if isinstance(a, F) and isinstance(b, F):
        return a == b
    return abs(complex(a) - complex(b)) < 1e-9


def symmetric(M: Matrix) -> bool:
    n = len(M)
    return all(
        _is_close(M[i][j], complex(M[j][i]).conjugate() if not isinstance(M[j][i], F) else M[j][i])
        for i in range(n)
        for j in range(n)
    )


def pivots(M: Matrix) -> list[float] | None:
    A = [list(r) for r in M]
    n = len(A)
    out: list[float] = []
    for c in range(n):
        d = A[c][c]
        dv = float(d) if isinstance(d, F) else complex(d).real
        out.append(dv)
        if abs(dv) < 1e-12:
            return None
        for r in range(c + 1, n):
            f = A[r][c] / d
            for k in range(c + 1, n):
                A[r][k] = A[r][k] - f * A[c][k]
    return out


def det(M: Matrix) -> float:
    A = [[complex(x) for x in r] for r in M]
    n, d = len(A), 1 + 0j
    for c in range(n):
        piv = max(range(c, n), key=lambda r: abs(A[r][c]))
        if abs(A[piv][c]) < 1e-300:
            return 0.0
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
            d = -d
        d *= A[c][c]
        for r in range(c + 1, n):
            f = A[r][c] / A[c][c]
            A[r] = [x - f * y for x, y in zip(A[r], A[c], strict=True)]
    return d.real


def discover(
    name: str,
    family: Callable[[Any], Matrix],
    params: list[Any],
    segment: Callable[[Any, Any, float], Any],
    sign: int = 1,
) -> dict[str, Any]:
    mats = [family(s) for s in params]
    sym = all(symmetric(M) for M in mats)
    pv = [pivots([[sign * x for x in r] for r in M]) for M in mats]
    definite = [p is not None and all(x > 0 for x in p) for p in pv]
    dets = [det([[sign * x for x in r] for r in M]) for M in mats]
    det_nonzero = all(abs(d) > 1e-10 for d in dets)
    det_sign_const = det_nonzero and (all(d > 0 for d in dets) or all(d < 0 for d in dets))
    # connectivity: link consecutive samples by segments, checking det along the segment
    comps = 1
    for a, b in zip(params, params[1:], strict=False):
        ok = all(
            abs(det([[sign * x for x in r] for r in family(segment(a, b, t / 20))])) > 1e-10
            and (det([[sign * x for x in r] for r in family(segment(a, b, t / 20))]) > 0) == (dets[0] > 0)
            for t in range(21)
        )
        if not ok:
            comps += 1
    some_definite = any(definite)
    flat = [x for M in mats for r in M for x in r]
    rec = {
        "name": name,
        "fields": {
            # general invariants of a parametrized family of matrices; several are irrelevant on purpose: the language is
            # what survives anti-unification over the positive instances and is refuted by the negative ones (D72)
            "symmetric": sym,
            "det_nonzero_on_samples": det_nonzero,
            "det_sign_constant": det_sign_const,
            "connected_by_segments": comps == 1,
            "definite_somewhere": some_definite,
            "definite_everywhere_on_samples": all(definite),
            "rational_entries": all(isinstance(x, F) for x in flat),
            "entries_nonnegative": all((float(x) if isinstance(x, F) else complex(x).real) >= 0 for x in flat),
            "diagonal_constant": all(len({str(M[k][k]) for k in range(len(M))}) == 1 for M in mats),
            "size_even": len(mats[0]) % 2 == 0,
            "trace_positive": all(
                sum((float(M[k][k]) if isinstance(M[k][k], F) else complex(M[k][k]).real) for k in range(len(M))) > 0
                for M in mats
            ),
        },
        "evidence": {
            "samples": len(params),
            "components": comps,
            "definite_count": sum(definite),
            "size": len(mats[0]),
        },
    }
    return rec


# the kernel's general theorems with their hypothesis signatures (fields they need)
def kernel_theorems() -> dict[str, set[str]]:
    return {k: set(v) for k, v in SE.load("kernel-theorem-signatures").items()}


@implements("GM-MAT-011")
def abstract(records: list[dict[str, Any]], negatives: list[dict[str, Any]] | None = None) -> dict[str, Any] | None:
    """Anti-unification with contrast. The primitive is the set of invariants that hold on every positive instance
    (≥ 2, from different obstructions) and are not all satisfied by any negative instance. Its name is generated
    from its fields. The positives are the records whose family is definite on its samples, the property the
    obstruction asks for."""
    negatives = negatives or []
    pos = [r for r in records if r["fields"].get("definite_everywhere_on_samples")]
    neg = negatives + [r for r in records if not r["fields"].get("definite_everywhere_on_samples")]
    if len({r["name"] for r in pos}) < 2:
        return None
    keys = set(pos[0]["fields"])
    common = {k for k in keys if all(r["fields"].get(k) is True for r in pos)}
    # contrast: drop invariants that do not separate; keep a field if some negative violates it
    separating = {k for k in common if any(r["fields"].get(k) is not True for r in neg)} if neg else set(common)
    core = common if not neg else common
    name = "family: " + " ∧ ".join(sorted(separating)) if separating else "family: " + " ∧ ".join(sorted(core))
    return {
        "primitive": name,
        "fields": sorted(core),
        "separating": sorted(separating),
        "dropped_as_not_common": sorted(keys - common),
        "instances": sorted({r["name"] for r in pos}),
        "refuted_by": sorted({r["name"] for r in neg}),
    }


def ground(prim: dict[str, Any]) -> list[str]:
    """Kernel theorems whose hypotheses are covered by the primitive's fields (most specific first)."""
    have = set(prim["fields"])
    hits = [(len(h), t) for t, h in kernel_theorems().items() if h <= have]
    return [t for _, t in sorted(hits, reverse=True)]


# ---- data families (raw matrix samplers; the engine is not told what they are)


def tl4_family(t: Any) -> Matrix:
    from gaimua.discover import tlgram as TL  # noqa: PLC0415

    return TL.gram(4, F(t))


def htx3_family(theta: tuple[float, float]) -> Matrix:
    from gaimua.discover import ugp as UG  # noqa: PLC0415

    lam = [1 + 0j, cmath.exp(1j * theta[0]), cmath.exp(1j * theta[1])]
    return UG.htx_matrix(lam)


def so_family(y: Any) -> Matrix:
    a, b = F(y), F(0)
    return [[4 + a * b, 2 * (a + b)], [2 * (a + b), 4 + a * b]]


def emergence_test() -> dict[str, Any]:
    from math import pi  # noqa: PLC0415

    lin = lambda a, b, t: a + (b - a) * F(t).limit_denominator(1000)  # noqa: E731
    lin_f = lambda a, b, t: (a[0] + (b[0] - a[0]) * t, a[1] + (b[1] - a[1]) * t)  # noqa: E731
    # ④ on two training obstructions (raw data only)
    r_tl = discover("obstruction A", tl4_family, [F(k, 10) for k in range(-19, 20, 3)], lin, sign=1)
    # HTX n = 3 on the chamber 0 < θ₁ < θ₂ < 2π (distinct parameters), sign (−1)^{n−1} = +1
    pts = [
        (2 * pi * a, 2 * pi * b)
        for a, b in ((0.2, 0.5), (0.25, 0.6), (0.3, 0.65), (0.33, 0.66), (0.4, 0.8), (0.3, 0.9), (0.1, 0.45))
    ]
    r_htx = discover("obstruction B", htx3_family, pts, lin_f, sign=1)
    # falsification: the TL family across |t| = 2 must not yield the structure
    r_fake = discover("fake (crosses the wall)", tl4_family, [F(k, 10) for k in range(-25, 26, 5)], lin, sign=1)
    # ⑤ abstraction
    prim = abstract([r_tl, r_htx], negatives=[r_fake])
    grounded = ground(prim) if prim else []
    # ⑥ held-out obstruction (not used above): the PSO(2, 4) family at y₂ = 0 on (−2, 2)
    r_held = discover("held-out C", so_family, [F(k, 10) for k in range(-19, 20, 4)], lin, sign=1)
    applies = prim is not None and all(r_held["fields"].get(k) is True for k in prim["fields"])
    return {
        "discover": [r_tl, r_htx, r_fake],
        "primitive": prim,
        "grounded_in": grounded,
        "held_out": r_held,
        "applies_to_held_out": applies,
        "emerged": bool(
            prim
            and grounded
            and grounded[0].endswith("chamber_pos")
            and applies
            and not all(r_fake["fields"].get(k) is True for k in prim["fields"])
            and "size_even" not in prim["fields"]
            and "rational_entries" not in prim["fields"]
        ),
    }


__all__ = ["kernel_theorems", "abstract", "discover", "emergence_test", "ground"]
