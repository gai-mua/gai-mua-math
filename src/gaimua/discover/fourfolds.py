"""The classes of fourfolds for the arithmetic summit (D60; P4.4): Hodge numbers, bridge types, the residual wall.

For a smooth hypersurface `Y ⊂ ℙ⁵` of degree `d` (in any characteristic, through a lift to `W(k)` and smooth proper base
change), the primitive Hodge numbers of the lift are those of the Fermat hypersurface (Griffiths: `h^{4−q,q}_prim` is
the dimension of the Jacobian ring in degree `(q + 1) d − 6`; for Fermat the ring is monomial, exponents `≤ d − 2`).
The engine reads the bridge type from the Hodge numbers:

* `tate`  — `h^{4,0} = h^{3,1} = 0` (`d ≤ 2`): `H⁴_prim` of type `(2, 2)`; the lift's Hodge classes are algebraic
  (quadrics are cellular), they specialize to span `H⁴_prim`, and the form is positive (Hodge–Riemann on the lift):
  the lift edge, E-conditional;
* `k3`    — `h^{4,0} = 0`, `h^{3,1} = 1` (`d = 3`): a divisorial bridge to a hyperkähler fourfold (the Fano variety of
  lines, `CubicFourfold.cubic_hodge`), E-conditional;
* `level2`— `h^{4,0} = 0`, `h^{3,1} > 1` (`d = 4, 5`): a divisorial bridge is not excluded; it needs a correspondence to a
  variety `F` with the sign relation (`DivisorialBridge.divisorial_bridge`) — for the Fano variety of lines this is the
  cylinder relation, the engine's wish `CylRel`;
* `level4`— `h^{4,0} > 0` (`d ≥ 6`): no divisorial bridge on all of `H⁴_prim` (`DivisorialBridge.nogo_divisorial`, the
  real part of `H^{4,0} ⊕ H^{0,4}` is positive and killed); only a weight-4 bridge to an abelian fourfold or a square
  of a K3 surface (`weight4_bridge`) can carry the Tate classes: the wall of the general summit.
"""

from __future__ import annotations

from functools import lru_cache
from typing import Any


@lru_cache(maxsize=None)
def bounded(n: int, t: int, b: int) -> int:
    """Monomials of degree `t` in `n` variables with every exponent `≤ b`."""
    if t < 0:
        return 0
    if n == 0:
        return 1 if t == 0 else 0
    return sum(bounded(n - 1, t - e, b) for e in range(0, min(b, t) + 1))


def hypersurface_hodge(d: int, n: int = 4) -> dict[str, int]:
    """Primitive Hodge numbers of the middle cohomology of a smooth degree-`d` hypersurface of dimension `n`."""
    out = {}
    for q in range(n + 1):
        out[f"h{n - q}{q}"] = bounded(n + 2, (q + 1) * d - (n + 2), d - 2)
    return out


def bridge_type(h: dict[str, int]) -> str:
    if h["h40"] > 0:
        return "level4"
    if h["h31"] == 0:
        return "tate"
    if h["h31"] == 1:
        return "k3"
    return "level2"


ROUTE = {
    "tate": {
        "world_type": "hyp4-tate-Fp",
        "edge": "lift (Specialization.hodge_of_specialization)",
        "status": "E-conditional",
    },
    "k3": {
        "world_type": "cubic4-Fp",
        "edge": "divisorial bridge to F(Y) (CubicFourfold.cubic_hodge)",
        "status": "E-conditional",
    },
    "level2": {
        "world_type": "hyp4-level2-Fp",
        "edge": "divisorial bridge, wish CylRel (cylinder relation for F(Y))",
        "status": "wish",
    },
    "level4": {
        "world_type": "hyp4-level4-Fp",
        "edge": "weight-4 bridge only (nogo_divisorial), wish W4Bridge",
        "status": "wish",
    },
}


def table(ds: range = range(2, 9)) -> list[dict[str, Any]]:
    rows = []
    for d in ds:
        h = hypersurface_hodge(d)
        t = bridge_type(h)
        rows.append({"degree": d, **h, "b4_prim": sum(h.values()), "type": t, **ROUTE[t]})
    return rows


def rational_curve_families(d: int, emax: int = 6) -> list[dict[str, int]]:
    """Expected dimension of the family of rational curves of degree e on a general degree-d hypersurface in ℙ⁵:
    (n + 1)(e + 1) − 4 − (d e + 1) = e (6 − d) + 1. A family whose base S has dimension s gives a cylinder map
    α : H⁴(Y) → H^{2(s − 2)}(S) … landing in H²(S) only for s ≥ 2; for d ≥ 6, s ≤ 1 for every e, so every cylinder map
    from rational curves kills H⁴_van (H^{≤2} of a curve or a point is invariant under monodromy)."""
    return [{"e": e, "dim_family": e * (6 - d) + 1} for e in range(1, emax + 1)]
