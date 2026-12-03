"""The universe enumerator (E10), the mechanism matcher (E11) and the catalogue-driven benchmark (E9) of plan v7.

The universe 𝒰₀ is the smooth hypersurfaces `X` of multidegree `D` in a product `P = Π P^{n_i}` with `dim X = 4`. These
are exactly the products with `Σ n_i = 5`, with `D` ample, or with `d_i = 0` on some factor (a product with that
factor). For each `X`:

* Hodge data: `h^{4,0}` (adjunction, `intersect.hn0_hypersurface`), the Betti numbers (Lefschetz and `χ_top`), `ρ₁`.
* Mechanism: the first that applies, in an order fixed in advance.
  - `level-0`: `b₄ = rank of the ambient H⁴` (no primitive part beyond the ambient classes, which are products of
    divisors): u6.
  - `blowup`: `D` is linear in a `P¹` factor, so `X = Bl_S(M)` with `S` a complete-intersection surface of
    multidegree `(D', D')` in `M`. A4 for `X` ⇐ A4 for `M` (a product of projective spaces, level 0) + Hodge index on
    `S` (`LevelTwo.blowup_surface_A4`).
  - `fibration-u8`: a projection to `P¹` with uniruled fibres (`D'_j ≤ n_j` on every factor of the fibre, Fano
    fibre): Néron–Tate heights (`ConiveauReduction.uniruled_A4`; `fibred_A4_E` for `b₂(Y) = 1`).
  - `quadric-u9`: a projection to a surface `P²` whose fibres are quadric surfaces in `P³` (`D = (d, 2)` on
    `P² × P³`): the discriminant cover (`ConiveauReduction.quadbundle_A4`).
  - `projection-to-P3`: `D = (d, 1)` on `P³ × P²` or `(d, 2)` on `P³ × P¹` (conic, respectively 2-point fibres): a
    projective bundle over the complement, recorded as `P2-bundle/branched cover` with mechanism to be decided
    (residual `level-1-other`) unless `h^{4,0} = 0` and a projection to `P¹` is uniruled.
  - `cylinder`: a hypersurface of degree `d ≤ 5` in `P⁵` (Fano with a family of lines of dimension `≥ 2`): the
    cylinder scalar `λ = −d!` (`CylinderScalarCI.fano_ci_scalar`, `ScalarBridge.scalar_bridge`).
  - `core`: `h^{4,0} > 0`, the level obstruction (`DivisorialBridge.nogo_divisorial`).
  - `gap`: anything else (`h^{4,0} = 0` with no mechanism): a named gap, not hidden.
"""

from __future__ import annotations

from itertools import combinations_with_replacement
from itertools import product as iprod
from typing import Any

from gaimua.discover import intersect as I

PRODUCTS = [(5,), (1, 4), (2, 3), (1, 1, 3), (1, 2, 2), (1, 1, 1, 2), (1, 1, 1, 1, 1)]


def ambient_b4(dims: tuple[int, ...]) -> int:
    return sum(1 for e in iprod(*[range(n + 1) for n in dims]) if sum(e) == 2)


def enumerate_universe(max_deg: int = 6) -> list[dict[str, Any]]:
    out = []
    for dims in PRODUCTS:
        if len(dims) == 1:
            degs = [(d,) for d in range(2, max_deg + 3)]
        else:
            ranges = [range(1, max_deg + 1) for _ in dims]
            degs = [D for D in iprod(*ranges)]
        seen = set()
        for D in degs:
            key = tuple(sorted(zip(dims, D)))  # noqa: B905
            if key in seen:
                continue
            seen.add(key)
            if sum(D) > 4 * max_deg + 6:
                continue
            out.append({"dims": dims, "deg": D})
    return out


def uniruled_hyp(dims: tuple[int, ...], D: tuple[int, ...]) -> bool:
    """Sufficient criteria for a smooth hypersurface of multidegree `D` in `Π P^{n_i}` to be uniruled: a factor with
    `n_j ≥ 2` and `d_j ≤ n_j` (the fibres of the other projection are Fano hypersurfaces of positive dimension), a factor
    with `n_j = 1`, `d_j = 1` (a blow-up, rational), or `X` Fano (`Σ d_j < Σ (n_j + 1)` on each factor: `d_j ≤ n_j`)."""
    if any(n >= 2 and d <= n for n, d in zip(dims, D, strict=True)):
        return True
    if any(n == 1 and d == 1 for n, d in zip(dims, D, strict=True)):
        return True
    return all(d <= n for n, d in zip(dims, D, strict=True))


def classify(dims: tuple[int, ...], D: tuple[int, ...]) -> dict[str, Any]:
    hd = I.hodge4(dims, D)
    h40, h31 = hd["h40"], hd["h31"]
    b = I.betti_hypersurface(dims, D)
    amb = ambient_b4(dims)
    rec: dict[str, Any] = {
        "dims": dims,
        "deg": D,
        "h40": h40,
        "h31": h31,
        "h22": hd["h22"],
        "b4": b["b4"],
        "b3": b["b3"],
        "amb_b4": amb,
        "uniruled": uniruled_hyp(dims, D),
    }
    mech = None
    detail = ""
    if b["b4"] == amb and b["b3"] == 0:
        mech, detail = "level-0", "H⁴ = ambient classes (u6)"
    if mech is None:
        for i, (n, d) in enumerate(zip(dims, D, strict=True)):
            if n == 1 and d == 1:
                mech, detail = "blowup", f"linear in P¹ factor {i}: Bl_S of the product of the other factors"
                break
    if mech is None and h40 == 0 and h31 == 0 and rec["uniruled"]:
        mech, detail = (
            "u3-full",
            (
                "h^{4,0} = h^{3,1} = 0 and uniruled: H⁴ is spanned by algebraic classes over ℂ "
                "(Conte–Murre), which specialize from the lift and give Hodge–Riemann"
            ),
        )
    if mech is None:
        for i, (n, d) in enumerate(zip(dims, D, strict=True)):  # noqa: B007
            if n == 1:
                fd = tuple(x for j, x in enumerate(dims) if j != i)
                fD = tuple(x for j, x in enumerate(D) if j != i)
                if uniruled_hyp(fd, fD) and I.hn0_hypersurface(fd, fD) == 0:
                    mech, detail = "fibration-u8", f"over P¹ (factor {i}), fibre of multidegree {fD} in {fd}: uniruled"
                    break
    if mech is None and sorted(dims) == [2, 3]:
        i3 = dims.index(3)
        if D[i3] == 2:
            mech, detail = "quadric-u9", f"quadric surface bundle over P², discriminant degree {4 * D[1 - i3]}"
    if mech is None and len(dims) == 2:
        for i in (0, 1):
            n, d = dims[i], D[i]
            m = dims[1 - i]
            if n >= 2 and d <= n and m in (2, 3):
                fibre = "conic" if (n, d) == (2, 2) else ("plane curve" if n == 2 else f"degree-{d} surface")
                mech = "pullback-pencil-u8"
                detail = (
                    f"π : X → P{m} with Fano fibres ({fibre} in P{n}); the pencil of hyperplanes of P{m} through a "
                    f"general codimension-2 linear space pulls back to uniruled threefolds; blow up π⁻¹ of the base "
                    f"locus (a smooth surface), apply u8, blow down"
                )
                break
    if mech is None and dims == (5,) and D[0] <= 5:
        mech, detail = "cylinder", f"λ = −{D[0]}! (lines; CylinderScalarCI)"
    if mech is None and h40 > 0:
        mech, detail = "core", "h^{4,0} > 0: level obstruction (nogo_divisorial)"
    if mech is None:
        mech, detail = "gap", "h^{4,0} = 0, no mechanism matched"
    rec["mechanism"] = mech
    rec["detail"] = detail
    return rec


def run(max_deg: int = 6) -> dict[str, Any]:
    fams = enumerate_universe(max_deg)
    recs = [classify(f["dims"], f["deg"]) for f in fams]
    by = {}
    for r in recs:
        by[r["mechanism"]] = by.get(r["mechanism"], 0) + 1
    low = [r for r in recs if r["h40"] == 0]
    closed_low = [r for r in low if r["mechanism"] not in ("gap", "core")]
    return {
        "families": len(recs),
        "by_mechanism": by,
        "h40_zero": len(low),
        "h40_zero_closed": len(closed_low),
        "gaps": [r for r in recs if r["mechanism"] == "gap"],
        "records": recs,
        "core_all_h40_positive": all(r["h40"] > 0 for r in recs if r["mechanism"] == "core"),
    }


__all__ = ["PRODUCTS", "ambient_b4", "classify", "enumerate_universe", "run", "combinations_with_replacement"]
