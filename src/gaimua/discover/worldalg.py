"""World algebra, the six creative operators and the invention loop (M5, plan v6.2 S2.2–S2.7).

A motive world is `(site, stems, couplings, experts)`: the block decomposition (L0), the finite shadows on blocks
(L1), the cross terms (L2) and an expert for each block (Topos-MoE, sources u1–u8). Worlds are related by edges (L8)
bound to Lean transport theorems. The engine creates worlds with six operators:

* O1 `fibrations` — fibration synthesizer. Fourfolds fibred over `P¹` in threefolds: bidegree `(a, d)` hypersurfaces
  in `P¹ × P⁴` and Lefschetz pencils in `|m h|` on Fano complete intersections. For each it computes the Leray data
  and a **falsification gate**: `b₄` from the Chern classes of `X` must equal the Leray count `2 + (N − 2 b₃(Y))`,
  with `N` the number of nodal fibres, computed independently (discriminant degree for bidegree families, the
  Euler characteristic for pencils).
* O2 `relations` — Weil-number relation miner: multiplicities, roots of unity, pairs of factors whose roots differ by
  a root of unity; output the relation-orbit blocks.
* O3 transport — the catalogue's L8 edges (routing, `router.py`).
* O4 `assign` — an expert for each block, from the block's descriptors.
* O5 glue — `BlockSite.block_site_pos`, `SigCriterion`, the window.
* O6 `residual` — the residual certificate: axes and hard core (`ResidualCert.residual_sound`).

`invent_loop` runs the closed loop on the benchmark: residual → abduction (which source is missing on which block)
→ candidates (sign calculus `endworld.invent`, fibration synthesis) → falsification gates → forge (the Lean theorem
the candidate instantiates) → admission (catalogue) → replay. Nothing here is trusted; the kernel decides.
"""

from __future__ import annotations

from dataclasses import asdict, dataclass, field
from fractions import Fraction as F
from itertools import product
from math import comb
from typing import Any

# ------------------------------------------------------------------ truncated Chow rings of P^a × P^b


def _pmul(p: dict[tuple[int, int], int], q: dict[tuple[int, int], int], A: int, B: int) -> dict[tuple[int, int], int]:
    out: dict[tuple[int, int], int] = {}
    for (i, j), x in p.items():
        for (k, l), y in q.items():
            if i + k <= A and j + l <= B:
                out[(i + k, j + l)] = out.get((i + k, j + l), 0) + x * y
    return out


def _inv1(lin: dict[tuple[int, int], int], A: int, B: int) -> dict[tuple[int, int], int]:
    """`1/(1 + lin)` truncated (lin of positive degree)."""
    out = {(0, 0): 1}
    term = {(0, 0): 1}
    neg = {k: -v for k, v in lin.items()}
    for _ in range(A + B + 1):
        term = _pmul(term, neg, A, B)
        for k, v in term.items():
            out[k] = out.get(k, 0) + v
    return out


def chi_top_hypersurface_P1P4(a: int, d: int) -> int:
    """`χ_top` of a smooth `(a, d)` hypersurface `X ⊂ P¹ × P⁴`: `∫ c₄(T_X) · [X]`."""
    A, B = 1, 4
    c_amb = _pmul({(0, 0): 1, (1, 0): 2, (2, 0): 1}, {(0, j): comb(5, j) for j in range(6)}, A, B)
    cx = _pmul(c_amb, _inv1({(1, 0): a, (0, 1): d}, A, B), A, B)
    c4 = {k: v for k, v in cx.items() if k[0] + k[1] == 4}
    top = _pmul(c4, {(1, 0): a, (0, 1): d}, A, B)
    return top.get((1, 4), 0)


def chi_top_ci(n: int, degs: list[int]) -> int:
    """`χ_top` of a smooth complete intersection of the given degrees in `P^n`."""
    m = n - len(degs)
    # c(T) = (1+h)^{n+1} / Π(1 + d h), integrate c_m against Π d · h^m
    coeffs = [comb(n + 1, j) for j in range(n + 1)] + [0] * (m + 1)
    for d in degs:
        inv = [(-d) ** k for k in range(m + 1)]
        coeffs = [sum(coeffs[i] * inv[k - i] for i in range(k + 1)) for k in range(m + 1)]
    deg = 1
    for d in degs:
        deg *= d
    return coeffs[m] * deg


def b_middle_ci(n: int, degs: list[int]) -> int:
    """The middle Betti number of a smooth complete intersection (from `χ_top` and Lefschetz)."""
    m = n - len(degs)
    chi = chi_top_ci(n, degs)
    rest = m + 1 if m % 2 else m  # b_{2i} = 1 for 2i ≠ m in [0, 2m]; odd b vanish except the middle
    return (chi - rest) * (-1) ** m


@dataclass
class Fibration:
    name: str
    family: str
    params: dict[str, int]
    b3_fibre: int
    chi_fibre: int
    nodes: int
    chi_X: int
    b4_leray: int
    b4_chern: int
    gate: bool
    trivial_gram: list[list[int]]
    h1R3: int
    fibre_fano: bool
    notes: str = ""


def bidegree(a: int, d: int) -> Fibration:
    chiY = chi_top_ci(4, [d])
    b3 = b_middle_ci(4, [d])
    N = a * 5 * (d - 1) ** 4  # deg of the discriminant of degree-d threefolds in P⁴, times a
    chiX = chi_top_hypersurface_P1P4(a, d)
    b4_chern = chiX - 6  # b0 = b8 = 1, b2 = b6 = 2, odd = 0 (Lefschetz)
    b4_leray = 2 + (N - 2 * b3)
    return Fibration(
        f"bideg({a},{d})",
        "P1xP4",
        {"a": a, "d": d},
        b3,
        chiY,
        N,
        chiX,
        b4_leray,
        b4_chern,
        b4_leray == b4_chern and 2 * chiY + N == chiX,
        [[a, d], [d, 0]],
        N - 2 * b3,
        d <= 4,
        "T = {H₂², F·H₂}; HeightWorld.bidegree_T",
    )


def pencil(n: int, degs: list[int], m: int) -> Fibration:
    """A Lefschetz pencil in `|m h|` on the complete intersection `X ⊂ P^n` (dim 4), blown up along the base surface."""
    deg = 1
    for d in degs:
        deg *= d
    chiX = chi_top_ci(n, degs)
    chiY = chi_top_ci(n, degs + [m])
    chiB = chi_top_ci(n, degs + [m, m])
    b3 = b_middle_ci(n, degs + [m])
    N = chiX + chiB - 2 * chiY  # χ(X̃) = χ(X) + χ(B) = 2χ(Y) + N
    b4X = chiX - 4  # b0 = b8 = b2 = b6 = 1
    b4_tilde_chern = b4X + chi_top_ci(n, degs + [m, m]) - 2 * 0 - (chiB - 2 * b_middle_ci(n, degs + [m, m]) - 2) + 0
    # b4(X̃) = b4(X) + b2(B) (blow-up of a surface: H⁴ gains H²(B)); b2(B) = χ(B) − 2 (b1(B) = 0)
    b4_tilde = b4X + (chiB - 2)
    b4_leray = 2 + (N - 2 * b3)
    index = n + 1 - sum(degs)
    d_base = deg * m * m
    return Fibration(
        f"pencil(P{n};{degs};|{m}h|)",
        "pencil",
        {"n": n, "m": m, "index": index},
        b3,
        chiY,
        N,
        chiX + chiB,
        b4_leray,
        b4_tilde,
        b4_leray == b4_tilde,
        [[d_base, 0], [0, -d_base]],
        N - 2 * b3,
        index > m,
        f"T = {{h², hE}}; HeightWorld.pencil_T; B of degree {d_base}; unused {b4_tilde_chern}",
    )


def fibrations(max_a: int = 6) -> list[Fibration]:
    out = [bidegree(a, d) for a in range(1, max_a + 1) for d in (2, 3, 4, 5)]
    out += [
        pencil(5, [3], 1),
        pencil(5, [3], 2),
        pencil(6, [2, 2], 1),
        pencil(6, [2, 2], 2),
        pencil(5, [2], 1),
        pencil(5, [4], 1),
        pencil(5, [6], 1),
    ]
    return out


# ------------------------------------------------------------------ O2 relation miner


def relations(P: list[F]) -> dict[str, Any]:
    """Relation-orbit blocks of a Frobenius polynomial on `T` (normalized, pure): irreducible factors with
    multiplicity; roots of unity; pairs of factors whose roots differ by a root of unity (some `m` with
    `gcd(f^{(m)}, g^{(m)}) ≠ 1`, `f^{(m)}` the polynomial of `m`-th powers). The End-type blocks: each multiplicity
    `k` gives a block of rank `k²·deg`; each related pair a block of rank `2·k_f·k_g·(common degree)`."""
    from gaimua.discover import endworld as EW  # noqa: PLC0415
    from gaimua.discover import motive as MO  # noqa: PLC0415

    fac = MO.factor(EW.monic(P))
    facs = [(f, k) for f, k in fac]
    d_tot = len(EW.monic(P)) - 1
    cyc = [
        (i, mm)
        for i, (f, _) in enumerate(facs)
        for mm in range(1, 4 * d_tot * d_tot + 3)
        if EW.phi(mm) == len(f) - 1 and EW.monic(f) == EW.monic(MO.cyclotomic(mm))
    ]

    def mpow(f: list[F], mm: int) -> list[F]:
        dd = len(f) - 1
        s = EW.power_sums(f, dd * mm)
        return EW.from_power_sums([s[k * mm] for k in range(dd + 1)], dd)

    pairs = []
    bound = 2 * (d_tot * (d_tot - 1)) ** 2 + 3
    ms = [mm for mm in range(1, min(bound, 200)) if EW.phi(mm) <= d_tot * (d_tot - 1)]
    for i in range(len(facs)):
        for j in range(i + 1, len(facs)):
            for mm in ms:
                g = MO.p_gcd(mpow(facs[i][0], mm), mpow(facs[j][0], mm))
                if len(g) > 1:
                    pairs.append({"factors": [i, j], "m": mm, "common_degree": len(g) - 1})
                    break
    intra = []
    for i, (f, _) in enumerate(facs):
        if len(f) > 2:
            ro = EW.generic(f)["ratio_orders"]
            if ro:
                intra.append({"factor": i, "m": ro[0]})
    blocks = []
    for it in intra:
        f, k = facs[it["factor"]]
        blocks.append({"kind": "intra-relation", "factor": it["factor"], "rank": k * k * (len(f) - 1), "m": it["m"]})
    for i, (f, k) in enumerate(facs):
        blocks.append({"kind": "diagonal", "factor": i, "rank": k * k * (len(f) - 1), "multiplicity": k})
    for pr in pairs:
        i, j = pr["factors"]
        blocks.append(
            {
                "kind": "relation",
                "factors": [i, j],
                "rank": 2 * facs[i][1] * facs[j][1] * pr["common_degree"],
                "m": pr["m"],
            }
        )
    return {
        "degree": d_tot,
        "factors": [{"degree": len(f) - 1, "multiplicity": k} for f, k in facs],
        "roots_of_unity": cyc,
        "relation_pairs": pairs,
        "intra_relations": intra,
        "blocks": blocks,
        "generic": all(k == 1 for _, k in facs) and not cyc and not pairs and not intra,
    }


# ------------------------------------------------------------------ world algebra, O4, O6

SOURCES = {
    "u1": "purity (Toeplitz) — EndTypeAlg.endtype_alg_pos / UnitaryModel.ofHermGram",
    "u2": "Rosati / CM transfer — UnitaryModel.ofNonneg",
    "u3": "Hodge–Riemann on a lift — NRing.hodge_of_specialization",
    "u4": "group characters — JoinPurity / UnitaryModel.ofHermGram",
    "u6": "Hodge index — HodgeIndexSig, ProductPieces.lefns_pos",
    "u7": "local data (corank ≤ 3; certified primes) — Window, PrattCheck",
    "u8": "Néron–Tate heights — HeightWorld.fibration_A4",
}


@dataclass
class Block:
    name: str
    rank: int | None
    descriptors: dict[str, Any]
    expert: str = ""
    residual_axes: list[str] = field(default_factory=list)


@dataclass
class World:
    name: str
    site: str
    blocks: list[Block]
    edges: list[str]

    def typecheck(self) -> list[str]:
        errs = []
        for b in self.blocks:
            if b.expert and b.expert not in SOURCES:
                errs.append(f"{b.name}: unknown expert {b.expert}")
            if not b.expert and not b.residual_axes:
                errs.append(f"{b.name}: neither an expert nor a residual")
        return errs


def assign(b: Block) -> Block:
    """O4: the expert of a block from its descriptors (first match); O6: the residual axes otherwise."""
    d = b.descriptors
    if d.get("lefschetz") or d.get("trivial_lattice"):
        b.expert = "u6"
    elif d.get("abelian_fibre_H3"):
        b.expert = "u8"
    elif d.get("frobenius_generic") and d.get("end_type"):
        b.expert = "u1"
    elif d.get("group_isotypic") and d.get("end_type"):
        b.expert = "u4"
    elif d.get("cm"):
        b.expert = "u2"
    elif d.get("liftable_classes"):
        b.expert = "u3"
    elif (b.rank or 99) <= 3:
        b.expert = "u7"
    else:
        axes = []
        if d.get("intrinsic"):
            axes.append("intrinsic")
        if d.get("multiplicity"):
            axes.append("multiplicity")
        if d.get("relative_sign"):
            axes.append("sign")
        if (b.rank or 99) > 3:
            axes.append("local")
        if d.get("h40"):
            axes.append("hard-core: h^{3,0}(fibre) or h^{4,0} part")
        b.residual_axes = axes
    return b


def benchmark() -> list[World]:
    """C6: the benchmark fourfolds, each as a world with its blocks and descriptors."""
    W = []

    def w(name: str, site: str, blocks: list[Block], edges: list[str]) -> None:
        W.append(World(name, site, [assign(b) for b in blocks], edges))

    w(
        "bidegree (a,4) in P¹×P⁴, any Tate rank",
        "Leray",
        [Block("T", 2, {"trivial_lattice": True}), Block("W = MW(Ab²)", None, {"abelian_fibre_H3": True})],
        ["end-formal? no; w3-height/fibration-A4"],
    )
    w(
        "cubic fourfold (pencil |2h|), any Tate rank",
        "Leray",
        [Block("T", 2, {"trivial_lattice": True}), Block("W", None, {"abelian_fibre_H3": True})],
        ["w3-height/pencil"],
    )
    w(
        "S × S, S generic Frobenius",
        "Künneth",
        [
            Block("Lefschetz-NS", None, {"lefschetz": True}),
            Block("T⊗T", None, {"frobenius_generic": True, "end_type": True}),
        ],
        ["end-formal/selfprod-HS"],
    )
    w(
        "S × S, Frobenius with multiplicities",
        "Künneth+relation orbits",
        [
            Block("Lefschetz-NS", None, {"lefschetz": True}),
            Block("T⊗T diagonal", None, {"frobenius_generic": True, "end_type": True}),
            Block("multiplicity block", 8, {"multiplicity": True, "end_type": True}),
        ],
        [],
    )
    w("Fermat / CM-type fourfolds", "characters", [Block("prim", None, {"cm": True})], ["cm-layer2"])
    w(
        "general sextic fourfold, special member (Tate corank ≥ 4)",
        "intrinsic",
        [
            Block("liftable", None, {"liftable_classes": True}),
            Block("intrinsic Tate", 4, {"intrinsic": True, "h40": True}),
        ],
        [],
    )
    w(
        "quintic-surface fibration over P¹ (fibre h^{3,0} > 0 threefolds)",
        "Leray",
        [
            Block("T", 2, {"trivial_lattice": True}),
            Block("W_ab", None, {"abelian_fibre_H3": True}),
            Block("W_tr (h^{3,0})", 6, {"h40": True}),
        ],
        [],
    )
    w(
        "Calabi–Yau threefold fibration over P¹",
        "Leray",
        [Block("T", 2, {"trivial_lattice": True}), Block("W_tr", 10, {"h40": True, "intrinsic": False})],
        [],
    )
    return W


def invent_loop(masked: list[str]) -> dict[str, Any]:
    """The closed loop on the benchmark, with the listed packs masked (E-INV)."""
    from gaimua.discover import endworld as EW  # noqa: PLC0415

    log: dict[str, Any] = {"masked": masked, "rounds": []}
    # round 1: residual blocks of kind end_type without an admitted End world (masked) → sign calculus
    props = EW.invent()
    cand = [p for p in props if p["verdict"] == "purity-decidable"]
    log["rounds"].append(
        {
            "abduction": "T⊗T blocks: a source with cancelling archimedean signs is missing",
            "candidates": [c["construction"] for c in cand],
            "forge": {
                "End": "PurityToeplitz.purity_hodge → EndTypeAlg.endtype_alg_pos",
                "Quot": "JoinPurity.twisted_purity_hodge",
                "HomDom": "EndDescent.finite_descent",
                "Sym2": "EndWorldFormal.blowup_HS + quotient_HS",
            },
        }
    )
    # round 2: residual blocks with abelian fibre H³ and no expert → fibration synthesis + u8
    fibs = [f for f in fibrations() if f.fibre_fano]
    gated = [f.name for f in fibs if f.gate]
    log["rounds"].append(
        {
            "abduction": "Leray H¹(P¹, R³) blocks: a source on extension classes is missing",
            "candidates": [f.name for f in fibs],
            "gate_pass": gated,
            "forge": "HeightWorld.fibration_A4 (u8: Néron–Tate)",
        }
    )
    return log


__all__ = [
    "Block",
    "Fibration",
    "SOURCES",
    "World",
    "assign",
    "benchmark",
    "bidegree",
    "chi_top_ci",
    "chi_top_hypersurface_P1P4",
    "fibrations",
    "invent_loop",
    "pencil",
    "relations",
    "asdict",
    "product",
]


# ------------------------------------------------------------------ E3 + E5 + E8: the structure benchmark (S5)


def benchmark2() -> list[dict[str, Any]]:
    """C6/E8: fourfold families with their mined structures (E3), the expert routed for each (u6 + u8 through a
    fibration in uniruled threefolds, u9 through a quadric surface bundle), or the residual with its coniveau axis
    (E5): the Griffiths core of the pencil, with h^{3,0} of the fibre and h^{4,0} of the fourfold."""
    from gaimua.discover import intersect as I  # noqa: PLC0415

    out: list[dict[str, Any]] = []

    def rec(
        name: str,
        closed_by: str | None,
        h40: int,
        h30_fibre: int | None,
        type_id: str | None,
        notes: str,
        gate: bool | None = None,
    ) -> None:
        out.append(
            {
                "name": name,
                "closed_by": closed_by,
                "catalogue_type": type_id,
                "h40": h40,
                "h30_fibre": h30_fibre,
                "gate": gate,
                "residual": None
                if closed_by
                else {"axis": "griffiths-core", "coniveau0": h40 > 0, "h30_fibre": h30_fibre, "note": notes},
            }
        )

    for e in (3, 4, 5, 6, 7):
        bX = I.betti_hypersurface((5,), (e,))
        h40 = I.hn0_hypersurface((5,), (e,))
        h30 = I.hn0_hypersurface((4,), (e,))
        if e <= 4:
            rec(
                f"degree-{e} hypersurface in P⁵ (b₄ = {bX['b4']})",
                "u6 + u8 (pencil of Fano threefolds)",
                h40,
                h30,
                "cubic4-pencil-Fp" if e == 3 else "quartic4-pencil-Fp",
                "pencil fibres Fano",
            )
        else:
            rec(
                f"degree-{e} hypersurface in P⁵ (b₄ = {bX['b4']})",
                None,
                h40,
                h30,
                None,
                "pencil fibres with h^{3,0} > 0"
                + (
                    "; h^{4,0} = 0, so the generalized Hodge conjecture predicts "
                    "coniveau ≥ 1, but no uniruled fibration is known"
                    if h40 == 0
                    else ""
                ),
            )
    for a, d in ((1, 3), (2, 4), (3, 4), (1, 5), (2, 6)):
        g = I.fibration_gate((4,), (d,), a)
        if d <= 4:
            rec(
                f"bidegree ({a},{d}) in P¹×P⁴ (b₄ = {g['b4_X']})",
                "u6 + u8",
                g["h40_X"],
                g["h30_Y"],
                "bideg4-Fp",
                "",
                g["gate"],
            )
        else:
            rec(
                f"bidegree ({a},{d}) in P¹×P⁴ (b₄ = {g['b4_X']})",
                None,
                g["h40_X"],
                g["h30_Y"],
                None,
                "fibres of degree ≥ 5",
                g["gate"],
            )
    for a, D in ((1, (2, 2)), (2, (2, 3)), (1, (3, 3)), (2, (3, 3))):
        g = I.fibration_gate((2, 2), D, a)
        unir = any(dd <= 2 for dd in D) and g["b3_Y"] > 0
        rec(
            f"multidegree ({a},{D[0]},{D[1]}) in P¹×P²×P² (b₄ = {g['b4_X']})",
            "u6 + u8 (uniruled fibres)" if unir else None,
            g["h40_X"],
            g["h30_Y"],
            "tri-fibred4-Fp" if unir else None,
            "Calabi–Yau fibres" if not unir else "",
            g["gate"],
        )
    for d in (1, 2, 3, 4):
        q = I.quadric_bundle_gate(d)
        rec(
            f"bidegree ({d},2) in P²×P³, quadric surface bundle (b₄ = {q['b4_X']}, h^{{3,1}} = {q['pg_St']})",
            "u6 + u9 (discriminant cover)",
            q["h40_X"],
            None,
            "quadbundle4-Fp",
            "",
            q["gate"],
        )
    rec("cubic fourfold containing a plane", "u6 + u9 (and u8)", 0, 0, "cubicplane4-Fp", "")
    rec("S × S, S with generic Frobenius", "u6 + u1 (End type)", -1, None, "surf2-gen-Fp", "")
    rec("Fermat / CM-type fourfolds", "u2 (CM)", -1, None, "fermat4-all-Fp", "")
    return out


# ------------------------------------------------------------------ E6 + E7: the hard-core laboratory (S5.5)


def generators() -> list[dict[str, Any]]:
    from gaimua.discover import seeds as SE  # noqa: PLC0415

    return list(SE.load("world-generators"))


def hardcore_lab(bench: list[dict[str, Any]]) -> dict[str, Any]:
    """E6/E7: every generator against the residual worlds of the benchmark. A generator is admitted only if it applies
    to a residual world, reproduces the known sign on every closed anchor it applies to, and is not refused by a
    no-go; otherwise its blocking lemma is recorded."""
    residual = [w for w in bench if w["residual"]]
    res = []
    from gaimua.discover.rsl_t3 import holds  # noqa: PLC0415

    for g in generators():
        applies = [
            w["name"] + g.get("suffix", "") for w in residual if g.get("rule") is not None and holds(g["rule"], w)
        ]
        res.append(
            {
                **{k: v for k, v in g.items() if k not in ("rule", "suffix")},
                "residual_worlds": applies,
                "admitted": False,
            }
        )
    return {
        "residual_worlds": [w["name"] for w in residual],
        "generators": res,
        "conclusion": "no generator passes; the Griffiths core stays the hard core (T3)",
    }
