"""Channels and the place site of a wall point of a hypergeometric family (plan v16.1 Y5): domain library.

The wall point is a row of the family data (`tools/m5_hgmfam.py`): p, t, the determinant sign ε, the Tate shape
(eigenvalue +1 and −1 multiplicities), the non-Tate quadratic factor u² + c u + 1, the Newton polygon. The question is
the sign of the intersection form on the rank-3 Tate part A.

* `context(row)` — the place site: the primes where a channel's theorem hypotheses fail. These are read from the
  hypotheses, not listed: ℓ | |G| (the invariant projector is not ℓ-integral), ℓ = p (crystalline place), ℓ | Res(P_A,
  P_W) (the primary decomposition of the lattice is not orthogonal-unimodular), and ∞.
* `places_split(K, ctx)` — the decomposition of the positivity leaf along the place site (the move "local–global").
* channels — `crystal-ogus` (ε_p by Ogus 1979 Prop. 3.13.2 on the Hodge–Newton middle piece), `lattice-split`
  (ε_ℓ = 1 off the place site), `lattice-models` (local models at ℓ | Res: `latmodels.models`), `free-at-G`
  (ℓ | |G|: no integral constraint is known), `cycles-monomial` (explicit planes of monomial type), and
  `experiment-forms` (random rational ternary forms with all local invariants: data for relation discovery).
"""

from __future__ import annotations

from fractions import Fraction as F
from random import Random
from typing import Any

from gaimua.attack import localinv as LI
from gaimua.discover import latmodels as LM
from gaimua.discover import ogus as OG
from gaimua.discover.channels import Channel, register
from gaimua.discover.knowledge import Constraint, Knowledge, Leaf

LIT_OGUS = (
    "Ogus, Supersingular K3 crystals (Astérisque 64, 1979), Def. 3.1 (no parity condition on the rank) and "
    "Prop. 3.13.2 (the Tate module has Hasse invariant −1), applied to the Hodge–Newton middle piece (Katz, "
    "Slope filtration of F-crystals, Thm 1.6.1) twisted by −1: rank 3, Hodge numbers (1, 1, 1), perfect "
    "self-dual pairing (Poincaré duality; invariant projector integral for p ∤ |G|), slopes all 1"
)
LIT_SPLIT = (
    "unimodular orthogonal summand: the invariant projector is ℓ-integral for ℓ ∤ |G|, the primary "
    "decomposition of a unimodular ℤ_ℓ-lattice under an isometry is orthogonal and unimodular when Res is an "
    "ℓ-unit, and a unimodular ℤ_ℓ-form (ℓ odd) has Hasse invariant 1 (O'Meara 92:2; Lean "
    "GaiMua.Base.Hilbert.hilbert_trivial)"
)


def _primes(x: F) -> set[int]:
    return set(LM.LI_primes(x.numerator))


def context(row: dict[str, Any], group_primes: tuple[int, ...] = (2, 3)) -> dict[str, Any]:
    a, b, c = LM.shape(row)
    pw1, pwm1 = 2 + c, 2 - c
    res_primes: set[int] = set()
    if a:
        res_primes |= _primes(pw1)
    if b:
        res_primes |= _primes(pwm1)
    p = row["p"]
    hn = OG.hodge_newton_touch(row)
    return {
        "row": row,
        "p": p,
        "t": row["t"],
        "shape": (a, b),
        "c": c,
        "P_W(1)": pw1,
        "P_W(-1)": pwm1,
        "group_primes": set(group_primes),
        "res_primes": res_primes - set(group_primes) - {p},
        "hn": hn,
    }


def wall_knowledge(row: dict[str, Any]) -> Knowledge:
    K = Knowledge(f"wall({row['p']},{row['t']})", "pos")
    K.add_leaf(Leaf("pos", [1, -1], kind="positivity:rank-3 form on the Tate part"))
    return K


def places_split(K: Knowledge, ctx: dict[str, Any], bridge: str, bridge_status: str = "E") -> dict[str, Any]:
    """Local–global decomposition of `pos`: ε at ∞, at p, at each prime of the place site, and the rest. The
    product over all places is 1 (the bridge, a Hilbert product formula), valid when A has a rational form (the
    Tate condition); `pos ⇔ ε_∞ = 1` for a rank-3 form of positive discriminant (the spinor condition)."""
    parts = [Leaf("eps_inf", [1, -1], kind="eps@inf"), Leaf(f"eps_{ctx['p']}", [1, -1], kind="eps@p")]
    parts += [Leaf(f"eps_{q}", [1, -1], kind="eps@G") for q in sorted(ctx["group_primes"])]
    parts += [Leaf(f"eps_{q}", [1, -1], kind="eps@res") for q in sorted(ctx["res_primes"])]
    parts.append(Leaf("eps_rest", [1, -1], kind="eps@rest"))
    K.add_leaf(Leaf("cond:C-TATE-HGM", [True, False], kind="condition"))
    K.add_leaf(
        Leaf(
            "cond:d(A)>0",
            [True, False],
            kind="condition:disc",
            reasons=[{"reason": "v15: under C-SPINOR-HGM (Wall–Milnor)", "status": "conjecture"}],
        )
    )
    rec = K.decompose(
        "pos",
        parts,
        Constraint("prod", [x.id for x in parts], 1, bridge, bridge_status, when=("cond:C-TATE-HGM", True)),
    )
    K.constraints.append(
        Constraint(
            "eq",
            ["pos", "eps_inf"],
            None,
            "bit_by_hasse (rank 3, positive discriminant)",
            "E",
            when=("cond:d(A)>0", True),
        )
    )
    return rec


# ---- channels


def _ch_crystal(leaf: Leaf, ctx: dict[str, Any]) -> dict[str, Any]:
    if ctx["hn"]["hn_decomposition"]:
        return {"decided": -1, "reason": LIT_OGUS, "status": "Lit"}
    return {"nothing": f"no Hodge–Newton decomposition (Newton slopes {ctx['hn']['newton_V']})"}


def _ch_split(leaf: Leaf, ctx: dict[str, Any]) -> dict[str, Any]:
    return {"decided": 1, "reason": LIT_SPLIT, "status": "Lit"}


def _ch_models(leaf: Leaf, ctx: dict[str, Any]) -> dict[str, Any]:
    l = int(leaf.id.split("_")[1])
    m = LM.models(ctx["row"], l)
    ctx.setdefault("lattice_models", {})[l] = m
    if m["certificate"]:
        return {
            "residual": {
                "kind": "two unimodular F-stable models, same characteristic polynomial, same d(A) and "
                "d(V) classes at ℓ, opposite ε_ℓ(A)",
                "l": l,
                "same_data": m["certificate"]["same_data"],
                "model_plus": m["certificate"]["model_plus"],
                "model_minus": m["certificate"]["model_minus"],
                "all_models": [
                    {k: x[k] for k in ("diag", "lambda", "glue", "eps_l_A", "dA_class", "dV_class")}
                    for x in m.get("kept", [])
                ],
            }
        }
    return {"nothing": m["verdict"]}


def _ch_free(leaf: Leaf, ctx: dict[str, Any]) -> dict[str, Any]:
    l = int(leaf.id.split("_")[1])
    # two diagonal forms with the same discriminant class at ℓ and opposite Hasse invariants at ℓ
    reps = [1, 2, 3, 5, 6, 7, 10, 11, 13, 14, 15, 21, 22]
    pair = None
    for x in reps:
        for y in reps:
            f1, f2 = (1, 1, x * y), (x, y, 1)
            if LI.sq_class(x * y, l) == LI.sq_class(x * y, l) and LI.hasse(f1, l) != LI.hasse(f2, l):
                pair = {"form_1": f1, "form_2": f2, "hasse": [LI.hasse(f1, l), LI.hasse(f2, l)], "same_disc": x * y}
                break
        if pair:
            break
    bh = ctx.get("bh") or LM.bh_lattice()
    ctx["bh"] = bh
    return {
        "residual": {
            "kind": "no integral constraint at ℓ | |G| (the invariant sublattice is not an orthogonal "
            "summand); two forms with the same discriminant and opposite ε_ℓ",
            "l": l,
            "pair": pair,
            "monodromy_lattice_det_primes": bh.get("det_primes"),
        }
    }


def _ch_cycles(leaf: Leaf, ctx: dict[str, Any]) -> dict[str, Any]:
    # planes {x_i = a x_j, x_k = b x_l, x_m = c x_n} in Σ x^6 − 6ψ ∏ x = 0: contained iff a⁶ = b⁶ = c⁶ = −1 and
    # ψ·a·b·c = 0 (the restriction is (a⁶+1)x⁶ + (b⁶+1)y⁶ + (c⁶+1)z⁶ − 6ψabc·x²y²z²): impossible for ψ ≠ 0
    return {
        "nothing": "no plane of monomial type lies on a Dwork member with ψ ≠ 0 (the restriction keeps the term "
        "−6ψabc·x²y²z²); no other cycle class is searched"
    }


LIT_LIFT = (
    "lift form: smooth proper base change (ℓ ≠ p) and the comparison with Betti cohomology of the lift; the "
    "invariant form of the irreducible hypergeometric group is unique up to scalar (Beukers–Heckman 1989, "
    "Thm 4.3), normalized by the vanishing cycle δ² = 2 at the conifold point; d(A) ≡ d(V)·det N because a "
    "rational number that is a square at every ℓ ≠ p is a square (SpinorTate.pos_of_local_squares); grounded "
    "by the experiment d(A) ≡ 2p·P_W(−1) (ε = −1), 6p·P_W(1) (ε = +1) at all 399 generic members (Wall–Milnor)"
)


def _bh(ctx: dict[str, Any]) -> dict[str, Any]:
    from gaimua.discover import liftform as LF  # noqa: PLC0415

    if "bh_lift" not in ctx:
        ctx["bh_lift"] = LF.bh_data()
    return ctx["bh_lift"]


def _ch_lift_disc(leaf: Leaf, ctx: dict[str, Any]) -> dict[str, Any]:
    from gaimua.discover import liftform as LF  # noqa: PLC0415

    d = LF.dA_class(ctx["row"], _bh(ctx))
    ctx["lift_dA"] = d
    if not d["ok"]:
        return {"nothing": "no invariant form on W"}
    return {"decided": d["dA"] > 0, "reason": LIT_LIFT + f"; d(A) ≡ {d['dA']}", "status": "Lit"}


def _ch_lift(leaf: Leaf, ctx: dict[str, Any]) -> dict[str, Any]:
    from gaimua.discover import liftform as LF  # noqa: PLC0415

    l = int(leaf.id.split("_")[1])
    bh = _bh(ctx)
    d = LF.dA_class(ctx["row"], bh)
    beh = LF.splits(d["E_W_disc"], l)
    k = LF.kappa(ctx["row"], bh, l)
    ctx.setdefault("lift", {})[l] = {"behaviour": beh, **k}
    if beh == "split":
        return {
            "decided": k["kappa"],
            "reason": LIT_LIFT + f"; ℓ = {l} splits in E_W = ℚ(√{d['E_W_disc']}), so the "
            "norm class η_ℓ is 1 (LiftForm.hilbert_split) and ε_ℓ(A) = κ_ℓ",
            "status": "Lit",
        }
    n = next(x for x in range(2, max(l, 3) + 5) if (l == 2 and x % 2) or (l > 2 and pow(x, (l - 1) // 2, l) == l - 1))
    cert: dict[str, Any] = {
        "kind": f"ε_ℓ(A) = κ_ℓ·η_ℓ with κ_ℓ = {k['kappa']}; η_ℓ = (μ_ℓ, {d['E_W_disc']})_ℓ, the norm "
        f"class of the hermitian form on W; ℓ is {beh} in E_W, and the local scales μ = 1 "
        f"and μ = {n if beh == 'ramified' else l} give opposite η_ℓ "
        "(LiftForm.hilbert_ramified for ramified ℓ)",
        "l": l,
        "behaviour": beh,
        "kappa": k["kappa"],
    }
    if beh == "ramified" and l not in ctx["group_primes"]:
        cm = LF.constrained(ctx["row"], bh, l)
        cert["lattice_models_with_lift_constraints"] = {"constrained": cm["constrained"], "values": cm["values"]}
        if cm["certificate"]:
            cert["model_plus"] = {k2: cm["certificate"]["plus"][k2] for k2 in ("diag", "lambda", "glue")}
            cert["model_minus"] = {k2: cm["certificate"]["minus"][k2] for k2 in ("diag", "lambda", "glue")}
            cert["all_models"] = [
                {k2: x[k2] for k2 in ("diag", "lambda", "glue", "eps_l_A")}
                for x in LM.models(ctx["row"], l)["kept"]
                if x["dA_class"] == list(LI.sq_class(d["dA"], l))
            ]
    return {"residual": cert}


# ---- inputs of the propagation move (domain side): decided quantity on generic members and block features


def generic_disc_sign(row: dict[str, Any]) -> F | None:
    """Sign of d(A) at a member whose Tate part is one line: +1, by the rank-one law (RankOneTate.rank_one_tate,
    E-conditional: the line is positive). Undefined elsewhere."""
    if row.get("ok") and row.get("m") == 1:
        return F(1)
    return None


def _w_poly_at(row: dict[str, Any], u: int) -> F:
    P = [F(x) for x in row["non_tate"]]
    return sum(c * F(u) ** i for i, c in enumerate(P))  # pyright: ignore[reportReturnType]


def block_features() -> dict[str, dict[str, Any]]:
    """Computable features of a member, with their kind: block invariants of the non-Tate block W (the complement
    of the Tate part) and plain fields."""
    from gaimua.discover import liftform as LF  # noqa: PLC0415

    def det_w(r: dict[str, Any]) -> F | None:
        d = LF.det_N(r)
        return F(d["class"]) if d["class"] else None

    def sgn(f: Any) -> Any:
        return lambda r: None if (x := f(r)) is None or x == 0 else F(1 if x > 0 else -1)

    raw = {
        "det(form on W)": (det_w, "block-invariant:disc:complement"),
        "P_W(1)": (lambda r: _w_poly_at(r, 1), "field"),
        "P_W(-1)": (lambda r: _w_poly_at(r, -1), "field"),
        "1-t": (lambda r: F(1 - r["t"]), "field"),
        "p": (lambda r: F(r["p"]), "field"),
    }
    out: dict[str, dict[str, Any]] = {}
    for k, (f, kind) in raw.items():
        out[k] = {"f": f, "kind": kind}
        out[f"sign {k}"] = {"f": sgn(f), "kind": kind}
    return out


# ---- typed atoms for M3 synthesis (data atoms and bridge atoms of this domain)


def synthesis_atoms(alpha: list[tuple[int, int]] | None = None) -> list[Any]:
    """Typed atoms of the hypergeometric domain. Data atoms compute (forms, polynomials, Newton data); bridge atoms
    carry one published or kernel fact. M3 composes them; it is not told which composition decides which leaf."""
    from gaimua.discover import liftform as LF  # noqa: PLC0415
    from gaimua.discover import meta as ME  # noqa: PLC0415

    def form_V(fam: Any) -> Any:
        return LF.bh_data(alpha)

    def form_W(row: dict[str, Any]) -> Any:
        return LF.invariant_forms(LF.w_companion(row))[0]

    def sq_det_V(bh: Any) -> int:
        return LF.sqf(bh["dV"])

    def sq_det_W(N: Any) -> int:
        from gaimua.discover import latmodels as LMm  # noqa: PLC0415

        return LF.sqf(LMm._det(N))

    def orth(dv: int, dw: int) -> int:
        return LF.sqf(F(dv * dw))

    def sign(x: int) -> int:
        return 1 if x > 0 else -1

    def pw1(row: dict[str, Any]) -> int:
        return LF.sqf(_w_poly_at(row, 1))

    def newton(row: dict[str, Any]) -> Any:
        return OG.hodge_newton_touch(row)

    def eps_p(hn: Any) -> int | None:
        return -1 if hn["hn_decomposition"] else None

    def trace(row: dict[str, Any]) -> int:
        return int(row["H_p"])

    return [
        ME.Atom("form-V", ("family",), "Form(V)", form_V, "Beukers–Heckman 1989 Thm 4.3 + base change (data)", "Lit"),
        ME.Atom("form-W", ("member",), "Form(W)", form_W, "invariant forms of the isometry on W (linear algebra)", "E"),
        ME.Atom("disc-V", ("Form(V)",), "Sq(d V)", sq_det_V, "determinant (data)", "E"),
        ME.Atom("disc-W", ("Form(W)",), "Sq(d W)", sq_det_W, "determinant (data)", "E"),
        ME.Atom(
            "orth-split",
            ("Sq(d V)", "Sq(d W)"),
            "Sq(d A)",
            orth,
            "V = A ⊥ W at every ℓ ≠ p, so d(V) = d(A)·d(W) at every ℓ; a rational number that is a square at all "
            "large ℓ is a square (SpinorTate.pos_of_local_squares)",
            "Lit",
        ),
        ME.Atom("sign-A", ("Sq(d A)",), "Sign(d A)", sign, "sign of a square class representative", "E"),
        ME.Atom("sqclass-PW1", ("member",), "Sq(P_W(1))", pw1, "value of the W polynomial at 1 (data)", "E"),
        ME.Atom("sign-PW1", ("Sq(P_W(1))",), "Sign(P_W(1))", sign, "sign", "E"),
        ME.Atom("newton", ("member",), "Newton", newton, "Newton polygon (data)", "E"),
        ME.Atom("ogus", ("Newton",), "eps_p", eps_p, LIT_OGUS, "Lit"),
        ME.Atom("trace", ("member",), "Trace", trace, "trace of Frobenius (data)", "E"),
    ]


def synth_channel(program: list[str], atoms: list[Any], goal: str, leaf_kind: str, cid: str) -> Channel:
    from gaimua.discover import meta as ME  # noqa: PLC0415

    bridges = [a.bridge for a in atoms if a.id in program]

    def run(leaf: Any, ctx: dict[str, Any]) -> dict[str, Any]:
        vals = ME.execute(program, atoms, {"member": ctx["row"], "family": "family"})
        v = vals[goal]
        ctx.setdefault("synth", {})[cid] = v
        return {
            "decided": v > 0,
            "reason": "M3-synthesized program "
            + " → ".join(program)
            + "; bridges: "
            + "; ".join(b for b in bridges if b),
            "status": "Lit",
        }

    return Channel(cid, lambda lf, c: lf.kind == leaf_kind, run, 0.9, "M3")


def register_all() -> None:
    register(Channel("crystal-ogus", lambda lf, c: lf.kind == "eps@p", _ch_crystal, 1.0, "wallchannels"))
    register(Channel("lattice-split", lambda lf, c: lf.kind == "eps@rest", _ch_split, 0.5, "wallchannels"))
    register(Channel("lattice-models", lambda lf, c: lf.kind == "eps@res", _ch_models, 2.0, "wallchannels"))
    register(Channel("free-at-G", lambda lf, c: lf.kind == "eps@G", _ch_free, 1.5, "wallchannels"))
    register(Channel("cycles-monomial", lambda lf, c: lf.id == "cond:C-TATE-HGM", _ch_cycles, 3.0, "wallchannels"))
    register(Channel("lift-disc", lambda lf, c: lf.kind == "condition:disc", _ch_lift_disc, 1.0, "liftform"))
    register(Channel("lift-form", lambda lf, c: lf.kind in ("eps@G", "eps@res"), _ch_lift, 1.2, "liftform"))


def experiment_forms(n: int = 300, seed: int = 16) -> list[dict[str, Any]]:
    """Random rational diagonal ternary forms with every local Hasse invariant: ∞ and the primes dividing 2·∏aᵢ."""
    rng = Random(seed)
    out = []
    for _ in range(n):
        f = tuple(rng.choice([-1, 1]) * rng.randint(1, 60) for _ in range(3))
        places = {2} | set().union(*[set(LM.LI_primes(x)) for x in f])
        s = {f"eps_{q}": LI.hasse(f, q) for q in sorted(places)}
        inf = 1
        for i in range(3):
            for j in range(i + 1, 3):
                inf *= -1 if (f[i] < 0 and f[j] < 0) else 1
        s["eps_inf"] = inf
        out.append(s)
    return out


__all__ = [
    "LIT_OGUS",
    "LIT_SPLIT",
    "block_features",
    "context",
    "generic_disc_sign",
    "experiment_forms",
    "places_split",
    "register_all",
    "wall_knowledge",
]
