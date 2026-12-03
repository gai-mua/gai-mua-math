"""The T3 profile of the Rising-Sea Loop (plan v13.1, D70): the first problem profile of the general loop `rsl`.

Profile fields of an obstruction (ONF):
* `m` — correspondence multiplicity;
* `kappa` — compactness witness: `True`, `False` (certified absent) or `None` (unknown);
* `rho` — realization witness, for the geometric summit;
* `missing_e` — missing Milnor invariants, as `(n, place)`;
* descriptors that tell the operators what structure the world has: `shimura`, `selfprod`, `monodromy`,
  `abelian_type`, `k3type_rank`, `h40`, `h22`, `big_monodromy`;
* `goal_prop`, `goal_lean` — the catalogue property and its Lean goal.

`route` is the catalogue router (TNRA) with the kernel check when `KCHECK` is set. `admit` unmasks the proposed packs:
an admission is valid only when the re-route closes with a kernel receipt. The operators are G1, G5 with G8, G6
(Weyl), G9, G10, G11 and G12 of the world genome (plan v13.1 §6). Their predictors call the engine's data worlds:
`ugp`, `unitarity`, `chamber`, `satake`, `weyl`.
"""

from __future__ import annotations

import cmath
from typing import Any

from gaimua.discover.rsl import ONF, Operator, Profile

KCHECK: Any = None  # set by the ladder: (statement, proof) -> {"tag": ...}
_PACKS: list[Any] | None = None


def _group(name: str) -> set[str]:
    from gaimua.discover import seeds as SE  # noqa: PLC0415

    return set(SE.load("t3-pack-groups").get(name, []))


SHIMURA_PACKS = _group("shimura")
END_PACKS = _group("end")
KS_ALGEBRAIC = _group("ks_algebraic")


def holds(cond: list[Any], f: dict[str, Any]) -> bool:
    """A seed rule: a conjunction of (field, op, value)."""
    for key, op, val in cond:
        x: Any = f
        for k in key.split("."):
            x = x.get(k) if isinstance(x, dict) else None
        ok = {
            "is": lambda: x is val,  # noqa: B023
            "is not": lambda: x is not val,  # noqa: B023
            "in": lambda: x in val,  # noqa: B023
            "truthy": lambda: bool(x),  # noqa: B023
            "falsy": lambda: not x,  # noqa: B023
            "<=": lambda: (x or 0) <= val,  # noqa: B023
            ">=": lambda: (x or 0) >= val,  # noqa: B023
            "==": lambda: x == val,  # noqa: B023
            "contains": lambda: val in (x or ""),  # noqa: B023
        }[op]()
        if not ok:
            return False
    return True


def packs() -> list[Any]:
    global _PACKS  # noqa: PLW0603
    if _PACKS is None:
        from gaimua.discover import catalogue as C  # noqa: PLC0415

        _PACKS = [p for p in C.load() if not p.id.startswith(("macros", "refinements"))]
    return _PACKS


def route(onf: ONF, masked: set[str]) -> dict[str, Any]:
    from gaimua.discover import catalogue as C  # noqa: PLC0415
    from gaimua.discover import router as RT  # noqa: PLC0415

    pk = [p for p in packs() if p.id not in masked]
    prop, goal = onf.fields.get("goal_prop"), onf.fields.get("goal_lean")
    if not prop:
        return {"ok": False, "reason": "no catalogue property"}
    try:
        R = C.router_for(pk, {"Y": onf.world})
        if KCHECK is not None and goal:
            r = R.prove((prop, "Y"), goal, KCHECK)
            if r["ok"]:
                d = r["deriv"]
                return {
                    "ok": True,
                    "status": d.status,
                    "chain": [e.evidence for e in RT.edges_of(d)],
                    "kernel": r["kernel"].get("tag"),
                }
            return {"ok": False, "gaps": r.get("gaps", [])[:3], "tried": len(r.get("tried", []))}
        pl = R.plan((prop, "Y"), k=3)
        if pl.real:
            d = pl.real[0]
            return {"ok": True, "status": d.status, "chain": [e.evidence for e in RT.edges_of(d)], "kernel": None}
        return {"ok": False, "gaps": pl.gaps()[:3]}
    except Exception as ex:
        return {"ok": False, "error": repr(ex)[:200]}


def triage(onf: ONF) -> str:
    from gaimua.discover import seeds as SE  # noqa: PLC0415

    for rule in SE.load("t3-triage-rules"):
        if holds(rule["when"], onf.fields):
            return rule["label"]
    return "untriaged"


# ---- predictors


def _g5_predict(onf: ONF) -> dict[str, Any]:
    from gaimua.discover import chamber as CH  # noqa: PLC0415
    from gaimua.discover import unitarity as UN  # noqa: PLC0415

    un = UN.checks()
    ch = CH.series()
    ok = bool(un["all"] and ch["all"])
    return {
        "improves": {"kappa": True} if ok else {},
        "evidence": {"singlet_realization": un["all"], "chamber_series": ch["all"]},
        "proposal": {"packs": sorted(SHIMURA_PACKS), "worlds": ["Hecke–JL–Gram world (u10)"]},
    }


def _g5_calibrate(onf: ONF, pred: dict[str, Any]) -> bool:
    from gaimua.discover import satake as SA  # noqa: PLC0415

    return bool(SA.gl2_checks()["calibration"] and SA.unitary_checks()["calibration_r1_negative"])


def _g1_predict(onf: ONF) -> dict[str, Any]:
    from gaimua.discover import ugp as UG  # noqa: PLC0415

    ok = UG.toeplitz_cert()
    return {
        "improves": {"kappa": True} if ok else {},
        "evidence": {"toeplitz_gram": ok},
        "proposal": {"packs": sorted(END_PACKS), "worlds": ["End-type world (u1)"]},
    }


def _g1_calibrate(onf: ONF, pred: dict[str, Any]) -> bool:
    """Fake test: with a non-unit eigenvalue the Toeplitz matrix of power sums is not a Hermitian Gram matrix."""
    lam = [2.0 + 0j, cmath.exp(0.7j)]
    T = [[sum(x ** (j - i) if j >= i else x.conjugate() ** (i - j) for x in lam) for j in range(2)] for i in range(2)]
    gram = [[sum((x**i).conjugate() * x**j for x in lam) for j in range(2)] for i in range(2)]
    return any(abs(T[i][j] - gram[i][j]) > 1e-6 for i in range(2) for j in range(2))


def _g6_predict(onf: ONF) -> dict[str, Any]:
    from gaimua.discover import weyl as W  # noqa: PLC0415

    typ, r, hw = onf.fields["monodromy"]
    R = W.RootSystem(typ, r)
    m0 = W.multiplicities(R, R.weight(hw)).get(R.zero, 0)
    return {
        "improves": {"m": m0} if m0 <= 1 else {},
        "evidence": {"zero_weight_multiplicity": m0},
        "proposal": {"packs": ["rsl-campaigns", "tate-rank-one"], "worlds": ["Weyl world W10"]} if m0 <= 1 else None,
    }


def _onote(k: str) -> str:
    from gaimua.discover import seeds as SE  # noqa: PLC0415

    return str(SE.load("t3-operator-notes").get(k, ""))


def _g11_predict(onf: ONF) -> dict[str, Any]:
    f = onf.fields
    cert = bool(f.get("h40", 0) > 0 and f.get("h22", 0) > 0 and f.get("big_monodromy"))
    return {"improves": {}, "prune": _onote("G11") if cert else None}


def _g9_predict(onf: ONF) -> dict[str, Any]:
    return {"improves": {}, "residual": _onote("G9")}


def _g10_predict(onf: ONF) -> dict[str, Any]:
    ok = bool(onf.fields.get("abelian_type"))
    return {
        "improves": {"kappa": True} if ok else {},
        "proposal": {"packs": ["abelian-transfer", "shimura-w8-x"], "worlds": ["abelian-type transfer"]}
        if ok
        else None,
    }


def _g12_predict(onf: ONF) -> dict[str, Any]:
    fam = onf.fields.get("ks_family")
    rk = onf.fields.get("k3type_rank")
    ok = fam in KS_ALGEBRAIC
    return {
        "improves": {"rho": True} if ok else {},
        "evidence": {"k3type_rank": rk, "ks_family": fam, "j0": _onote("G12")},
        "proposal": None,
    }


def operators() -> list[Operator]:
    return [
        Operator(
            "G1",
            "product / self-product (purity)",
            lambda o: bool(o.fields.get("selfprod")),
            _g1_predict,
            _g1_calibrate,
        ),
        Operator(
            "G5+G8",
            "Hecke adjoint + compact realization (Satake unitarity)",
            lambda o: bool(o.fields.get("shimura")),
            _g5_predict,
            _g5_calibrate,
        ),
        Operator("G6", "family monodromy: Weyl world", lambda o: bool(o.fields.get("monodromy")), _g6_predict),
        Operator(
            "G10", "motivic dominance by abelian type", lambda o: bool(o.fields.get("abelian_type")), _g10_predict
        ),
        Operator("G12", "Kuga–Satake / bridge synthesis", lambda o: o.fields.get("rho") is False, _g12_predict),
        Operator(
            "G11", "obstruction certification (pruning)", lambda o: o.fields.get("kappa") is not True, _g11_predict
        ),
        Operator("G9", "correspondence-algebra enlargement", lambda o: (o.fields.get("m") or 0) >= 2, _g9_predict),
    ]


def admit(proposal: dict[str, Any], masked: set[str]) -> set[str]:
    return set(proposal.get("packs", [])) & masked if masked else set(proposal.get("packs", []))


def conjecture(onf: ONF) -> dict[str, Any]:
    from gaimua.discover import seeds as SE  # noqa: PLC0415

    for t in SE.load("t3-conjecture-templates"):
        if holds(t["when"], onf.fields):
            return {
                "template": t["template"],
                "statement": t["statement"].replace("{world}", onf.world).replace("{{", "{").replace("}}", "}"),
            }
    return {}


_DISCOVERED: list[dict[str, Any]] = []  # structure records found at step ④, kept across cycles


def language(onf: ONF, prop: dict[str, Any]) -> dict[str, Any]:
    """Step ⑤ (D72): a language primitive is invented only from structure discovered at step ④ on raw data of the
    obstruction, by anti-unification over ≥ 2 obstructions, and grounded in a kernel theorem. There is no lookup
    table. Without discovered structure no language is invented."""
    from gaimua.discover import structure as ST  # noqa: PLC0415

    data = onf.fields.get("data")
    if data is None:
        return {"operator": prop["operator"], "primitives": [], "note": "no raw data: no structure, no language"}
    rec = ST.discover(onf.world, *data)
    if all(r["name"] != rec["name"] for r in _DISCOVERED):
        _DISCOVERED.append(rec)
    prim = ST.abstract(_DISCOVERED)
    return {
        "operator": prop["operator"],
        "discovered": sorted(k for k, v in rec["fields"].items() if v is True),
        "fields": rec["fields"],
        "primitive": prim,
        "grounded_in": ST.ground(prim) if prim else [],
    }


def profile() -> Profile:
    return Profile("T3", "A4 + G2/G3 for fourfolds", route, triage, operators(), admit, conjecture, language)


def onf(world: str, prop: str, goal: str, missing: str = "positivity", distance: float = 1.0, **fields: Any) -> ONF:
    return ONF(
        world=world,
        block="middle",
        missing=missing,
        fields={"goal_prop": prop, "goal_lean": goal, **fields},
        distance=distance,
    )


G8 = "∀ x ∈ S, x ≠ 0 → 0 < q x x"


def benchmark() -> dict[str, list[ONF]]:
    from gaimua.discover import universe as U  # noqa: PLC0415
    from gaimua.discover import weyl as W  # noqa: PLC0415

    # before the Hecke enlargement the known correspondences (Lefschetz, Frobenius) act trivially on the Tate part:
    # m = dim of the Tate space of the π-part (6, 3, 2, 1 for the four fourfold types)
    tate_dim = {
        "shimura-quat4-Fp": 6,
        "shimura-htx4-Fp": 3,
        "shimura-so24-Fp": 2,
        "kottwitz-u14-Fp": 1,
        "shimura-quat-even-Fp": 6,
        "shimura-htx-all-Fp": 3,
    }
    from fractions import Fraction  # noqa: PLC0415
    from math import pi  # noqa: PLC0415

    from gaimua.discover import structure as ST  # noqa: PLC0415

    lin = lambda a, b, t: a + (b - a) * Fraction(t).limit_denominator(1000)  # noqa: E731
    lin2 = lambda a, b, t: (a[0] + (b[0] - a[0]) * t, a[1] + (b[1] - a[1]) * t)  # noqa: E731
    data = {
        "shimura-quat4-Fp": (ST.tl4_family, [Fraction(k, 10) for k in range(-19, 20, 3)], lin, 1),
        "shimura-htx4-Fp": (
            ST.htx3_family,
            [(2 * pi * a, 2 * pi * b) for a, b in ((0.2, 0.5), (0.25, 0.6), (0.3, 0.65), (0.4, 0.8), (0.1, 0.45))],
            lin2,
            1,
        ),
        "shimura-so24-Fp": (ST.so_family, [Fraction(k, 10) for k in range(-19, 20, 4)], lin, 1),
    }
    camp1 = [
        onf(w, "HTW8", G8, shimura=True, m=tate_dim[w], kappa=None, distance=0.5, data=data.get(w))
        for w in (
            "shimura-quat4-Fp",
            "shimura-htx4-Fp",
            "shimura-so24-Fp",
            "kottwitz-u14-Fp",
            "shimura-quat-even-Fp",
            "shimura-htx-all-Fp",
        )
    ]
    camp2 = [
        onf("geo-fourfold-k3t6", "", "", missing="AlgBridge", rho=False, k3type_rank=6, ks_family=None, distance=0.8)
    ]
    rows = W.classify(max_coeff=2, max_dim=2000)["rows"]
    camp3 = []
    for x in rows:
        typ, r = x["type"][0], int(x["type"][1:])
        if x["m0"] <= 1:
            camp3.append(
                onf(
                    "weyl-m01-Fp",
                    "HT2R",
                    "∀ x ∈ S, x ≠ 0 → 0 < Q x x",
                    monodromy=(typ, r, x["highest"]),
                    m=x["m0"],
                    kappa=None,
                    distance=0.6,
                )
            )
        else:
            camp3.append(
                onf(
                    f"weyl-{x['type']}-{''.join(map(str, x['highest']))}",
                    "",
                    "",
                    monodromy=(typ, r, x["highest"]),
                    m=x["m0"],
                    kappa=None,
                    distance=0.9,
                )
            )
    camp4 = []
    for f in U.enumerate_universe(6):
        rec = U.classify(f["dims"], f["deg"])
        if rec["mechanism"] != "core":
            continue
        camp4.append(
            onf(
                f"special-{f['dims']}-{f['deg']}",
                "",
                "",
                missing="positivity on special members",
                m=2,
                kappa=False,
                h40=rec["h40"],
                h22=rec["h22"],
                big_monodromy=True,
                distance=1.0,
            )
        )
    return {"I": camp1, "II": camp2, "III": camp3, "IV": camp4}


__all__ = ["KCHECK", "admit", "benchmark", "conjecture", "language", "onf", "operators", "profile", "route", "triage"]
