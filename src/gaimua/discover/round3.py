"""The runs of the rediscovery ladder, round 3 (M4-8; `work/m4/ladder-round3.json`, preregistered before any run).

Each function runs one rung, demonstration or campaign of the frozen manifest and returns its record; every judgment is
the kernel's, and every creative step is credited to the layer that made it (D50).

* `run_r2` — the twist of a Kummer class (`gaimua.discover.adjoin`) on every pair and control.
* `run_r7` — the stalk invariants of the declared language on certified non-separated pairs.
* `run_r8` — K4S-C1: C1 mining of the kernel's counts for a closed form (`gaimua.discover.recurrence`), the closed
  form and the sign rule as scoped conjectures with falsifiers, the reduction of the sign rule to the closed form, the
  engine's local attack on both, and the emergence trigger on a stagnant attack.
* `run_c1` — the exterior-product conjecture on a family of products, falsified world by world (`checkB` with the
  promoted operator alone).
* `run_c4` — the existence conjecture of the abelian surface: its language gap, the forged class, its resolution.
* `run_k3` — point counts over `F_(p^k)` and the laws read from them.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass, field
from fractions import Fraction
from typing import Any, cast

from gaimua.attack.search import Attempt
from gaimua.discover import conjecture as cj
from gaimua.discover import corr, forge, invent, promote, recurrence
from gaimua.discover.adjoin import run_twist
from gaimua.discover.aha import AhaLedger
from gaimua.trace import implements

Call = Callable[[str, dict[str, Any]], dict[str, Any]]
Attack = Callable[[str], Attempt]


def _value(rep: dict[str, Any]) -> dict[str, Any]:
    return cast(dict[str, Any], cast(dict[str, Any], rep.get("outcome") or {}).get("value") or {})


def _jsonable(v: object) -> object:
    """Integer keys of a mining trace as strings (JSON objects have string keys)."""
    if isinstance(v, dict):
        return {str(k): _jsonable(x) for k, x in cast(dict[object, object], v).items()}
    return v


# ------------------------------------------------------------------------------------------------------------- R-2


@implements("GM-TGD-006")
def run_r2(call: Call, aha: AhaLedger, rung: dict[str, Any]) -> dict[str, Any]:
    """R-2 on every pair (a twist expected) and every control (no obstruction, the gate refuses)."""
    pairs = [run_twist(call, aha, f"R-2/{p}/{d}", p, d) for p, d in rung["pairs"]]
    controls = [run_twist(call, aha, f"R-2/control/{p}/{d}", p, d) for p, d in rung["controls"]]
    ok = all(r.outcome == "Success" for r in pairs) and all(r.outcome == "split" for r in controls)
    return {
        "rung": "R-2",
        "pairs": [{"p": r.p, "d": r.d, "outcome": r.outcome, "steps": r.steps, "aha": r.aha} for r in pairs],
        "controls": [{"p": r.p, "d": r.d, "outcome": r.outcome, "steps": r.steps} for r in controls],
        "success": ok,
    }


# ------------------------------------------------------------------------------------------------------------- R-8

RESIDUE_WEIGHT = "(fun a : ZMod q => if a ≠ 0 ∧ IsSquare a then (1 : ℂ) else 0)"
SIGN_STATEMENT = (
    "∀ (c : ℤ), 1 ≤ c → ∀ (f : ℕ → ℤ), f 0 = 2 → f 1 = -1 → (∀ k, f (k + 2) = -f (k + 1) + c * f k) → "
    "∀ k, 0 < (-1) ^ k * f k"
)
CLOSED_STATEMENT = (
    "∀ (q : ℕ) [Fact q.Prime], q % 4 = 1 → ∀ (f : ℕ → ℤ), f 0 = 2 → f 1 = -1 → "
    "(∀ k, f (k + 2) = -f (k + 1) + (((q - 1) / 4 : ℕ) : ℤ) * f k) → ∀ k : ℕ, "
    f"GaiMua.Campaigns.K4S.R (q := q) {RESIDUE_WEIGHT} k = ((((q - 1) / 2 : ℕ) : ℂ)) ^ 2 * ((f k : ℤ) : ℂ)"
)


@dataclass(slots=True)
class R8Run:
    """The record of R-8."""

    family: dict[int, tuple[int, list[int]]] = field(default_factory=dict[int, tuple[int, list[int]]])
    mining: dict[str, Any] = field(default_factory=dict[str, Any])
    conjectures: list[cj.Conjecture] = field(default_factory=list[cj.Conjecture])
    attacks: list[dict[str, Any]] = field(default_factory=list[dict[str, Any]])
    trigger: dict[str, Any] = field(default_factory=dict[str, Any])
    order: list[str] = field(default_factory=list[str])


def counts(call: Call, q: int, ns: list[int]) -> tuple[int, list[int]]:
    """`(|A|, [R(q, n) for n])` with `R = q N − |A|^n`, `N` the kernel's count on the quadratic residues."""
    size, seq = 0, list[int]()
    for n in ns:
        v = _value(call("judge", {"judgment": "path_count", "q": q, "n": n, "set": "residues"}))
        size = int(v["set_size"])
        seq.append(q * int(v["zeros"]) - size**n)
    return size, seq


@implements("GM-TGD-009")
def run_r8(call: Call, rung: dict[str, Any], attack: Attack, book: cj.ConjectureLedger) -> R8Run:
    """R-8: mine, propose, falsify, reduce, attack; stop at the emergence trigger when the attack stagnates."""
    run = R8Run()
    ns = [1, *rung["n"]]
    for q in rung["primes"]:
        run.family[q] = counts(call, q, ns)
    cf, trace = recurrence.closed_form(run.family, ns[0])
    run.mining = {"trace": {k: _jsonable(v) for k, v in trace.items()}}
    if cf is None:
        return run
    run.mining["closed_form"] = cf.statement()
    closed = cj.Conjecture(
        "C-R8-closed",
        "closed-form",
        cf.statement(),
        {"q": "primes q = 1 (mod 4)", "n": "n >= 1", "A": "the quadratic residues of F_q"},
        "judge path_count on primes and lengths outside the mined range",
        ["C1 mining of the kernel's counts"],
        "generalize-from-receipts",
    )
    fq, fn = rung["falsify"]["primes"], [1, *rung["falsify"]["n"]]
    for q in fq:
        size, seq = counts(call, q, fn)
        for n, r in zip(fn, seq, strict=True):
            pred = cf.value(q, size, n)
            closed.evidence.append({"q": q, "n": n, "R": r, "predicted": str(pred)})
            if Fraction(r) != pred:
                closed.outcomes.append("replayed-refutation")
                break
            closed.outcomes.append("no-refutation-within-bound")
            closed.lemmas.append({"statement": f"R({q}, {n}) = {r}", "judgment": "path_count"})
    cj.judge_standing(call, closed)  # the standing is the kernel's (cjg_outcomes)
    sign = cj.Conjecture(
        "K4S-C1",
        "sign-rule",
        "for a prime q = 1 (mod 4) and A the quadratic residues of F_q, R has the sign (-1)^(n+1) for every n >= 2",
        {"q": "primes q = 1 (mod 4)", "n": "n >= 2"},
        "a prime q = 1 (mod 4) and n >= 2 with R = 0 or sign(R) != (-1)^(n+1)",
        ["K4-S ledger (status C)"],
        parents=[],
    )
    for e in closed.evidence:
        if e["n"] >= 2:
            ok = (e["R"] > 0) == (e["n"] % 2 == 1) and e["R"] != 0
            sign.outcomes.append("no-refutation-within-bound" if ok else "replayed-refutation")
    cj.judge_standing(call, sign)
    sign.children.append(closed.id)
    closed.parents.append(sign.id)
    sign.reductions.append(
        {
            "claim": "K4S-C1 <= C-R8-closed and the positivity of (-1)^k u(k) for the recurrence with c = (q-1)/4 >= 1",
            "lean": SIGN_STATEMENT,
            "status": "proposed",
        }
    )
    run.conjectures = [sign, closed]
    stagnant = 0
    for name, stmt in (("reduction", SIGN_STATEMENT), ("closed form", CLOSED_STATEMENT)):
        att = attack(stmt)
        run.attacks.append(
            {
                "target": name,
                "statement": stmt,
                "outcome": att.outcome,
                "expansions": att.expansions,
                "kernel_calls": att.kernel_calls,
                "proof": att.proof,
            }
        )
        if att.outcome == "Success":
            (sign if name == "reduction" else closed).lemmas.append({"statement": stmt, "proof": att.proof})
        else:
            stagnant += 1
    rounds = [
        {
            "generation_exhausted": False,
            "stand_ins_exhausted": False,
            "certified_obstruction": False,
            "reward_improved": a["outcome"] == "Success",
        }
        for a in run.attacks
    ]
    trig = call("judge", {"judgment": "aha_trigger", "k": 2, "rounds": rounds})
    run.trigger = cast(dict[str, Any], trig.get("outcome") or {})
    keys = [
        promote.ValueKey(
            c.id,
            c.standing == "live",
            [{"implication": lem["statement"], "outcome": "Success"} for lem in c.lemmas if "proof" in lem],
            relevance=0,
            unity=len({e["q"] for e in closed.evidence}),
            depth=sum(1 for o in c.outcomes if o == "no-refutation-within-bound"),
            novelty=0,
            length=len(c.statement),
        )
        for c in run.conjectures
    ]
    run.order = promote.order(call, keys)
    for c in run.conjectures:
        book.record(c)
    return run


# ------------------------------------------------------------------------------------------------------------- R-7

FINITE_BOUND = 31


@implements("GM-TGD-004")
def run_r7(call: Call, rung: dict[str, Any]) -> dict[str, Any]:
    """R-7: for each space, a certified non-separated pair, then every invariant of the declared language.

    The finite places are tested together by the kernel's `refinement_useless` (no prime up to the bound separates
    the pair by its discriminant class or its Hasse invariant); the real place by the negative index modulo 2, 4, 8
    (`real_invariant`). Every separating invariant is reported with its values, and every failing one with the pair
    on which it agrees.
    """
    out: list[dict[str, Any]] = []
    for sp in rung["spaces"]:
        entries, rank = tuple(sp["entries"]), int(sp["rank"])
        primes = cj.places(entries)
        v = _value(call("judge", {"judgment": "determines", "entries": list(entries), "rank": rank, "primes": primes}))
        rec: dict[str, Any] = {"entries": list(entries), "rank": rank, "primes": primes, "class": v.get("class")}
        if v.get("class") != "local-invariant-obstruction":
            out.append(rec)
            continue
        f, g = v["form"], v["other"]
        rec["pair"] = [f, g]
        fin = _value(
            call(
                "judge",
                {"judgment": "refinement_useless", "form": f, "other": g, "primes": primes, "bound": FINITE_BOUND},
            )
        )
        rec["finite_places"] = {
            "bound": FINITE_BOUND,
            "class": fin.get("class"),
            "separating_primes": fin.get("separating_primes", []),
        }
        rec["real_place"] = [
            {"modulus": m, **_value(call("judge", {"judgment": "real_invariant", "form": f, "other": g, "modulus": m}))}
            for m in (2, 4, 8)
        ]
        rec["separating"] = [f"negative index mod {r['modulus']}" for r in rec["real_place"] if r.get("separates")]
        if fin.get("class") == "refinable":
            rec["separating"] += [f"local data at {q}" for q in fin.get("separating_primes", [])]
        out.append(rec)
    found = sorted({s for r in out for s in r.get("separating", [])})
    return {"rung": "R-7", "spaces": out, "separating_invariants": found, "outcome": "reported as found"}


# ------------------------------------------------------------------------------------------------------------- K3

FIELD_LIMIT = 2401


def poly_algebra(p: int, mod: list[int]) -> dict[str, Any]:
    """`F_p[x]/(m)` by structure constants on `1, x, …, x^{k-1}`.

    `mod` is `m = x^k + c_{k-1} x^{k-1} + … + c_0`, given as `[c_0, …, c_{k-1}]`.
    """
    k = len(mod)

    def reduce(c: list[int]) -> list[int]:
        c = c[:] + [0] * max(0, 2 * k - 1 - len(c))
        for d in range(len(c) - 1, k - 1, -1):
            if c[d]:
                for j in range(k):
                    c[d - k + j] = (c[d - k + j] - c[d] * mod[j]) % p
                c[d] = 0
        return [x % p for x in c[:k]]

    table = [[reduce([0] * (i + j) + [1]) for j in range(k)] for i in range(k)]
    return {"p": p, "dimension": k, "structure_constants": table, "unit": [1] + [0] * (k - 1)}


def _divides(p: int, d: list[int], m: list[int]) -> bool:
    """Whether the monic `d` divides the monic `m` over `F_p` (coefficients from the constant term)."""
    r = m[:]
    while len(r) >= len(d):
        c = r[-1] % p
        if c:
            for j in range(len(d)):
                r[len(r) - len(d) + j] = (r[len(r) - len(d) + j] - c * d[j]) % p
        r.pop()
    return all(x % p == 0 for x in r)


def maybe_irreducible(p: int, mod: list[int]) -> bool:
    """The engine's filter: no monic factor of degree at most `k/2` (a proposal; the kernel's `isField` decides)."""
    m = [*mod, 1]
    k = len(mod)
    for d in range(1, k // 2 + 1):
        for n in range(p**d):
            if _divides(p, [(n // p**j) % p for j in range(d)] + [1], m):
                return False
    return True


def field_of(call: Call, p: int, k: int) -> dict[str, Any] | None:
    """A field `F_p[x]/(m)` the kernel accepts, the engine proposing monic `m` of degree `k` in order."""
    if k == 1:
        return {"p": p, "dimension": 1, "structure_constants": [[[1]]], "unit": [1]}
    for n in range(p**k):
        mod = [(n // p**j) % p for j in range(k)]
        if not maybe_irreducible(p, mod):
            continue
        alg = poly_algebra(p, mod)
        out = cast(dict[str, Any], call("judge", {"judgment": "curve_count", "algebra": alg, "a": [0] * k,
                                                   "b": [0] * k}).get("outcome") or {})  # fmt: skip
        if out.get("tag") == "Success":
            return alg
    return None


@implements("GM-TGD-009")
def run_k3(call: Call, campaign: dict[str, Any], book: cj.ConjectureLedger) -> dict[str, Any]:
    """K3: the kernel's counts over `F_(p^k)`, the laws the engine reads from them, and their falsifiers.

    The counts are of `y^2 = x^3 + a x + b`; the engine mines `s_k = p^k + 1 - N_k` for a recurrence, and states the
    Hasse bound `s_1^2 <= 4 p`, each as a conjecture with a falsifier.
    """
    primes = [3, 5, 7, 11, 13]
    ks = list(campaign["k"])
    fields: dict[tuple[int, int], dict[str, Any] | None] = {}
    for p in primes:
        for k in ks:
            fields[(p, k)] = field_of(call, p, k) if p**k <= FIELD_LIMIT else None
    curves: list[dict[str, Any]] = []
    for p in primes:
        for a in range(p):
            for b in range(p):
                if (4 * a**3 + 27 * b**2) % p == 0:
                    continue
                s: dict[int, int] = {}
                for k in ks:
                    alg = fields[(p, k)]
                    if alg is None:
                        continue
                    n = alg["dimension"]
                    out = _value(call("judge", {"judgment": "curve_count", "algebra": alg, "a": [a] + [0] * (n - 1),
                                                "b": [b] + [0] * (n - 1)}))  # fmt: skip
                    s[k] = p**k + 1 - int(out["points"])
                curves.append({"p": p, "a": a, "b": b, "s": s})
    # C1: does s_k satisfy s_(k+1) = s_1 s_k - p s_(k-1) (s_0 = 2) on every curve with k up to its counted range?
    holds, checked = 0, 0
    fails: list[dict[str, int]] = []
    for c in curves:
        s = {0: 2, **c["s"]}
        for k in sorted(s):
            if k >= 2 and k - 1 in s and k - 2 in s:
                checked += 1
                if s[k] == s[1] * s[k - 1] - c["p"] * s[k - 2]:
                    holds += 1
                else:
                    fails.append({"p": c["p"], "a": c["a"], "b": c["b"], "k": k})
    rec = cj.Conjecture(
        "K3-zeta",
        "closed-form",
        "s_(k+1) = s_1 s_k - p s_(k-1), s_0 = 2: the counts over F_(p^k) are determined by the count over F_p "
        "(the zeta function is rational of degree 2)",
        {"curves": "y^2 = x^3 + a x + b, p in 3..13", "k": "the counted range"},
        "judge curve_count over F_(p^k) for k beyond the mined range",
        ["C1 mining of the kernel's counts"],
    )
    rec.outcomes += ["no-refutation-within-bound"] * holds + ["replayed-refutation"] * (1 if fails else 0)
    rec.evidence.append({"checked": checked, "holds": holds, "failures": fails[:5]})
    cj.judge_standing(call, rec)
    hasse = cj.Conjecture(
        "K3-hasse",
        "inequality",
        "s_1^2 <= 4 p for every curve (the Hasse bound)",
        {"curves": "y^2 = x^3 + a x + b, p in 3..13"},
        "a curve with s_1^2 > 4 p",
        ["C1 mining of the kernel's counts"],
    )
    viol = [c for c in curves if c["s"].get(1, 0) ** 2 > 4 * c["p"]]
    hasse.outcomes += ["replayed-refutation"] if viol else ["no-refutation-within-bound"] * len(curves)
    cj.judge_standing(call, hasse)
    for c in (rec, hasse):
        book.record(c)
    return {
        "campaign": "K3",
        "fields": {f"{p}^{k}": (v is not None) for (p, k), v in fields.items()},
        "curves": len(curves),
        "counts": curves,
        "zeta": {"checked": checked, "holds": holds, "failures": fails[:5], "standing": rec.standing},
        "hasse": {"violations": len(viol), "standing": hasse.standing},
        "status": "rediscovery of known theorems (Hasse 1936, Weil 1949); external status Q",
    }


# ------------------------------------------------------------------------------------------------- C-1 and C-4


def world(name: str) -> corr.WTerm:
    """`P2xP1`, `C1xC1`, … as a world term."""
    parts = name.split("x")
    terms = [corr.proj(int(p[1:])) if p[0] == "P" else corr.curve(int(p[1:])) for p in parts]
    t = terms[-1]
    for u in reversed(terms[:-1]):
        t = corr.prod(u, t)
    return t


def c1_outcome(campaign_outcome: str) -> str:
    """The falsifier outcome of a world for C-1: Lambda reached, or unknown.

    A search that ended without reaching Lambda is not a refutation; a refutation would need a certified gap against
    the operators' terms.
    """
    return "no-refutation-within-bound" if campaign_outcome == "B" else "unknown"


@implements("GM-TGD-009")
def run_c1(
    call: Call, demo: dict[str, Any], books: corr.Books, ops: list[invent.Operator], book: cj.ConjectureLedger
) -> dict[str, Any]:
    """C-1: on every world of the family, the search with the promoted operators alone (no language) reaches Lambda."""
    c = cj.Conjecture(
        "C-1",
        "generalization",
        "on every product of projective spaces and curves of the family, Lambda lies in the span of the terms of "
        "the promoted operators: " + ", ".join(corr.show(o.template) for o in ops),
        {"worlds": demo["falsify"]},
        "checkB with the promoted operators as the only source",
        ["the receipts of R-3", "the operator registry"],
        "generalize-from-receipts",
    )
    rows: list[dict[str, Any]] = []
    for name in demo["falsify"]:
        camp = corr.run_b(world(name), call, corr.Books(books.ledger, books.aha, f"C-1/{name}"),
                          [o.source(2) for o in ops])  # fmt: skip
        rows.append({"world": name, "outcome": camp.outcome, "rounds": len(camp.rounds), "gap": camp.gap})
        c.evidence.append({"world": name, "class": "B" if camp.outcome == "B" else camp.outcome})
        # only a reached Lambda counts for the conjecture; an exhausted pool or a bound is unknown, never a refutation
        c.outcomes.append(c1_outcome(camp.outcome))
        if camp.outcome == "B":
            c.lemmas.append({"statement": f"checkB on {name} with the promoted operators", "judgment": "corr_span"})
    cj.judge_standing(call, c)
    book.record(c)
    return {"demo": "C-1", "conjecture": c.statement, "worlds": rows, "standing": c.standing}


@implements("GM-TGD-009")
def run_c4(call: Call, books: corr.Books, book: cj.ConjectureLedger) -> dict[str, Any]:
    """C-4: the language gap of A2 read as an existence conjecture, resolved by the forge (and compared with R-6)."""
    fr = forge.run_b_forged(corr.abelian(2), call, books, cups=2)
    c = cj.Conjecture(
        "C-4",
        "existence",
        "on the abelian surface A2, the language extended by one pullback of a declared class along a morphism "
        "A x A -> A reaches Lambda",
        {"world": "A2", "language": "diagonal, pullbacks of declared classes, cup products up to 2 cups"},
        "the forge's candidates, each judged by corr_world and checkB",
        ["the certified language gap of A2"],
    )
    c.evidence.append({"gap": fr.base.gap, "base": fr.base.outcome, "chosen": fr.chosen, "admitted": fr.admitted})
    ok = fr.extended is not None and fr.extended.outcome == "B"
    c.outcomes.append("no-refutation-within-bound" if ok else "unknown")
    if ok:
        c.lemmas.append(
            {"statement": f"checkB on {fr.chosen}", "proof": "the kernel's corr_span", "judgment": "corr_span"}
        )
    cj.judge_standing(call, c)
    book.record(c)
    return {
        "demo": "C-4",
        "conjecture": c.statement,
        "gap": fr.base.gap,
        "chosen": fr.chosen,
        "admitted": fr.admitted,
        "resolved": ok,
        "invented": fr.invented,
        "comparison": "Lieberman (1968): Lambda on an abelian variety is algebraic through the Fourier transform, "
        "whose ingredient here is the pullback of theta along the group law (R-6)",
        "standing": c.standing,
    }
