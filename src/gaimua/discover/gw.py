"""The B search at high dimension, on graded sparse worlds (M5-K, K3/K4; D54; `work/m5/KERNEL-WORLDS.md` §1B).

Ring R1's judgments are `gw_world`, `gw_span`, `gw_gap` (`GaiMua.Discover.GW`): the world is built by the kernel from
its term (`proj`, `curve`, `prod`, `abelian g` for `g ≤ 5`, or given by sparse data), and **B in degree `i`** — the
form of Charles–Markman — is judged on the columns of `H^{2d−i}` only. This module is ring R2: it builds the same
world (the mirror, with the kernel's bit-mask basis of the abelian worlds), solves the linear algebra exactly on the
block, and proposes coefficients or dual vectors that the kernel checks (`bdeg_sound`, `bdeg_gap_sound`).
"""

from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction
from typing import Any, cast

from gaimua.attack.obstruction import CertifiedObstruction, certify
from gaimua.discover import corr
from gaimua.discover.corr import Books, Call, Sparse, Term, World, WTerm

F = Fraction


def _wsign(m: int, s: int, t: int) -> int:
    inv = sum(1 for x in range(m) if s >> x & 1 for y in range(x) if t >> y & 1)
    return -1 if inv % 2 else 1


def world_abelian_bits(g: int) -> World:
    """The mirror of `GW.abelian g`: `Λ• ℚ^{2g}` with the bit-mask basis."""
    m = 2 * g
    n = 2**m
    top = n - 1
    mult: list[list[dict[int, Fraction]]] = [[{} for _ in range(n)] for _ in range(n)]
    for s in range(n):
        for t in range(n):
            if s & t == 0:
                mult[s][t] = {s | t: F(_wsign(m, s, t))}
    deg = [bin(s).count("1") for s in range(n)]
    w = World(n, deg, mult, {0: F(1)}, top, [], {}, [], [1], WTerm("abelian", g))
    theta = {(1 << i) | (1 << (g + i)): F(1) for i in range(g)}
    powers = [{0: F(1)}]
    for _ in range(g):
        powers.append(corr._cup1(w, powers[-1], theta))
    w.classes = powers
    w.diag = {(top ^ j, j): F(1) / _wsign(m, j, top ^ j) for j in range(n)}
    return w


def build(t: WTerm) -> World:
    """The mirror of `gwOf`: as `corr.build`, except the abelian worlds (bit-mask basis)."""
    if t.op == "abelian":
        return world_abelian_bits(t.arg)
    if t.op == "extend":
        return build_ext(t)
    if t.op == "prod":
        if t.left is None or t.right is None:
            raise ValueError("a product has two factors")
        p = corr.world_product(build(t.left), build(t.right))
        p.term = t
        return p
    return corr.build(t)


def wire(t: WTerm) -> dict[str, Any]:
    """The world term in the kernel's form; a given world in the sparse form of `gwOf`."""
    if t.op == "given":
        from gaimua.discover import given  # noqa: PLC0415

        w = given.REGISTRY[t.morph]
        rj = corr.ratj
        return {
            "op": "given",
            "deg": w.deg,
            "top": w.top,
            "unit_index": 0,
            "smult": [[i * w.n + j, k, rj(v)] for i in range(w.n) for j in range(w.n) for k, v in w.mult[i][j].items()],
            "sclasses": [[[i, rj(v)] for i, v in c.items()] for c in w.classes],
            "sdiag": [[i, j, rj(v)] for (i, j), v in w.diag.items()],
            "sfdiags": [[[i, j, rj(v)] for (i, j), v in g.items()] for g in w.fdiags],
        }
    if t.op == "prod":
        if t.left is None or t.right is None:
            raise ValueError("a product has two factors")
        return {"op": "prod", "left": wire(t.left), "right": wire(t.right)}
    if t.op == "extend":
        if t.left is None:
            raise ValueError("an extension extends a world")
        return {
            "op": "extend",
            "world": wire(t.left),
            "construction": {"op": "pull", "morphism": t.morph, "class": t.arg},
        }
    return t.wire()


def block(w: World, a: Sparse, cs: list[int]) -> dict[int, Fraction]:
    """The columns `cs` of an operator, flattened as the kernel's `blk`: index `pos(k) · n + j`."""
    pos = {k: p for p, k in enumerate(cs)}
    return {pos[k] * w.n + j: v for (j, k), v in a.items() if k in pos and v != 0}


def _project_out(u: dict[int, Fraction], basis: list[dict[int, Fraction]]) -> dict[int, Fraction]:
    for b in basis:
        num = sum((u.get(k, F(0)) * y for k, y in b.items()), F(0))
        if num != 0:
            f = num / sum((y * y for y in b.values()), F(0))
            for k, y in b.items():
                z = u.get(k, F(0)) - f * y
                if z == 0:
                    u.pop(k, None)
                else:
                    u[k] = z
    return u


def orthobasis(vectors: list[dict[int, Fraction]]) -> list[dict[int, Fraction]]:
    """An orthogonal basis of the span (exact Gram–Schmidt over ℚ)."""
    basis: list[dict[int, Fraction]] = []
    for v in vectors:
        r = _project_out(dict(v), basis)
        if r:
            basis.append(r)
    return basis


def solve_in_span(vectors: list[dict[int, Fraction]], target: dict[int, Fraction]) -> list[Fraction] | None:
    """Coefficients `c` with `Σ cᵢ vᵢ = target`, or None (exact elimination on sparse vectors)."""
    rows: list[tuple[int, dict[int, Fraction], dict[int, Fraction]]] = []
    for idx, v in enumerate(vectors):
        r, comb = dict(v), {idx: F(1)}
        for p, rv, rc in rows:
            x = r.get(p, F(0))
            if x != 0:
                f = x / rv[p]
                for k, y in rv.items():
                    z = r.get(k, F(0)) - f * y
                    if z == 0:
                        r.pop(k, None)
                    else:
                        r[k] = z
                for k, y in rc.items():
                    comb[k] = comb.get(k, F(0)) - f * y
        if r:
            rows.append((min(r), r, comb))
    t, coef = dict(target), {}
    for p, rv, rc in rows:
        x = t.get(p, F(0))
        if x != 0:
            f = x / rv[p]
            for k, y in rv.items():
                z = t.get(k, F(0)) - f * y
                if z == 0:
                    t.pop(k, None)
                else:
                    t[k] = z
            for k, y in rc.items():
                coef[k] = coef.get(k, F(0)) + f * y
    if t:
        return None
    return [coef.get(k, F(0)) for k in range(len(vectors))]


def dotv(a: dict[int, Fraction], u: dict[int, Fraction]) -> Fraction:
    return sum((x * u.get(k, F(0)) for k, x in a.items()), F(0))


def kernel_language(w: World, cups: int) -> list[Term]:
    """The class terms of the kernel's `ktermsUpTo m f cups` (each level: the previous one and all cups of two of its
    terms), one per value: the gap judgment `gw_gap` tests the dual vector against exactly this language."""
    level: list[tuple[Term, Sparse]] = []
    seen: set[Any] = set()
    for t in corr.atoms(w):
        v = corr.eval_k(w, t)
        key = corr.value_key(v)
        if key not in seen:
            seen.add(key)
            level.append((t, v))
    for _ in range(cups):
        nxt = list(level)
        for a, va in level:
            for b, vb in level:
                v = corr.cup2(w, va, vb)
                key = corr.value_key(v)
                if v and key not in seen:
                    seen.add(key)
                    nxt.append((corr.cup(a, b), v))
        level = nxt
    return [t for t, _ in level]


@dataclass(slots=True)
class GCampaign:
    """A campaign for B in degree `i` on a graded sparse world."""

    world: str
    degree: int
    n: int = 0
    block: int = 0
    outcome: str = ""
    rounds: list[dict[str, Any]] = field(default_factory=list[dict[str, Any]])
    combination: list[str] = field(default_factory=list[str])
    gap: str = ""
    gap_dual: dict[int, Fraction] = field(default_factory=dict[int, Fraction])
    kernel_calls: int = 0
    final_reply: dict[str, Any] = field(default_factory=dict[str, Any])


def run_bdeg(
    t: WTerm, i: int, call: Call, books: Books, cups: int = 1, beam: int = 4, max_rounds: int = 40
) -> GCampaign:
    """B in degree `i` on the graded sparse world of `t`: rounds of kernel-checked span judgments on the block."""
    w = build(t)
    camp = GCampaign(str(t), i, w.n)
    calls = 0

    def kcall(m: str, p: dict[str, Any]) -> dict[str, Any]:
        nonlocal calls
        calls += 1
        return call(m, p)

    wt = wire(t)
    rep = kcall("judge", {"judgment": "gw_world", "world": wt})
    v = cast(dict[str, Any], cast(dict[str, Any], rep.get("outcome") or {}).get("value") or {})
    if not v.get("admitted") or int(v.get("n", -1)) != w.n or [int(x) for x in v.get("deg", [])] != w.deg:
        camp.outcome = "mirror-mismatch"
        return camp
    d = w.dim
    cs = [e for e in range(w.n) if w.deg[e] == 2 * d - i]
    camp.block = len(cs) * w.n
    target_op = corr.lambda_target(w)
    tblock = block(w, target_op, cs)
    lt = corr.lefschetz(w)
    css = set(cs)
    base: dict[str, Any] = {
        "world": wt,
        "lefschetz": corr.wire(lt),
        "dim": d,
        "degree": i,
        "target": [[a, b, corr.ratj(x)] for (a, b), x in target_op.items() if b in css],
    }

    def dense_dual(u: dict[int, Fraction]) -> list[list[int]]:
        return [corr.ratj(u.get(k, F(0))) for k in range(camp.block)]

    pool: list[tuple[Term, dict[int, Fraction]]] = []
    seen: set[Any] = set()
    for k_term in kernel_language(w, cups):
        term = corr.act(k_term)
        b = block(w, corr.eval_c(w, term), cs)
        key = tuple(sorted(b.items()))
        if b and key not in seen:
            seen.add(key)
            pool.append((term, b))
    gens: list[Term] = [corr.act(corr.DIAG)]
    gblocks = [block(w, corr.eval_c(w, gens[0]), cs)]
    camp.outcome = "rounds exhausted"
    for _ in range(max_rounds):
        coeffs = solve_in_span(gblocks, tblock)
        if coeffs is not None:
            req = {
                **base,
                "judgment": "gw_span",
                "terms": [corr.wire(g) for g in gens],
                "coefficients": [corr.ratj(c) for c in coeffs],
            }
            rep = kcall("judge", req)
            out = cast(dict[str, Any], rep.get("outcome") or {})
            val = cast(dict[str, Any], out.get("value") or {})
            camp.rounds.append({"generators": len(gens), "verdict": str(val.get("class") or out.get("code"))})
            if out.get("tag") == "Success" and val.get("b"):
                camp.outcome = "B"
                camp.combination = [f"{c} · {corr.show(g)}" for g, c in zip(gens, coeffs, strict=True) if c != 0]
                camp.final_reply = {
                    "tag": "Success",
                    "judgment": "gw_span",
                    "degree": i,
                    "kernel_consistency_hash": str(rep.get("kernel_consistency_hash") or ""),
                }
            else:
                camp.outcome = "rejected"
            break
        u = _project_out(dict(tblock), orthobasis(gblocks))
        req = {**base, "judgment": "gw_span", "terms": [corr.wire(g) for g in gens], "dual": dense_dual(u)}
        rep = kcall("judge", req)
        ob = certify(req, rep)
        camp.rounds.append({"generators": len(gens), "verdict": "span-obstruction" if ob else "uncertified"})
        if not isinstance(ob, CertifiedObstruction):
            camp.outcome = "undetermined"
            break
        books.ledger.admit(ob)
        live = [(abs(dotv(b, u)), corr.size(tm), k) for k, (tm, b) in enumerate(pool) if dotv(b, u) != 0]
        if not live:
            greq = {
                **base,
                "judgment": "gw_gap",
                "classes": len(w.classes),
                "factors": len(w.fdiags),
                "cups": cups,
                "compose": False,
                "dual": dense_dual(u),
            }
            gob = certify(greq, kcall("judge", greq))
            if isinstance(gob, CertifiedObstruction):
                books.ledger.admit(gob)
                camp.outcome = "language-gap"
                camp.gap = gob.digest
                camp.gap_dual = u
            else:
                camp.outcome = "pool-exhausted"
                camp.gap_dual = u  # the local dual vector, not certified by the kernel (P4.5)
            break
        live.sort(key=lambda s: (s[1], -s[0], s[2]))
        take = {s[2] for s in live[:beam]}
        for k in sorted(take):
            gens.append(pool[k][0])
            gblocks.append(pool[k][1])
        pool = [p for k, p in enumerate(pool) if k not in take]
    camp.kernel_calls = calls
    return camp


# ---------------------------------------------------------------------------------------------- the forge at high dimension

MORPHISMS = ("add", "sub")


def pull_bits(w: World, sigma: Fraction, c: dict[int, Fraction]) -> Sparse:
    """The mirror of `GWorld.pullAlong`: `μ*` of a class of an abelian world with the bit-mask basis."""
    acc: Sparse = {}
    for s, x in c.items():
        img: Sparse = {(0, 0): F(1)}
        for b in range(s.bit_length()):
            if s >> b & 1:
                e = 1 << b
                img = corr.cup2(w, img, {(e, 0): F(1), (0, e): sigma})
        for key, v in img.items():
            z = acc.get(key, F(0)) + x * v
            if z == 0:
                acc.pop(key, None)
            else:
                acc[key] = z
    return acc


def build_ext(t: WTerm) -> World:
    """The mirror of `extendPull` on top of `build`."""
    if t.op != "extend":
        return build(t)
    if t.left is None:
        raise ValueError("an extension extends a world")
    base = build_ext(t.left)
    sigma = F(1) if t.morph == "add" else F(-1)
    new = pull_bits(base, sigma, base.classes[t.arg])
    return World(
        base.n, base.deg, base.mult, base.unit, base.top, base.classes, base.diag, [*base.fdiags, new], base.ample, t
    )


@dataclass(slots=True)
class GForge:
    """B in degree `i`; on a certified language gap, the forge's extension and the campaign on the extended world."""

    base: GCampaign
    scores: dict[str, int] = field(default_factory=dict[str, int])
    chosen: str = ""
    admitted: bool = False
    extended: GCampaign | None = None
    invented: dict[str, Any] = field(default_factory=dict[str, Any])
    deeper: GForge | None = None


def forge_bdeg(
    t: WTerm, i: int, call: Call, books: Books, cups: int = 1, depth: int = 1, base: GCampaign | None = None
) -> GForge:
    """The forge at high dimension: candidates are pullbacks of declared classes along the group law and the
    difference; each is scored by the terms of the extended language (up to `cups`) that use the new class and pair
    nonzero with the gap's dual vector on the block; the best is admitted by the kernel and the search resumes."""
    from gaimua.discover import novelty  # noqa: PLC0415
    from gaimua.discover.aha import Aha  # noqa: PLC0415

    base = base or run_bdeg(t, i, call, books, cups=cups)
    run = GForge(base)
    if base.outcome != "language-gap" or not base.gap_dual or t.genus is None:
        return run
    w0 = build(t)
    d = w0.dim
    cs = [e for e in range(w0.n) if w0.deg[e] == 2 * d - i]
    u = base.gap_dual
    cands = [corr.extend(t, mu, k) for mu in MORPHISMS for k in range(len(w0.classes))]
    for c in cands:
        we = build_ext(c)
        new = corr.fdiag(len(we.fdiags) - 1)
        n_hit = 0
        for term in corr.class_terms(we, cups):
            if forge_uses(term, new) and dotv(block(we, corr.eval_c(we, corr.act(term)), cs), u) != 0:
                n_hit += 1
        run.scores[str(c)] = n_hit
    best = max(cands, key=lambda c: (run.scores[str(c)], -c.arg, c.morph == "add"), default=None)
    if best is None or run.scores[str(best)] == 0:
        return run
    run.chosen = str(best)
    rep = call("judge", {"judgment": "gw_world", "world": wire(best)})
    v = cast(dict[str, Any], cast(dict[str, Any], rep.get("outcome") or {}).get("value") or {})
    run.admitted = bool(v.get("admitted"))
    if not run.admitted:
        return run
    ext = run_bdeg(best, i, call, Books(books.ledger, books.aha, f"{books.run}/forged"), cups=cups)
    run.extended = ext
    if ext.outcome == "language-gap" and depth > 1:
        # the extended language has its own certified gap: forge again (the recursion of the forge, D49)
        run.deeper = forge_bdeg(
            best, i, call, Books(books.ledger, books.aha, f"{books.run}/forged"), cups, depth - 1, ext
        )
        return run
    if ext.outcome == "B" and any("Δ" + str(len(build_ext(best).fdiags) - 1) in c for c in ext.combination):
        nov = novelty.assess(
            ["N3", "N5"],
            {
                "language_gap": base.gap,
                "acceptance": ext.final_reply,
                "raise_kind": "categorical",
                "descent_compatible": True,
                "obstructions_removed": 1,
                "nonzero": True,
            },
            dimension="method",
        )
        a = Aha(
            "invented",
            books.run,
            len(base.rounds) - 1,
            base.gap,
            "language-gap",
            "forgeDefinition",
            "; ".join(ext.combination),
            "GaiMua.Discover.GW.bdeg_gap_sound; GaiMua.Discover.GW.bdeg_sound",
            ext.final_reply,
            f"forge: {best.morph}* of class {best.arg}",
            {
                **nov.record(),
                "language_bound": cups,
                "gap": base.gap,
                "degree": i,
                "construction": {"morphism": best.morph, "class": best.arg},
                "world": str(best),
            },
            attribution="GMLS",
            layer=1,
            gap_certificate=base.gap,
            claimed=("N3", "N5"),
            evidence={
                "language_gap": base.gap,
                "acceptance": ext.final_reply.get("tag") == "Success",
                "raise_kind": "categorical",
                "descent_compatible": True,
            },
        )
        rec = books.aha.admit(a)
        run.invented = {"event": rec.event_id, "levels": nov.kept, "lowered": nov.lowered}
    return run


def forge_uses(term: Term, atom: Term) -> bool:
    """Whether `atom` occurs in `term`."""
    return term == atom or any(isinstance(c, tuple) and forge_uses(cast(Term, c), atom) for c in term[1:])


# ---------------------------------------------------------------------------------------------- worlds created from data


@dataclass(slots=True)
class GivenForge:
    """B in degree `i` on a world created from data; on a certified gap, a Mumford–Tate invariant class chosen by the
    gap's dual vector is declared (a quotient theory: a subtopos), and the search resumes there."""

    base: GCampaign
    invariants: int = 0
    scores: list[str] = field(default_factory=list[str])
    declared: dict[str, str] = field(default_factory=dict[str, str])
    extended: GCampaign | None = None
    invented: dict[str, Any] = field(default_factory=dict[str, Any])
    uncertified: int = 0


def forge_given(
    fw: Any, i: int, call: Call, books: Books, cups: int = 2, uncertified_steps: bool = False
) -> GivenForge:
    """`fw` is a `given.Fujiki` world (registered); the search and the forge run on graded sparse judgments.

    With `uncertified_steps` (P4.5, the language at scale), an intermediate step whose gap the kernel cannot certify
    (the language bound of `gw_gap`) continues with the local dual vector of the target block; the base gap and the
    final B are still kernel judgments, and the record counts the uncertified steps."""
    from gaimua.discover import given, novelty  # noqa: PLC0415
    from gaimua.discover.aha import Aha  # noqa: PLC0415

    w = fw.world
    base = run_bdeg(w.term, i, call, books, cups=cups)
    run = GivenForge(base)
    if base.outcome != "language-gap" or not base.gap_dual:
        return run
    d = w.dim
    cs = [e for e in range(w.n) if w.deg[e] == 2 * d - i]
    inv = given.mt_invariants(fw) if i == 2 else given.hodge_invariants(fw, i)
    run.invariants = len(inv)
    u = base.gap_dual
    cur_w = w
    declared: list[Sparse] = []
    ext: GCampaign | None = None
    ext_w = w
    # declare invariant classes one at a time, each chosen by the dual vector of the current certified gap
    for step in range(len(inv)):
        scored = [(dotv(block(cur_w, corr.act_of(cur_w, g), cs), u), g) for g in inv if g not in declared]
        if step == 0:
            run.scores = [str(sc) for sc, _ in scored]
        live = [g for sc, g in scored if sc != 0]
        if not live:
            break
        theta = live[0]
        declared.append(theta)
        ext_w = given.with_class_list(fw, declared, w.term.morph + f"+Θ{step + 1}")
        ext = run_bdeg(
            ext_w.term, i, call, Books(books.ledger, books.aha, f"{books.run}/declared{step + 1}"), cups=cups
        )
        if ext.outcome == "pool-exhausted" and uncertified_steps and ext.gap_dual:
            run.uncertified += 1
        elif ext.outcome != "language-gap" or not ext.gap_dual:
            break
        cur_w, u = ext_w, ext.gap_dual
    if ext is None:
        return run
    run.declared = {"count": str(len(declared))}
    run.extended = ext
    if ext.outcome == "B" and any(f"Δ{k}" in c for k in range(len(ext_w.fdiags)) for c in ext.combination):
        nov = novelty.assess(
            ["N3", "N4"],
            {
                "language_gap": base.gap,
                "acceptance": ext.final_reply,
                "raise_kind": "structure",
                "descent_compatible": True,
                "obstructions_removed": 1,
                "nonzero": True,
            },
            dimension="method",
        )
        a = Aha(
            "invented",
            books.run,
            len(base.rounds) - 1,
            base.gap,
            "language-gap",
            "forgeDefinition",
            "; ".join(ext.combination),
            "GaiMua.Discover.GW.bdeg_gap_sound; GaiMua.Discover.GW.bdeg_sound",
            ext.final_reply,
            "forge: a Mumford–Tate invariant class of H² ⊗ H² chosen by the gap's dual vector",
            {
                **nov.record(),
                "language_bound": cups,
                "gap": base.gap,
                "degree": i,
                "world": str(w.term),
                "conditional_on": "the declared class is algebraic (a quotient theory of the world)",
            },
            attribution="GMLS",
            layer=1,
            gap_certificate=base.gap,
            claimed=("N3", "N4"),
            evidence={
                "language_gap": base.gap,
                "acceptance": ext.final_reply.get("tag") == "Success",
                "raise_kind": "structure",
                "descent_compatible": True,
            },
        )
        rec = books.aha.admit(a)
        run.invented = {"event": rec.event_id, "levels": nov.kept, "lowered": nov.lowered}
    return run


# ---------------------------------------------------------------------------------------------- composition by rule (K4)


@dataclass(slots=True)
class Composite:
    """B on `X × Y` obtained by a structural rule from kernel receipts for the factors, without building `X × Y`."""

    world: str
    factors: dict[str, dict[int, str]]
    holds: bool
    rule: str = "GaiMua.Research.StandardConjectures.product_B (with lambda_product, lambda_unique)"
    receipts: dict[str, dict[int, dict[str, Any]]] = field(default_factory=dict[str, dict[int, dict[str, Any]]])


def b_all_degrees(t: WTerm, call: Call, books: Books, cups: int = 2) -> dict[int, GCampaign]:
    """B in every degree `i < dim` (forging when a gap is certified on an abelian world)."""
    w = build(t)
    out: dict[int, GCampaign] = {}
    for i in range(w.dim):
        if not any(w.deg[e] == i for e in range(w.n)):
            continue
        c = run_bdeg(t, i, call, books, cups=cups)
        if c.outcome == "language-gap" and t.genus is not None:
            fr = forge_bdeg(t, i, call, books, cups=cups, depth=3, base=c)
            last = fr
            while last.deeper is not None:
                last = last.deeper
            c = last.extended or c
        out[i] = c
    return out


def compose_product(tx: WTerm, ty: WTerm, call: Call, books: Books, cups: int = 2) -> Composite:
    """B for `X × Y` from B for `X` and `Y` in every degree (Kleiman's product stability, proved in Lean as
    `product_B`): the factors are judged by the kernel; the product's ring is never expanded, so the dimension of the
    product is not bounded by the size of its cohomology."""
    bx = b_all_degrees(tx, call, books, cups)
    by = b_all_degrees(ty, call, books, cups)
    holds = all(c.outcome == "B" for c in bx.values()) and all(c.outcome == "B" for c in by.values())
    return Composite(
        f"{tx}×{ty}",
        {str(tx): {i: c.outcome for i, c in bx.items()}, str(ty): {i: c.outcome for i, c in by.items()}},
        holds,
        receipts={
            str(tx): {i: c.final_reply for i, c in bx.items()},
            str(ty): {i: c.final_reply for i, c in by.items()},
        },
    )


# ---------------------------------------------------------------------------------------------- accounting (K7) and bridges (K5)


def reading(outcome: str) -> str:
    """What a campaign's outcome says about the world (K7): a gap is an obstruction to a method, never a counterexample."""
    return {
        "B": "theorem: B holds in the world, hence in every model of it (an existential statement)",
        "language-gap": "method obstruction: no term of the declared language reaches Λ; a model may have more algebraic "
        "classes; not a counterexample",
        "pool-exhausted": "undecided: the gap was not certified against the kernel's language",
    }.get(outcome, "undecided")


def given_invariant(fw: Any) -> tuple[Any, ...]:
    """The isometry class of a world created from `F = q^m` with declared `NS` (K5): the dimension, the signature of
    `q`, and the Gram matrix of `q` on `NS` (exact). Two worlds with the same invariant and `NS` spanning the same
    rational lattice up to isometry give the same theory; statements are transported between them."""
    from gaimua.discover.hodge_mine import inertia  # noqa: PLC0415

    q = fw.q
    sig = inertia([list(r) for r in q])
    gram = tuple(
        tuple(
            sum((a.get(i, F(0)) * q[i][j] * c.get(j, F(0)) for i in range(fw.b) for j in range(fw.b)), F(0))
            for c in fw.ns
        )
        for a in fw.ns
    )
    return (fw.world.dim, sig, gram)


def transport(receipt: dict[str, Any], source: Any, target: Any) -> dict[str, Any] | None:
    """A receipt for `source` read on `target` when the two worlds are isometric theories (K5); None otherwise."""
    if given_invariant(source) != given_invariant(target):
        return None
    return {
        **receipt,
        "transported_from": str(source.world.term),
        "transported_to": str(target.world.term),
        "bridge": "isometry of (q, NS): the same theory; a geometric statement holds in every model of both",
    }
