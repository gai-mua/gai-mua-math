"""The method calculus in the discovery loop: skeleton instances as local tasks, role gaps, substitute search (M4-4).

A **skeleton task** is an instance of a proved skeleton (`GaiMua.Method.Skeleton`) in a world: one Lean proposition
per role, the target statement, and the assembly that turns the role certificates into a proof of the target through
the skeleton's soundness theorem (`Skeleton.apply`). The loop:

1. **plan** — ring R1 gives the plan of the skeleton in the world with the registry as it is (`method.gap`); a role
   without a registered stand-in is a certified **role gap** (`GaiMua.Method.gap_iff`), recorded in the ledger;
2. **substitute search** — the gate authorizes `substituteSearch` on the gap (`gaimua.discover.trigger.Gate`); the
   candidates are the stand-ins of the same skeleton and role registered in *other* worlds. A stand-in is carried to
   the target world by a transport recipe: it is instantiated by the engine (ring R2), the extra condition that makes
   the transport sound is a local task proved by the engine's own local attack (Topos-MoE experts), and the transport
   of the role — a universal statement, not geometric — passes the gate of L8 only with that condition proved
   (`gaimua.discover.logic.transport`). When no stand-in transports, the role is attacked directly as a local task;
3. **gluing** — the role certificates are assembled through the skeleton's soundness theorem, and the kernel's
   `check` of the target decides;
4. **record** — every removed role gap is an Aha event (`generated`), its source the world the stand-in came from.

The portfolio (E7) keeps every target with at least two live routes; their gaps are typed and the shares are judged
by ring R1 (`judge method_portfolio`).

The recipe implemented here is the Gram transport of the positivity skeleton: a stand-in certified by
`GaiMua.Method.Instances.cs_form_nonneg` (the form is a sum of squares `Σ (r fᵢ + s gᵢ)²` over ℝ) is carried to an
integer instance `⟨α, β, γ⟩` by vectors with `Σ fᵢ² = α`, `2 Σ fᵢ gᵢ = β`, `Σ gᵢ² = γ`, found over ℚ when the
completed squares have rational square roots, and by the condition that the integer form is the restriction of the
real one. This is the finite shadow of Weil's use of Castelnuovo–Severi in the curve case.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass, field
from fractions import Fraction
from math import isqrt
from typing import Any, cast

from gaimua.attack.obstruction import CertifiedObstruction, ObstructionLedger, certify_gap
from gaimua.attack.search import Budget
from gaimua.attack.tasks import LocalTask
from gaimua.discover import logic
from gaimua.discover.aha import Aha, AhaLedger
from gaimua.discover.promote import Entry, Registry
from gaimua.discover.tower import Tools, routed
from gaimua.discover.trigger import Gate
from gaimua.method.portfolio import INGREDIENT, OBJECT, Gap, Route, allocate, to_wire
from gaimua.trace import implements

Call = Callable[[str, dict[str, Any]], dict[str, Any]]
M = "GaiMua.Method"
HEARTBEATS = 1600000


@dataclass(frozen=True, slots=True)
class SkeletonTask:
    """An instance of a skeleton in a world, with its role statements, its target and its assembly."""

    skeleton: str
    world: str
    instance: str
    roles: dict[str, str]
    target: str
    assembly: str  # the proof of the target, with `{role}` placeholders for the role certificates
    coefficients: tuple[int, int, int] = (0, 0, 0)  # (α, β, γ) of a positivity instance, computed by the engine


def weil_curve_F5() -> SkeletonTask:
    """Weil's bound for `y² = x³ + x` over 𝔽₅ by the positivity skeleton (the registry's `curve-over-F5`)."""
    q, n = 5, count_points(5, 1, 0)
    inst = f"{M}.Conditional.weilInst"
    return SkeletonTask(
        "positivity.binary-form",
        "curve-over-F5",
        inst,
        {"positive-form": f"{M}.Positivity.c0 {inst}", "measured-quantity": f"{M}.Positivity.c1 {inst}"},
        f"(5 + 1 - ({M}.Conditional.pointCount : ℤ)) ^ 2 ≤ 4 * (1 * 5) * 1",
        "by\n  have h0 : {positive-form}\n  have h1 : {measured-quantity}\n"
        f"  exact {M}.Positivity.sound {inst} ({M}.certified2.2 ⟨h0, h1⟩)",
        (1 * q, q + 1 - n, 1),
    )


def count_points(p: int, a: int, b: int) -> int:
    """`#E(𝔽_p)` for `y² = x³ + a x + b`, with the point at infinity (the engine's mirror; the kernel decides)."""
    return 1 + sum(1 for x in range(p) for y in range(p) if (y * y - (x**3 + a * x + b)) % p == 0)


def _rsqrt(x: Fraction) -> Fraction | None:
    if x < 0:
        return None
    a, b = isqrt(x.numerator), isqrt(x.denominator)
    return Fraction(a, b) if a * a == x.numerator and b * b == x.denominator else None


def gram_vectors(alpha: int, beta: int, gamma: int) -> tuple[list[Fraction], list[Fraction]] | None:
    """`f, g ∈ ℚ²` with `Σ f² = α`, `2 Σ f g = β`, `Σ g² = γ`, by completing the square, or None."""
    for a, c, swap in ((alpha, gamma, False), (gamma, alpha, True)):
        if a <= 0:
            continue
        ra, rd = _rsqrt(Fraction(a)), _rsqrt(Fraction(c) - Fraction(beta * beta, 4 * a))
        if ra is None or rd is None:
            continue
        u, v = [ra, Fraction(0)], [Fraction(beta, 2) / ra, rd]
        return (v, u) if swap else (u, v)
    return None


def _real(x: Fraction) -> str:
    return f"({x.numerator} : ℝ)" if x.denominator == 1 else f"(({x.numerator} : ℝ) / {x.denominator})"


@dataclass(slots=True)
class SkeletonRun:
    """The record of one skeleton task."""

    task: str
    world: str
    steps: list[dict[str, Any]] = field(default_factory=list[dict[str, Any]])
    proofs: dict[str, str] = field(default_factory=dict[str, str])
    outcome: str = "Unknown"
    proof: str = ""
    aha: list[dict[str, Any]] = field(default_factory=list[dict[str, Any]])


@dataclass(frozen=True, slots=True)
class SkelTools:
    """The kernel, the local-attack tools (experts), the registry, the ledgers and the run name."""

    tools: Tools
    registry: dict[str, Any]
    ledger: ObstructionLedger
    aha: AhaLedger
    run: str
    budget: Budget = field(default_factory=Budget)
    promoted: Registry | None = None  # the gated registry of stand-ins and remedies (M4-6), when kept


def stand_ins(registry: dict[str, Any], skeleton: str, role: str, world: str) -> list[dict[str, Any]]:
    """The registered stand-ins of `role` of `skeleton` in worlds other than `world`."""
    entries = cast(list[dict[str, Any]], registry.get("entries") or [])
    return [
        e
        for e in entries
        if (e.get("skeleton"), e.get("role")) == (skeleton, role)
        and e.get("world") != world
        and e.get("kind") != "literature"
    ]


def gram_transport(task: SkeletonTask, role: str, entry: dict[str, Any], st: SkelTools, run: SkeletonRun) -> str | None:
    """Carry a Gram stand-in to the task's instance; the role certificate, or None."""
    if not str(entry.get("certificate", "")).startswith(f"{M}.Instances.cs_form_nonneg"):
        return None
    vecs = gram_vectors(*task.coefficients)
    if vecs is None:
        run.steps.append({"step": "transport", "from": entry["world"], "outcome": "no rational Gram vectors"})
        return None
    f, g = vecs
    fv = "![" + ", ".join(_real(x) for x in f) + "]"
    gv = "![" + ", ".join(_real(x) for x in g) + "]"
    real_form = f"{M}.Positivity.form ({M}.Instances.csInst {fv} {gv})"
    cond = f"∀ r s : ℤ, (({M}.Positivity.form {task.instance} r s : ℤ) : ℝ) = {real_form} (r : ℝ) (s : ℝ)"
    lt = LocalTask(
        task.world,
        f"transport of {role} from {entry['world']}",
        cond,
        intro=("intro r s", f"simp only [{M}.Positivity.form, {task.instance}, {M}.Instances.csInst]"),
        budget=st.budget,
        source=f"substitute {entry['stand_in'] if 'stand_in' in entry else entry.get('standIn', '')}",
    )
    att, expert = routed(lt, st.tools)
    run.steps.append(
        {
            "step": "transport-condition",
            "from": entry["world"],
            "outcome": att.outcome,
            "expert": expert,
            "proof": att.proof,
            "statement": cond,
            "goal_sha256": lt.goal_sha256,
        }
    )
    if att.outcome != "Success":
        return None
    role_form = logic.implies(logic.atom(0), logic.atom(1))  # ∀ (r, s) in the span, 0 ≤ Q(r, s): not geometric
    moved = logic.transport(st.tools.call, role_form, (cond, att.proof))
    run.steps.append({"step": "L8-transport", "geometric": moved.geometric, "condition_sha256": lt.goal_sha256})
    return (
        "by\n  intro r s\n"
        f"  have h := {M}.Instances.cs_form_nonneg {fv} {gv} (r : ℝ) (s : ℝ)\n"
        f"  have e := (show {cond} from {_inline(att.proof)}) r s\n"
        "  rw [← e] at h\n  exact_mod_cast h"
    )


def _inline(proof: str) -> str:
    lines = proof.split("\n")
    return "(" + "\n      ".join(lines) + ")"


def plan_request(
    task: SkeletonTask, call: Call, run: SkeletonRun, without: tuple[tuple[str, str], ...]
) -> dict[str, Any]:
    """The `method.gap` request of an unconditional target.

    A literature stand-in would leave the conclusion conditional (E10), so it is set aside with the entries `without`
    removes.
    """
    first = call("method.gap", {"skeleton": task.skeleton, "world": task.world})
    v0 = cast(dict[str, Any], cast(dict[str, Any], first.get("outcome") or {}).get("value") or {})
    plan0 = cast(list[dict[str, Any]], v0.get("plan") or [])
    lit = [
        (task.world, str(p["role"]))
        for p in plan0
        if cast(dict[str, Any], p.get("entry") or {}).get("kind") == "literature"
    ]
    aside = list(dict.fromkeys([*without, *lit]))
    if lit:
        run.steps.append({"step": "literature-set-aside", "roles": [r for _, r in lit]})
    return {"skeleton": task.skeleton, "world": task.world, "without": [{"world": w, "role": r} for w, r in aside]}


def fill_role(task: SkeletonTask, role: str, stmt: str, st: SkelTools, run: SkeletonRun) -> tuple[str | None, str]:
    """A certificate for a role gap: a stand-in of another world carried over, else a direct local attack."""
    for e in stand_ins(st.registry, task.skeleton, role, task.world):
        proof = gram_transport(task, role, e, st, run)
        if proof is not None:
            return proof, str(e["world"])
    lt = LocalTask(task.world, f"role {role}", stmt, budget=st.budget, source="direct construction")
    att, expert = routed(lt, st.tools)
    run.steps.append({"step": "direct", "role": role, "outcome": att.outcome, "expert": expert})
    if att.outcome == "Success":
        return att.proof, f"direct ({expert})"
    return None, ""


@implements("GM-TGD-006")
def run_skeleton(task: SkeletonTask, st: SkelTools, without: tuple[tuple[str, str], ...] = ()) -> SkeletonRun:
    """Plan, substitute search, gluing and the kernel's check of one skeleton task."""
    call = st.tools.call
    gate = Gate(call)
    run = SkeletonRun(task.target, task.world)
    req = plan_request(task, call, run, without)
    rep = call("method.gap", req)
    val = cast(dict[str, Any], cast(dict[str, Any], rep.get("outcome") or {}).get("value") or {})
    gaps = [str(g["role"]) for g in cast(list[dict[str, Any]], val.get("gaps") or [])]
    plan = {str(p["role"]): p for p in cast(list[dict[str, Any]], val.get("plan") or []) if "role" in p}
    run.steps.append({"step": "plan", "complete": val.get("complete"), "gaps": gaps})
    ob = certify_gap(req, rep)
    removed: list[tuple[CertifiedObstruction, str, str]] = []
    for role, stmt in task.roles.items():
        if role not in gaps:
            entry = plan.get(role) or {}
            cert = str(cast(dict[str, Any], entry.get("entry") or {}).get("certificate") or "rfl")
            run.proofs[role] = cert if cert.startswith("by") or " " not in cert else f"({cert})"
            continue
        if not isinstance(ob, CertifiedObstruction):
            run.outcome = "undetermined"
            return run
        auth = gate.authorize(ob, "substituteSearch")
        run.steps.append({"step": "gap", "role": role, "action": auth.action, "theorem": auth.theorem})
        reused = promoted_stand_in(st, task, role)
        if reused is not None:
            run.proofs[role] = reused[0]
            run.steps.append({"step": "remedy", "role": role, "stand_in": reused[1]})
            continue
        proof, source = fill_role(task, role, stmt, st, run)
        if proof is None:
            run.outcome = f"role gap {role} not removed"
            return run
        run.proofs[role] = proof
        removed.append((ob, role, source))
    if ob is not None:
        st.ledger.admit(ob)
    body = task.assembly
    for role, pr in run.proofs.items():
        cert = _inline(pr) if pr.startswith("by") else pr
        body = body.replace("{" + role + "}", f"{task.roles[role]} := {cert}")
    run.proof = body
    chk = call("check", {"statement": task.target, "proof": body, "heartbeats": HEARTBEATS})
    out = cast(dict[str, Any], chk.get("outcome") or {})
    ov = cast(dict[str, Any], out.get("value") or {})
    run.steps.append({"step": "glue", "kernel": out.get("tag"), "axioms": ov.get("axioms")})
    run.outcome = "Success" if out.get("tag") == "Success" else "glue refused"
    if run.outcome == "Success":
        verdict = {"tag": "Success", "judgment": "check", "statement_sha256": ov.get("statement_sha256")}
        for i, (o, role, source) in enumerate(removed):
            a = Aha(
                "generated",
                f"{st.run}/{role}" if len(removed) > 1 else st.run,  # one event per role removed from the gap
                i,
                o.digest,
                "role-gap",
                "substituteSearch",
                f"{role} from {source}",
                f"{M}.Skeleton.apply; {M}.gap_iff",
                verdict,
                source,
                attribution="strategy",
                claimed=("N1",),
                evidence={"term": run.proofs[role], "removed_obstruction": o.digest},
            )
            st.aha.admit(a)
            run.aha.append({"type": a.type, "role": role, "source": source})
            promote_stand_in(st, task, run, (o, role, source))
    return run


def _role_key(task: SkeletonTask, role: str) -> str:
    return f"{task.skeleton}/{role}/{task.world}"


def promoted_stand_in(st: SkelTools, task: SkeletonTask, role: str) -> tuple[str, str] | None:
    """The certificate and identifier of the active promoted stand-in for this role in this world, or None."""
    if st.promoted is None:
        return None
    active = st.promoted.active("stand-in", _role_key(task, role))
    if not active:
        return None
    e = cast(dict[str, Any], active[-1]["entry"])
    return str(e["certificate"]), str(active[-1]["event"]["promote"])


@implements("GM-TGD-008")
def promote_stand_in(
    st: SkelTools, task: SkeletonTask, run: SkeletonRun, removed: tuple[CertifiedObstruction, str, str]
) -> None:
    """Judge the stand-in that removed a role gap, and its remedy, at the promotion gate (when the registry is kept).

    The stand-in's obligation is the kernel's check of the target through the skeleton (it passed); its novelty claim
    is N1 (a term and the certified role gap it removed). The remedy records (role gap, context) → the stand-in.
    """
    if st.promoted is None:
        return
    ob, role, source = removed
    sid = f"stand-in:{task.skeleton}:{role}:{task.world}:{ob.digest[:12]}"
    worlds = [task.world]
    stand_in = Entry(
        id=sid,
        kind="stand-in",
        role=_role_key(task, role),
        obligation="Success",
        admitted=True,
        worlds=worlds,
        claimed=["N1"],
        evidence={"term": run.proofs[role], "removed_obstruction": ob.digest},
        cost=len(run.steps),
        payload={
            "skeleton": task.skeleton,
            "role": role,
            "world": task.world,
            "source": source,
            "certificate": run.proofs[role],
            "target": task.target,
        },
    )
    d = st.promoted.promote(stand_in)
    run.steps.append({"step": "promote-stand-in", "id": sid, "admitted": d.admitted, "refusal": d.refusal})
    if not d.admitted:
        return
    remedy = Entry(
        id=f"remedy:{ob.digest[:12]}:{role}",
        kind="remedy",
        role=f"role-gap/{task.skeleton}/{role}",
        obligation="Success",
        admitted=True,
        worlds=worlds,
        claimed=[],
        evidence={},
        cost=len(run.steps),
        parents=[sid],
        payload={
            "obstruction": "role-gap",
            "context": {"skeleton": task.skeleton, "world": task.world, "role": role},
            "action": "substituteSearch",
            "resolved_by": sid,
            "source": source,
        },
    )
    r = st.promoted.promote(remedy)
    run.steps.append({"step": "promote-remedy", "id": remedy.id, "admitted": r.admitted, "refusal": r.refusal})
    for step in run.steps:
        if step["step"] == "transport-condition" and step["outcome"] == "Success":
            lemma = Entry(
                id=f"lemma:{step['goal_sha256'][:12]}",
                kind="lemma",
                role=f"lemma/{step['goal_sha256']}",
                obligation="Success",  # checked by the kernel inside the glued target
                admitted=True,
                worlds=worlds,
                claimed=[],
                evidence={},
                cost=len(run.steps),
                parents=[sid],
                payload={"statement": step["statement"], "proof": step["proof"], "world": task.world},
            )
            m = st.promoted.promote(lemma)
            run.steps.append({"step": "promote-lemma", "id": lemma.id, "admitted": m.admitted, "refusal": m.refusal})


@implements("GM-MCL-017")
def portfolio(
    call: Call, problem: str, world: str, skeletons: list[str], floor: Fraction = Fraction(1, 5)
) -> dict[str, Any]:
    """The routes of a target, their typed gaps (`method.gap`), the proposed shares, and ring R1's verdict.

    A gap is typed as a missing object of the paradigm when its role admits a literature stand-in (the object lives
    in a theory the world does not carry), and as a missing proof ingredient otherwise.
    """
    routes: list[Route] = []
    for sk in skeletons:
        rep = call("method.gap", {"skeleton": sk, "world": world})
        v = cast(dict[str, Any], cast(dict[str, Any], rep.get("outcome") or {}).get("value") or {})
        kinds = [
            Gap(str(g["role"]), OBJECT if "literature" in g.get("kinds", []) else INGREDIENT)
            for g in cast(list[dict[str, Any]], v.get("gaps") or [])
        ]
        routes.append(Route(sk, world, kinds))
    allocate(routes, floor)
    wire = to_wire(problem, routes, floor)
    verdict = call("judge", {"judgment": "method_portfolio", **wire})
    return {"routes": wire["routes"], "verdict": cast(dict[str, Any], verdict.get("outcome") or {})}
