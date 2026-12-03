"""Topos-MoE for GAI-MUA Math 1.0 (Chapter 35; RELEASE-PLAN.md E4, D93): the proof experts routed by coverage.

The experts and their competence regions are declared in `experts.json`. Before a run every routed region is
submitted to the kernel (`competence_region`, GM-TOP-136) and every expert is realised as the open sub-topos of its
region (`expert_subtopos`, GM-TOP-137); a declaration the kernel refuses stops the run.

`prove(statement)` routes one statement:

1. **E0** (class 0): the closers. If one finishes the statement, the family is {E0} and nothing is glued.
2. **E2** (class 2): G-proof writes whole proofs, repaired and corrected against the kernel. If one is accepted,
   the family is {E2}.
3. Otherwise E2's best repair is its **sketch**: the steps that hold, and the goals still open. These goals form the
   sieve to be covered. Each goal is classified by trying (class 0 if a closer finishes it, class 1 otherwise), and
   the router selects, for every class present, the cheapest routed expert whose region contains it. The family is
   admitted only if the **sufficiency predicate** holds, that is, if every class of the sieve lies in the union of
   the selected regions (GM-TOP-142: never on scores). If E3's model is not available, class 1 is uncovered: the
   run stops with the uncovered goals, and does not pretend to cover them.
4. Each goal is solved by its expert (E0: closers; E3: the step search), and the solutions are glued into the
   sketch (L4: `have`-composition). The **kernel's check of the assembled proof** is the gluing condition: the
   proof is accepted only if the kernel accepts it.

The run's `RoutedFamily` and `ExpertGluingRecord` (GM-TOP-142/143, GM-TOP-151/153) are submitted to the kernel's
`record` judgment and returned with the kernel's verdicts. Every solved goal names its expert (D50). With one
expert and nothing to glue, the construction degenerates to the sequential pipeline (§35.9) and the gluing record
says so (`NoEdges`, not reported as agreement).

Models: on an 8 GB card E2 and E3 run one after the other (each `llama-server` is started for its phase and
stopped after it), which is the `laptop-8g` profile.
"""

from __future__ import annotations

import hashlib
import json
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from gaimua.trace import implements

EXPERTS_FILE = Path(__file__).with_name("experts.json")
GATE_CONVENTION = "first kernel receipt wins within a coverage-admitted family (§35.9: named, not a softmax gate)"
COMBINE_LINK = "have-composition into the sketch; glued by the kernel check of the assembled proof (L4)"


def _sha(s: str) -> str:
    return hashlib.sha256(s.encode("utf-8")).hexdigest()


def load_experts(path: Path = EXPERTS_FILE) -> dict[str, Any]:
    """The declarations of `experts.json`."""
    return json.loads(path.read_text(encoding="utf-8"))


def _ok(reply: dict[str, Any]) -> tuple[bool, dict[str, Any]]:
    o = reply.get("outcome") or {}
    return o.get("tag") == "Success", o


@implements("GM-MAT-003")
def accept(reply: dict[str, Any]) -> bool:
    """The one place where a proof is accepted: the kernel's `check` of the assembled proof returned Success. What the
    experts say about it, and whether they agree, is not consulted."""
    return reply.get("tag") == "Success"


@implements("GM-MAT-001")
def check_declarations(call: Any, decl: dict[str, Any]) -> list[dict[str, Any]]:
    """Every routed region through `competence_region`, every routed expert through `expert_subtopos`; the kernel's
    verdicts are returned, and a refusal raises."""
    out = []
    for e in decl["experts"]:
        if not e["routed"]:
            continue
        ok_r, o_r = _ok(call("judge", {"judgment": "competence_region", "poset": decl["poset"], "region": e["region"]}))
        ok_e, o_e = _ok(
            call(
                "judge",
                {
                    "judgment": "expert_subtopos",
                    "poset": decl["poset"],
                    "region": e["region"],
                    "kind": "Open",
                    "claims_left_extension": True,
                },
            )
        )
        if not (ok_r and ok_e):
            raise ValueError(f"the kernel refuses the declaration of {e['id']}: {o_r} {o_e}")
        out.append(
            {"expert": e["id"], "region": e["region"], "competence_region": "Success", "expert_subtopos": "Success"}
        )
    return out


@implements("GM-MAT-002")
def select(decl: dict[str, Any], classes: set[int], available: set[str]) -> tuple[list[str], bool, list[int]]:
    """The coverage-directed selection: for each class, the cheapest available routed expert whose region contains
    it. Returns (selected experts, sufficiency, uncovered classes). The predicate is decided on the regions only."""
    routed = sorted((e for e in decl["experts"] if e["routed"] and e["id"] in available), key=lambda e: e["cost"])
    selected: list[str] = []
    uncovered: list[int] = []
    for c in sorted(classes):
        hit = next((e["id"] for e in routed if c in e["region"]), None)
        if hit is None:
            uncovered.append(c)
        elif hit not in selected:
            selected.append(hit)
    regions = {c for e in routed if e["id"] in selected for c in e["region"]}
    return selected, classes <= regions, uncovered


def cost_of(decl: dict[str, Any], ids: list[str]) -> int:
    return sum(e["cost"] for e in decl["experts"] if e["id"] in ids)


@implements("GM-MAT-004")
def routed_family(decl: dict[str, Any], selected: list[str], *, sufficient: bool) -> dict[str, Any]:
    c = cost_of(decl, selected)
    return {
        "selected": selected,
        "sufficiency": "Covering" if sufficient else "NotCovering",
        "problem_solved": "Relative",
        "costs": {e["id"]: e["cost"] for e in decl["experts"] if e["id"] in selected},
        "links": {"combine": COMBINE_LINK, "gate_convention": GATE_CONVENTION},
        "objective_value": c,
        "surrogate_value": c,
        "gap": 0,
        "guarantee": "ExactBounded",
        "router_input": "AtomLevel",
    }


@implements("GM-MAT-004")
def gluing_record(pieces: list[dict[str, Any]], proof: str | None, *, accepted: bool) -> dict[str, Any]:
    edges = [[a["goal"], b["goal"]] for a, b in zip(pieces, pieces[1:], strict=False)]
    return {
        "nerve": {
            "vertices": [p["goal"] for p in pieces],
            "edges": edges,
            "overlap": "the hypotheses of the sketch shared by consecutive goals",
        },
        "combine_link": COMBINE_LINK,
        "glued_output": {
            "proof_sha256": _sha(proof) if proof else None,
            "kernel": "Success" if accepted else "Refused",
        },
        "class_status": "NoEdges" if not edges else "Reported",
        "degree_two": "not reported: §35.8, the degree-two class is annihilated by the construction",
        "subobject_of_derived": "the computed obstruction is recorded as a subobject, not as the derived group",
        "coherence_record": {"kernel_check_of_assembled_proof": "Success" if accepted else "Refused"},
    }


def record_verdict(call: Any, shape: str, subject: dict[str, Any]) -> str:
    ok, o = _ok(call("judge", {"judgment": "record", "shape": shape, "subject": subject}))
    return "Success" if ok else f"Refused: {o.get('code') or o.get('detail') or o}"


@dataclass
class Result:
    """What `prove` returns: the proof (if the kernel accepted one) and the records of the run."""

    statement: str
    proved: bool = False
    proof: str | None = None
    by: list[dict[str, Any]] = field(default_factory=list[dict[str, Any]])
    declarations: list[dict[str, Any]] = field(default_factory=list[dict[str, Any]])
    routed_family: dict[str, Any] | None = None
    gluing: dict[str, Any] | None = None
    verdicts: dict[str, str] = field(default_factory=dict[str, str])
    obstruction: dict[str, Any] | None = None
    timeline: list[dict[str, Any]] = field(default_factory=list[dict[str, Any]])

    def as_json(self) -> dict[str, Any]:
        return {
            "statement": self.statement,
            "statement_sha256": _sha(self.statement),
            "proved": self.proved,
            "proof": self.proof,
            "experts": self.by,
            "declarations": self.declarations,
            "routed_family": self.routed_family,
            "expert_gluing": self.gluing,
            "kernel_verdicts": self.verdicts,
            "obstruction": self.obstruction,
            "timeline": self.timeline,
        }


def _finish_records(
    res: Result,
    call: Any,
    decl: dict[str, Any],
    selected: list[str],
    sufficient: bool,
    pieces: list[dict[str, Any]],
    accepted: bool,
) -> Result:
    res.routed_family = routed_family(decl, selected, sufficient=sufficient)
    res.gluing = gluing_record(pieces, res.proof, accepted=accepted)
    res.verdicts = {
        "RoutedFamily": record_verdict(call, "RoutedFamily", res.routed_family),
        "ExpertGluingRecord": record_verdict(call, "ExpertGluingRecord", res.gluing),
    }
    return res


def prove(
    statement: str,
    opens: list[str] | None = None,
    use_models: bool = True,
    kernels: int = 3,
    imports: tuple[str, ...] = ("GaiMua",),
    n_direct: int = 3,
    corrections: int = 2,
    search_seconds: float = 120.0,
    search_expansions: int = 30,
) -> Result:
    """Route one Lean statement through Topos-MoE. Nothing a model returns is trusted: the kernel decides."""
    from gaimua.discover import genmodel as GM  # noqa: PLC0415
    from gaimua.discover import proofsearch as PSE  # noqa: PLC0415
    from gaimua.discover import synth4 as S4  # noqa: PLC0415
    from gaimua.kernel_client import KernelConfig, KernelPool  # noqa: PLC0415

    opens = list(opens or [])
    decl = load_experts()
    res = Result(statement)
    t0 = time.time()
    cfg = KernelConfig(imports=imports, start_timeout_s=900, call_timeout_s=600, memory_limit_bytes=12 * 2**30)
    pool = KernelPool(size=kernels, config=cfg)
    pool.start()
    try:

        def call(m: str, p: dict[str, Any]) -> dict[str, Any]:
            return pool.call(m, p).result

        def kcheck(stmt: str, proof: str, op: list[str]) -> dict[str, Any]:
            o = call("check", {"statement": stmt, "proof": proof, "heartbeats": 4000000, "opens": op}).get("outcome")
            return {"tag": (o or {}).get("tag"), "detail": str((o or {}).get("detail", ""))[:600]}

        def step_many(stmt: str, prefixes: list[list[str]], op: list[str]) -> list[dict[str, Any]]:
            reps = pool.map(
                "tactic.step",
                [{"statement": stmt, "tactics": p or ["skip"], "heartbeats": 400000, "opens": op} for p in prefixes],
            )
            return [r.result.get("outcome", {"tag": "InternalFailure"}) for r in reps]

        def premises(stmt: str, op: list[str], k: int) -> list[dict[str, Any]]:
            o = call("index.premises", {"statement": stmt, "opens": op, "k": min(k, 64)}).get("outcome") or {}
            return list((o.get("value") or {}).get("premises") or [])

        def resolve(names: list[str]) -> dict[str, list[str]]:
            o = call("index.resolve", {"names": names[:64]}).get("outcome") or {}
            return dict((o.get("value") or {}).get("candidates") or {})

        res.declarations = check_declarations(call, decl)
        res.timeline.append({"step": "declarations checked by the kernel", "seconds": round(time.time() - t0, 1)})
        ctx = S4.Ctx(
            kcheck=kcheck, step_many=step_many, premises=premises, resolve=resolve, masked=set(), examples=None
        )
        # 1. E0 on the whole statement
        fin = S4._try_closers(ctx, statement, opens, [], None)
        if fin is not None:
            proof = S4.assemble([fin])
            if accept(kcheck(statement, proof, opens)):
                res.proved, res.proof = True, proof
                res.by = [{"goal": "statement", "class": 0, "expert": "E0", "tactic": fin}]
                res.timeline.append({"step": "E0", "seconds": round(time.time() - t0, 1)})
                return _finish_records(res, call, decl, ["E0"], True, res.by, True)
        if not use_models:
            res.obstruction = {
                "code": "F-MOE-NOT-COVERING",
                "uncovered_classes": [2],
                "reason": "the statement is not closable and the model experts are off",
            }
            return _finish_records(res, call, decl, ["E0"], False, [], False)
        # 2. E2 on the whole statement (its model loaded for this phase only)
        target = {"name": "target", "signature": ": " + statement, "file": "", "opens": opens}
        with GM.Generator("G-proof", parallel=2, context=32768) as g:
            r = S4.attempt_g(
                g, ctx, target, opens, [], n_plan=0, n_direct=n_direct, corrections=corrections, decls=None
            )
        res.timeline.append({"step": "E2 G-proof", "seconds": round(time.time() - t0, 1), "proved": r["proved"]})
        if r["proved"] and accept(kcheck(statement, r["proof"], opens)):
            res.proved, res.proof = True, r["proof"]
            res.by = [{"goal": "statement", "class": 2, "expert": "E2", "how": r.get("by")}]
            return _finish_records(res, call, decl, ["E2"], True, res.by, True)
        pending = r.get("pending") or []
        if not pending:
            res.obstruction = {"code": "F-MOE-NO-SKETCH", "reason": "G-proof left no sketch with open goals"}
            return _finish_records(res, call, decl, ["E2"], False, [], False)
        # 3. the sieve: the open goals of the best sketch, classified by trying E0 on each (class 0 if it closes)
        rep = pending[0]
        intro: list[str] = []
        goals = list(rep.subgoals)
        rep0 = S4.close_subgoals(ctx, statement, opens, intro, rep, lambda _s, _p: None)
        by: list[dict[str, Any]] = [
            {"goal": f"g{i}", "header": str(sg.get("header", "rest"))[:200], "class": 0, "expert": "E0"}
            for i, sg in enumerate(goals)
            if sg not in rep0.subgoals
        ]
        left = list(rep0.subgoals)
        classes = ({0} if by else set()) | ({1} if left else set())
        # the sketch's goals are routed to E0 and E3 only: E2 has written the sketch, and sending a local goal back to
        # E2 (recursion) is not part of 1.0; without E3's model, class 1 is uncovered and the run says so
        available = {"E0"} | ({"E3"} if PSE.GGUF.exists() and PSE.LLAMA.exists() else set())
        selected, sufficient, uncovered = select(decl, classes, available)
        family = ["E2", *[s for s in selected if s != "E2"]]
        res.timeline.append(
            {
                "step": "routing",
                "goals": len(goals),
                "class0": len(by),
                "class1": len(left),
                "selected": family,
                "covering": sufficient,
            }
        )
        if not sufficient:
            res.obstruction = {
                "code": "F-MOE-NOT-COVERING",
                "uncovered_classes": uncovered,
                "goals": [s.get("header", "rest")[:200] for s in left],
            }
            return _finish_records(res, call, decl, family, False, by, False)
        # 4. the class-1 goals by E3's step search; then the kernel's check of the assembled proof glues
        rep2 = rep0
        if left:
            with PSE.session(use_model=True, pool=pool, seconds=search_seconds, expansions=search_expansions) as (
                _kc,
                search_fn,
                _info,
            ):

                def sub_search(stmt: str, start: list[str]) -> list[str] | None:
                    att = search_fn(stmt, opens, tuple(start))
                    if att.outcome != "Success":
                        return None
                    head = S4.assemble(list(start))
                    tail = att.proof[len(head) :].strip("\n")
                    lines = [ln[2:] if ln.startswith("  ") else ln for ln in tail.split("\n")]
                    return ["\n".join(lines)] if tail else None

                rep2 = S4.close_subgoals(ctx, statement, opens, intro, rep0, sub_search)
            by += [
                {
                    "goal": f"g{goals.index(sg) if sg in goals else 'rest'}",
                    "header": str(sg.get("header", "rest"))[:200],
                    "class": 1,
                    "expert": "E3" if sg not in rep2.subgoals else None,
                    "solved": sg not in rep2.subgoals,
                }
                for sg in left
            ]
        proof = S4.finish(ctx, statement, opens, intro, rep2)
        res.timeline.append({"step": "E3 on the class-1 goals, kernel gluing", "seconds": round(time.time() - t0, 1)})
        res.by = [{"goal": "sketch", "class": 2, "expert": "E2"}, *by]
        if proof is not None and accept(kcheck(statement, proof, opens)):
            res.proved, res.proof = True, proof
            return _finish_records(res, call, decl, family, True, by, True)
        res.obstruction = {"code": "F-MOE-GOALS-OPEN", "goals": [s.get("header", "rest")[:200] for s in rep2.subgoals]}
        return _finish_records(res, call, decl, family, True, by, False)
    finally:
        pool.stop()
