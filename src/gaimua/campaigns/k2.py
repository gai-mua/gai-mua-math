"""Campaign K2: the first rising-sea event (Problem 1; Chapter 74, `[GM-RMD-018]`-`[GM-RMD-031]`).

The difficulty, frozen before the first step: over the prime field F_p (p = 7), the equation x^2 = 3 has no solution,
so the question "what are the square roots of 3?" is ill-typed in the world F_7. The event extends the world to
F_7[t]/(t^2 - 3) without changing the question, computes there, and descends along Frobenius:

  position 0  freeze the manifest in two stages (the semantic digest excludes the budget; the record digest binds it)
  position 1  probe: the kernel decides by exhaustion that 3 is not a square mod 7 (the obstruction, computed)
  position 2  world successor proposal: the quadratic extension, the predecessor F_7 retained as a sub-world
  position 3  structure compilation: the kernel checks t^2 = 3, Frobenius(t) = -t, Frobenius(-t) = t, t != -t
  position 4  validation: the two roots t, -t; Frobenius exchanges them; the fixed basis is {1}; the cited theorem
              `GaiMua.Bridge.frob_quadratic` carries the computation to every element (x + y t)^p = x - y t
  position 5  coordination check twice: same semantic state, different operational ledger (budget falls)
  closure     objective discharged and bounded fixed point, both recorded; the verdict names its benchmark, scope
              and evidence; the closure activates nothing and does not claim to have improved mathematics

Python records the event and sends every judgment to the Lean kernel; it decides nothing. The four §74.2
shortcuts are each run against the frozen manifest and must be refused; the run is reproducible from this module.
"""

from __future__ import annotations

from typing import Any, Final

from gaimua import outcome
from gaimua.kernel_client import KernelProcess

P: Final = 7
D: Final = 3


class CampaignError(RuntimeError):
    """A judgment of the event did not return what the record requires."""


def _ok(o: outcome.Outcome) -> Any:
    if not isinstance(o, outcome.Success):
        raise CampaignError(repr(o))
    return o.value


def manifest() -> dict[str, Any]:
    """The frozen manifest of the event (§74.5 `RisingSeaEventManifest`)."""
    return {
        "objective_ref": "k2/objective/square-roots-of-3-over-F7",
        "initial_subjects": {
            "world_ref": "world:F7",
            "language_ref": "lang:F7-arith",
            "binding_ref": "bind:0",
            "treaty_refs": [],
        },
        "baseline_target_and_hypotheses": {
            "target": "the solutions of x^2 = 3, together with their Galois descent",
            "hypotheses": ["p = 7 is prime", "the target question is fixed"],
        },
        "protected_invariants": [["F7-arithmetic-embedded", 1], ["equation-x2-eq-3-expressible", 1]],
        "permitted_change_classes": ["world_extension", "language_extension"],
        "forbidden_change_classes": ["target_change", "equality_weakening", "predicate_deletion"],
        "progress_measure_ref": "progress:solutions-found-and-descent-checked",
        "fixed_point_obligation_set_ref": "fixed-point:six-conditions/horizon-2",
        "authority_map_ref": "authority:producer-proposes-kernel-checks-author-promotes",
        "stop_conditions": ["objective discharged", "budget exhausted", "four shortcut failures"],
        "maximum_generations": 3,
        "frozen_predicates": ["is_square_root_of_3", "frobenius_action"],
        "equality_profile": "exact",
        "equality_order": ["exact", "up-to-unit", "up-to-sign", "coarse"],
        "primitive_vocabulary": ["t"],
        "semantic_identity_projection": ["objective_ref", "initial_subjects", "frozen_predicates", "equality_profile"],
        "operational_binding_projection": ["budget", "event_position"],
        "operational_grants": {"budget": 10, "unit": "kernel judgments"},
    }


def freeze(k: KernelProcess, m: dict[str, Any]) -> dict[str, Any]:
    """Both freezes (`[GM-RMD-020]`), computed by the kernel."""
    d = _ok(k.judge("rs_freeze", manifest=m))
    return {**m, **d}


def step(state: dict[str, Any], kind: str, successor: str, **obligations: list[str]) -> dict[str, Any]:
    """A step record (§74.5 `RisingSeaStepRecord`).

    The `opened`, `discharged` (by criteria) and `carried` obligations, one budget debit, authority effect none.
    """
    return {
        "predecessor_state_digest": state["digest"],
        "step_kind": kind,
        "obligations_opened": obligations.get("opened", []),
        "obligations_discharged": [{"id": o, "by": "criteria"} for o in obligations.get("discharged", [])],
        "obligations_carried": obligations.get("carried", []),
        "obligations_terminal": [],
        "budget_debit": 1,
        "authority_effect": "NONE",
        "successor_state_digest": successor,
    }


def run(k: KernelProcess) -> dict[str, Any]:
    """Run the event and return its full record (manifest, steps, judgments, shortcut refusals, closure)."""
    m = freeze(k, manifest())
    state: dict[str, Any] = {"digest": "state:0", "open": [], "spent": 0, "stopped": False}
    steps: list[dict[str, Any]] = []
    evidence: dict[str, Any] = {}

    def advance(st: dict[str, Any]) -> None:
        nonlocal state
        state = _ok(k.judge("rs_advance", manifest=m, state=state, step=st))
        steps.append(st)

    # position 1: the obstruction, computed by the kernel
    evidence["obstruction"] = _ok(k.judge("fp_no_root", p=P, d=D))
    if not evidence["obstruction"]["no_root"]:
        raise CampaignError("3 is a square modulo 7: the frozen difficulty does not hold")
    advance(step(state, "probe", "state:1", opened=["solve-x2-eq-3"]))
    # position 2: the world successor (the predecessor is retained; the target does not change)
    advance(
        step(
            state,
            "world_successor_proposal",
            "state:2",
            opened=["formation-of-extension", "preservation-of-F7"],
            carried=["solve-x2-eq-3"],
        )
    )
    # position 3: the structure is compiled and checked by the kernel
    evidence["extension"] = _ok(k.judge("quadratic_extension", p=P, d=D))
    checks = evidence["extension"]["checks"]
    if not all(checks.values()):
        raise CampaignError(f"an extension check failed: {checks}")
    advance(
        step(
            state,
            "structure_compilation",
            "state:3",
            discharged=["formation-of-extension"],
            carried=["solve-x2-eq-3", "preservation-of-F7"],
            opened=["galois-descent"],
        )
    )
    # position 4: validation of the solutions and of the descent; the shortcuts are run and must be refused
    successor = {
        "expressible": ["is_square_root_of_3", "frobenius_action", "t"],
        "invariants": [["F7-arithmetic-embedded", 1], ["equation-x2-eq-3-expressible", 1]],
        "equality": "exact",
        "primitives": [{"name": "t", "anchor": "t^2 = 3 in F7[t]/(t^2-3)", "replaces": "unknown square root of 3"}],
    }
    _ok(k.judge("rs_shortcuts", manifest=m, successor=successor))
    evidence["shortcuts"] = shortcut_refusals(k, m, successor)
    advance(step(state, "validation", "state:4", discharged=["solve-x2-eq-3", "preservation-of-F7", "galois-descent"]))
    # positions 5 and 6: two paid coordination checks; the semantic state recurs, the ledger advances
    for i in (5, 6):
        advance(step(state, "coordination_check", f"state:{i}"))
    evidence["fixed_point"] = _ok(
        k.judge(
            "rs_fixed_point",
            met=[
                "no_language_successor",
                "no_world_pressure",
                "treaties_fresh",
                "blocking_obligations_discharged",
                "semantic_digest_stable",
                "ledgers_monotone",
            ],
            rechecks=2,
        )
    )
    evidence["progress"] = _ok(
        k.judge(
            "rs_progress",
            declared=["solutions_found", "descent_checked"],
            components=[
                {"name": "solutions_found", "before": 0, "after": 2},
                {"name": "descent_checked", "before": 0, "after": 1},
            ],
        )
    )
    closure = {
        "terminal_grounds": ["OBJECTIVE_DISCHARGED", "BOUNDED_FIXED_POINT"],
        "difficulty_verdict": {
            "benchmark": "the frozen question: the solutions of x^2 = 3 over F7 and its extension",
            "scope": "p = 7, d = 3; the single quadratic extension",
            "evidence": ["fp_no_root", "quadratic_extension", "GaiMua.Bridge.frob_quadratic"],
        },
        "prohibited_conclusions": [
            "the closure activates neither the extension world nor its language",
            "the event does not prove that the cycle improved mathematics",
            "nothing is concluded about primes other than 7",
        ],
    }
    evidence["closure"] = _ok(
        k.judge("rs_close", facts={"objective_discharged": True, "fixed_point_accepted": True}, closure=closure)
    )
    return {"manifest": m, "steps": steps, "final_state": state, "evidence": evidence, "closure": closure}


def shortcut_refusals(k: KernelProcess, m: dict[str, Any], good: dict[str, Any]) -> dict[str, str]:
    """Each of the four §74.2 shortcuts, applied to the successor, and the failure the kernel returns."""
    out: dict[str, str] = {}
    cases = {
        "deleted predicate": {**good, "expressible": ["t"]},
        "forgotten invariant": {**good, "invariants": [["equation-x2-eq-3-expressible", 1]]},
        "weakened equality": {**good, "equality": "up-to-sign"},
        "renamed unknown": {
            **good,
            "primitives": [{"name": "r", "anchor": "", "replaces": "unknown square root of 3"}],
        },
    }
    for name, s in cases.items():
        o = k.judge("rs_shortcuts", manifest=m, successor=s)
        if not isinstance(o, outcome.Rejection):
            raise CampaignError(f"the shortcut '{name}' was not refused")
        out[name] = o.code
    return out
