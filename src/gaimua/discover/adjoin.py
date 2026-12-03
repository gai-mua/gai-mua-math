"""The twist of a Kummer class: a root the engine adjoins itself (M4-8, rung R-2; M4-PLAN §4).

Over `F_p`, `x^2 = d` without a solution is the nonzero class of `d` modulo squares. The kernel certifies it
(`kummer_class`, an obstruction of kind `cech-class`); the gate authorizes an action of its generation space
(`twist`); the engine then writes the twisted algebra by structure constants — the basis `(1, t)` with `t * t = d * 1`,
the new coordinate whose square is the class — and names `t`. The kernel judges the algebra étale (ALG-027, `etale`)
and checks that `t` is a root exchanged with `-t` by Frobenius (`twist_algebra`). The removal is a generated Aha event
of layer L5 (the layer that certifies a Čech class).

A split class (a control: `d` is a square) yields no certified obstruction, and the gate refuses every action.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass, field
from typing import Any, cast

from gaimua.attack.obstruction import CertifiedObstruction, certify
from gaimua.discover.aha import Aha, AhaLedger
from gaimua.discover.trigger import Gate, GenerationRefusal
from gaimua.trace import implements

Call = Callable[[str, dict[str, Any]], dict[str, Any]]


@dataclass(slots=True)
class TwistRun:
    """The record of one pair `(p, d)`."""

    p: int
    d: int
    outcome: str = "Unknown"
    steps: list[dict[str, Any]] = field(default_factory=list[dict[str, Any]])
    algebra: dict[str, Any] = field(default_factory=dict[str, Any])
    aha: list[dict[str, Any]] = field(default_factory=list[dict[str, Any]])


def _outcome(rep: dict[str, Any]) -> dict[str, Any]:
    return cast(dict[str, Any], rep.get("outcome") or {})


def twisted(p: int, d: int) -> dict[str, Any]:
    """The algebra of the twist: basis `(1, t)`, `1` the unit, `t * t = d * 1` (structure constants, ALG-027 form)."""
    return {
        "p": p,
        "dimension": 2,
        "structure_constants": [[[1, 0], [0, 1]], [[0, 1], [d % p, 0]]],
        "unit": [1, 0],
    }


@implements("GM-TGD-006")
def run_twist(call: Call, aha: AhaLedger, run: str, p: int, d: int) -> TwistRun:
    """Certify the class, authorize the twist, write the algebra, and have the kernel judge it."""
    r = TwistRun(p, d)
    req = {"judgment": "kummer_class", "p": p, "d": d}
    rep = call("judge", req)
    val = cast(dict[str, Any], _outcome(rep).get("value") or {})
    r.steps.append({"step": "class", "class": val.get("class"), "root": val.get("root")})
    ob = certify(req, rep)
    gate = Gate(call)
    try:
        auth = gate.authorize(ob if ob is not None else val, "twist")
    except GenerationRefusal as e:
        r.steps.append({"step": "gate", "refused": e.code})
        r.outcome = "split" if val.get("class") == "split" else "refused"
        return r
    r.steps.append({"step": "gate", "action": auth.action, "theorem": auth.theorem})
    alg = twisted(p, d)
    r.algebra = alg
    et = _outcome(call("judge", {"judgment": "etale", "algebra": alg}))
    r.steps.append({"step": "etale", "tag": et.get("tag"), "code": et.get("code", "")})
    roots = _outcome(call("judge", {"judgment": "twist_algebra", "algebra": alg, "t": [0, 1], "d": d}))
    r.steps.append({"step": "roots", "tag": roots.get("tag"), "code": roots.get("code", "")})
    if et.get("tag") != "Success" or roots.get("tag") != "Success":
        r.outcome = "twist refused"
        return r
    if not isinstance(ob, CertifiedObstruction):  # the gate authorizes only a certified obstruction
        r.outcome = "refused"
        return r
    r.outcome = "Success"
    obj = f"F_{p}[t], t*t = {d % p}"
    a = Aha(
        "generated",
        run,
        0,
        ob.digest,
        "cech-class",
        "twist",
        obj,
        "GaiMua.Discover.Adjoin.kummer_none; GaiMua.Discover.Adjoin.rootChecks_sound; GaiMua.Galois.checkEtale",
        roots,
        "twist",
        attribution="L5",
        claimed=("N1",),
        evidence={"term": obj, "removed_obstruction": ob.digest},
    )
    aha.admit(a)
    r.aha.append({"type": a.type, "obstruction": ob.digest, "object": obj})
    return r
