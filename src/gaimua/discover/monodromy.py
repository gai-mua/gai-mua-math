"""L7 in the discovery loop: the monodromy invariant of a holonomy obstruction (M4-10; M4-PLAN §1.3, G3).

A coherent descent datum that is not effective is a certified obstruction of kind `holonomy` (`holonomy_class`, a
closed walk whose holonomy `h` is not `1`, `GaiMua.Descent.holonomy_obstructs`). The gate authorizes an action of its
generation space (`monodromyInvariant`); the engine reads the certified order `n` of `h` and writes the `n`-th tensor
power of the datum — every comparison raised to the `n`-th power — and the kernel checks that the datum it wrote is
that power and that it is effective, with its global object (`monodromy_invariant`; `holonomy_pow`, `pow_closes`,
`effective_sound`). The removal is a generated Aha event of layer L7.

A datum with a global object (a control) yields no certified obstruction, and the gate refuses every action; a
holonomy of infinite order (no `n ≤ 24`) leaves the obstruction open, recorded as such.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass, field
from fractions import Fraction
from typing import Any, cast

from gaimua.attack.obstruction import CertifiedObstruction, certify
from gaimua.discover.aha import Aha, AhaLedger
from gaimua.discover.trigger import Gate, GenerationRefusal
from gaimua.trace import implements

Call = Callable[[str, dict[str, Any]], dict[str, Any]]


@dataclass(slots=True)
class MonodromyRun:
    """The record of one datum."""

    name: str
    outcome: str = "Unknown"
    steps: list[dict[str, Any]] = field(default_factory=list[dict[str, Any]])
    power: dict[str, Any] = field(default_factory=dict[str, Any])
    aha: list[dict[str, Any]] = field(default_factory=list[dict[str, Any]])


def _outcome(rep: dict[str, Any]) -> dict[str, Any]:
    return cast(dict[str, Any], rep.get("outcome") or {})


def _rat(v: Any) -> Fraction:
    if isinstance(v, list):
        n, d = cast(list[int], v)
        return Fraction(n, d)
    return Fraction(cast(int, v))


def datum(charts: list[int], comparisons: list[tuple[int, int, Fraction]]) -> dict[str, Any]:
    """A descent datum on the charts of a cover, comparisons `φᵢⱼ` as rationals, orientation `i-to-j`."""
    return {
        "charts": charts,
        "comparisons": [{"i": i, "j": j, "value": [v.numerator, v.denominator]} for i, j, v in comparisons],
        "triples": [],
        "orientation": "i-to-j",
        "choice_level": "Property",
    }


def tensor_power(d: dict[str, Any], n: int) -> dict[str, Any]:
    """The `n`-th tensor power: every comparison raised to the `n`-th power."""
    comps = cast(list[dict[str, Any]], d["comparisons"])
    powered = [(int(c["i"]), int(c["j"]), _rat(c["value"]) ** n) for c in comps]
    return {**datum(cast(list[int], d["charts"]), powered), "triples": d.get("triples", [])}


@implements("GM-TGD-006")
def run_monodromy(call: Call, aha: AhaLedger, run: str, name: str, d: dict[str, Any]) -> MonodromyRun:
    """Certify the holonomy, authorize the monodromy invariant, write the tensor power, have the kernel judge it."""
    r = MonodromyRun(name)
    req = {"judgment": "holonomy_class", "datum": d}
    rep = call("judge", req)
    val = cast(dict[str, Any], _outcome(rep).get("value") or {})
    r.steps.append({"step": "class", "class": val.get("class"), "walk": val.get("walk"),
                    "holonomy": val.get("holonomy"), "order": val.get("order")})  # fmt: skip
    ob = certify(req, rep)
    try:
        auth = Gate(call).authorize(ob if ob is not None else val, "monodromyInvariant")
    except GenerationRefusal as e:
        r.steps.append({"step": "gate", "refused": e.code})
        r.outcome = "effective" if val.get("class") == "effective" else "refused"
        return r
    r.steps.append({"step": "gate", "action": auth.action, "theorem": auth.theorem})
    n = val.get("order")
    if not isinstance(n, int):
        r.outcome = "open (holonomy of infinite order within the bound)"
        return r
    r.power = tensor_power(d, n)
    out = _outcome(call("judge", {"judgment": "monodromy_invariant", "datum": d, "power": r.power, "n": n}))
    r.steps.append({"step": "power", "n": n, "tag": out.get("tag"), "code": out.get("code", "")})
    if out.get("tag") != "Success" or not isinstance(ob, CertifiedObstruction):
        r.outcome = "power refused"
        return r
    r.outcome = "Success"
    obj = f"{name}^{n}"
    a = Aha(
        "generated",
        run,
        0,
        ob.digest,
        "holonomy",
        "monodromyInvariant",
        obj,
        "GaiMua.Descent.holonomy_obstructs; GaiMua.Descent.holonomy_pow; GaiMua.Descent.pow_closes; "
        "GaiMua.Descent.effective_sound",
        out,
        "monodromyInvariant",
        attribution="L7",
        claimed=("N1",),
        evidence={"term": obj, "removed_obstruction": ob.digest, "order": n},
    )
    aha.admit(a)
    r.aha.append({"type": a.type, "obstruction": ob.digest, "object": obj})
    return r
