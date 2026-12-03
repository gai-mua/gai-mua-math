"""Transport by logical form (L8; M4-2, GM-TGD-003).

A conclusion is carried from one world to another along a geometric morphism only through `transport`. The kernel
decides its logical form (`judge logic_form`, `GaiMua.Discover.PForm.geometric`): a geometric conclusion (⊤, ⊥, ∧, ∨,
atoms) is transported (`geometric_transport`); a non-geometric one (→, ¬) is refused (`F-TGD-TRANSPORT-NONGEOMETRIC`)
unless the extra condition that makes the transport sound is given as a Lean statement with a proof the kernel
checks. The Hodge-type conclusion `∀ x primitive, q(x) > 0` is of the second kind; an existence conclusion of the
shape of B is of the first.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass
from typing import Any, cast

from gaimua.trace import implements

Call = Callable[[str, dict[str, Any]], dict[str, Any]]
Formula = dict[str, Any]
HEARTBEATS = 400000


class TransportRefusal(ValueError):
    """A transport the gate refuses."""

    def __init__(self, code: str, detail: str) -> None:
        super().__init__(f"{code}: {detail}")
        self.code = code


def atom(i: int) -> Formula:
    """An atom."""
    return {"op": "atom", "index": i}


def conj(a: Formula, b: Formula) -> Formula:
    """`a ∧ b`."""
    return {"op": "and", "left": a, "right": b}


def disj(a: Formula, b: Formula) -> Formula:
    """`a ∨ b`."""
    return {"op": "or", "left": a, "right": b}


def implies(a: Formula, b: Formula) -> Formula:
    """`a → b`."""
    return {"op": "implies", "left": a, "right": b}


def neg(a: Formula) -> Formula:
    """`¬a`."""
    return {"op": "not", "arg": a}


@dataclass(frozen=True, slots=True)
class Transported:
    """A transported conclusion: its form, and the extra condition when it was needed."""

    formula: Formula
    geometric: bool
    condition: str = ""


@implements("GM-TGD-003")
def transport(call: Call, formula: Formula, extra: tuple[str, str] | None = None) -> Transported:
    """Carry a conclusion along a geometric morphism, or refuse."""
    rep = call("judge", {"judgment": "logic_form", "formula": formula})
    out = cast(dict[str, Any], rep.get("outcome") or {})
    if out.get("tag") != "Success":
        raise TransportRefusal("F-TGD-LOGIC-UNSOUND", "the conclusion is not a formula of the world's logic")
    if cast(dict[str, Any], out["value"])["geometric"]:
        return Transported(formula, geometric=True)
    if extra is None:
        raise TransportRefusal("F-TGD-TRANSPORT-NONGEOMETRIC", "a non-geometric conclusion needs its extra condition")
    stmt, proof = extra
    req = {"statement": stmt, "proof": proof, "heartbeats": HEARTBEATS}
    chk = cast(dict[str, Any], call("check", req).get("outcome") or {})
    if chk.get("tag") != "Success":
        raise TransportRefusal("F-TGD-TRANSPORT-NONGEOMETRIC", "the extra condition was not proved")
    return Transported(formula, geometric=False, condition=stmt)
