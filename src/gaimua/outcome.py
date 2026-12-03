"""The six terminal outcomes of an algorithm contract (Part VII), mirroring `GaiMua.Outcome` in Lean.

The sum is closed: an outcome is exactly one of the six classes below, and the wire tag of each class is the tag
of the Lean constructor. An `Unknown` or a `Timeout` is never read as a `Counterexample` or a `Rejection`.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any, ClassVar, Final

TAGS: Final = ("Success", "Counterexample", "Rejection", "Unknown", "Timeout", "InternalFailure")


@dataclass(frozen=True, slots=True)
class Success:
    """The algorithm succeeded; only this outcome carries a value."""

    value: Any
    tag: ClassVar[str] = "Success"


@dataclass(frozen=True, slots=True)
class Counterexample:
    """The claim is refuted by a witness."""

    witness: str
    tag: ClassVar[str] = "Counterexample"


@dataclass(frozen=True, slots=True)
class Rejection:
    """The input or the request was refused with a failure code, naming the offending field where there is one."""

    code: str
    detail: str
    field: str = ""
    tag: ClassVar[str] = "Rejection"


@dataclass(frozen=True, slots=True)
class Unknown:
    """The algorithm could not decide."""

    reason: str
    tag: ClassVar[str] = "Unknown"


@dataclass(frozen=True, slots=True)
class Timeout:
    """The budget was exhausted before a result."""

    budget: str
    tag: ClassVar[str] = "Timeout"


@dataclass(frozen=True, slots=True)
class InternalFailure:
    """The implementation failed; nothing is concluded about the input."""

    detail: str
    tag: ClassVar[str] = "InternalFailure"


Outcome = Success | Counterexample | Rejection | Unknown | Timeout | InternalFailure


def from_wire(obj: dict[str, Any]) -> Outcome:
    """Decode the wire form `{"tag": ..., ...}` produced by the Lean kernel; an unknown tag is an error."""
    tag = obj.get("tag")
    match tag:
        case "Success":
            return Success(obj.get("value"))
        case "Counterexample":
            return Counterexample(str(obj["witness"]))
        case "Rejection":
            return Rejection(str(obj["code"]), str(obj.get("detail", "")), str(obj.get("field", "")))
        case "Unknown":
            return Unknown(str(obj["reason"]))
        case "Timeout":
            return Timeout(str(obj["budget"]))
        case "InternalFailure":
            return InternalFailure(str(obj["detail"]))
        case _:
            raise ValueError(f"not an outcome tag: {tag!r}")
