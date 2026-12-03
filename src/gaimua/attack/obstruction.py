"""The two levels of failure of the local attack (M3.5-4; GM-PRP-005, GM-PRP-006, GM-PRP-007).

A **diagnostic** is read off a refused candidate — an unknown name, a tactic that failed with Lean's message, goals
left open, a budget that ran out, a proof the kernel refused. It is a hint for the next attempt: it says what went
wrong with *this candidate*, nothing about the goal.

A **certified obstruction** is a certificate a checker of ring R1 accepted (`judge span_obstruction`,
`judge local_invariant_obstruction`, or a refutation the kernel checked), with the soundness theorem that says what
it excludes. It is the only thing the obstruction ledger takes, and the only thing that may trigger a change of tool
(a new generator for a span obstruction, more local data or a new invariant for a local-invariant obstruction).

The two are different types, and the ledger refuses anything that is not a `CertifiedObstruction` built from an
accepted kernel reply (`F-PRP-DIAGNOSTIC-NOT-OBSTRUCTION`).
"""

from __future__ import annotations

import hashlib
import re
from dataclasses import dataclass
from typing import Any, Literal, cast

from gaimua.canon import jcs
from gaimua.store.eventlog import EventLog, EventReceipt
from gaimua.trace import implements

DiagnosticKind = Literal["unknown-name", "tactic-failed", "goals-open", "budget", "kernel-refused", "malformed"]
ObstructionKind = Literal[
    "span",
    "local-invariant",
    "refutation",
    "language-gap",
    "forcing-failure",
    "refinement-useless",
    "role-gap",
    "cech-class",
    "holonomy",
]

# the judgments that certify each kind, and the theorem that makes it sound
CERTIFIERS: dict[str, tuple[tuple[str, ...], str]] = {
    "span": (("span_obstruction", "corr_span", "gw_span"), "GaiMua.Attack.span_sound"),
    "local-invariant": (("local_invariant_obstruction", "determines"), "GaiMua.Attack.localInvariant_sound"),
    "refutation": (("check",), "the kernel's replay of a proof of the negation"),
    "language-gap": (("language_gap", "gw_gap"), "GaiMua.Discover.language_gap_sound"),
    "forcing-failure": (("forcing_status",), "GaiMua.Discover.topForced_iff"),
    "refinement-useless": (("refinement_useless",), "GaiMua.Discover.refinement_useless_sound"),
    "role-gap": (("method.gap",), "GaiMua.Method.gap_iff"),
    "cech-class": (("kummer_class",), "GaiMua.Discover.Adjoin.kummer_none"),
    "holonomy": (("holonomy_class",), "GaiMua.Descent.holonomy_obstructs"),
}
CLASS_OF = {
    "span-obstruction": "span",
    "local-invariant-obstruction": "local-invariant",
    "language-gap": "language-gap",
    "forcing-failure": "forcing-failure",
    "refinement-useless": "refinement-useless",
    "cech-class": "cech-class",
    "holonomy": "holonomy",
}
_UNKNOWN = re.compile("[Uu]nknown (?:identifier|constant)")


class ObstructionRefusal(ValueError):  # noqa: N818 (a refusal of the ledger, as StoreRefusal)
    """An offer to the obstruction ledger that is not a certified obstruction."""

    def __init__(self, detail: str) -> None:
        super().__init__(f"F-PRP-DIAGNOSTIC-NOT-OBSTRUCTION: {detail}")
        self.code = "F-PRP-DIAGNOSTIC-NOT-OBSTRUCTION"


@dataclass(frozen=True, slots=True)
class Diagnostic:
    """What Lean said about one refused candidate: a hint, never an obstruction."""

    kind: DiagnosticKind
    prefix: tuple[str, ...]
    message: str


def diagnostics_of(entries: list[dict[str, Any]]) -> list[Diagnostic]:
    """The typed diagnostics of a search's records (`Attempt.diagnostics`)."""
    out: list[Diagnostic] = []
    for d in entries:
        prefix = tuple(str(t) for t in cast(list[Any], d.get("prefix") or []))
        if "kernel_refused" in d:
            v = cast(dict[str, Any], d["kernel_refused"])
            out.append(Diagnostic("kernel-refused", prefix, str(v.get("code") or v.get("detail") or "")))
            continue
        r = cast(dict[str, Any], d.get("result") or {})
        step = str(r.get("step") or r.get("tag") or "")
        errors = " ".join(str(e) for e in cast(list[Any], r.get("errors") or []))
        if step == "Timeout":
            out.append(Diagnostic("budget", prefix, str(r.get("budget") or "")))
        elif step == "Rejection":
            out.append(Diagnostic("malformed", prefix, str(r.get("detail") or r.get("code") or "")))
        elif _UNKNOWN.search(errors):
            out.append(Diagnostic("unknown-name", prefix, errors))
        elif step == "Goals":
            goals = cast(list[Any], r.get("goals") or [])
            out.append(Diagnostic("goals-open", prefix, "\n\n".join(str(g) for g in goals)))
        else:
            out.append(Diagnostic("tactic-failed", prefix, errors))
    return out


@dataclass(frozen=True, slots=True)
class CertifiedObstruction:
    """A certificate a checker accepted. Built only by `certify` from the kernel's reply."""

    kind: ObstructionKind
    judgment: str
    request: dict[str, Any]
    value: dict[str, Any]
    theorem: str
    kernel_consistency_hash: str

    @property
    def digest(self) -> str:
        """The content address of the obstruction: its kind, request and certified value."""
        body: dict[str, Any] = {"kind": self.kind, "request": self.request, "value": self.value}
        return hashlib.sha256(jcs.canonical_bytes(cast(jcs.Json, body))).hexdigest()


@implements("GM-PRP-005")
def certify(request: dict[str, Any], reply: dict[str, Any]) -> CertifiedObstruction | None:
    """The certified obstruction of an accepted `judge` reply, or None when the reply certifies none."""
    outcome = cast(dict[str, Any], reply.get("outcome") or {})
    if outcome.get("tag") != "Success":
        return None
    value = cast(dict[str, Any], outcome.get("value") or {})
    kind = CLASS_OF.get(str(value.get("class")))
    judgment = str(request.get("judgment") or "")
    if kind is None or judgment not in CERTIFIERS[kind][0]:
        return None
    return CertifiedObstruction(
        cast(ObstructionKind, kind),
        judgment,
        request,
        value,
        CERTIFIERS[kind][1],
        str(reply.get("kernel_consistency_hash") or ""),
    )


@implements("GM-PRP-005", "GM-TGD-006")
def certify_gap(request: dict[str, Any], reply: dict[str, Any]) -> CertifiedObstruction | None:
    """The certified role gap of an accepted `method.gap` reply with an incomplete plan, or None."""
    outcome = cast(dict[str, Any], reply.get("outcome") or {})
    value = cast(dict[str, Any], outcome.get("value") or {})
    gaps = cast(list[dict[str, Any]], value.get("gaps") or [])
    if outcome.get("tag") != "Success" or value.get("complete") is not False or not gaps:
        return None
    kept = {"skeleton": value.get("skeleton"), "world": value.get("world"), "gaps": [g.get("role") for g in gaps]}
    return CertifiedObstruction(
        "role-gap",
        "method.gap",
        request,
        kept,
        CERTIFIERS["role-gap"][1],
        str(reply.get("kernel_consistency_hash") or ""),
    )


@implements("GM-PRP-005")
class ObstructionLedger:
    """The append-only ledger of certified obstructions (one event per obstruction, deduplicated by digest)."""

    KIND = "attack.certified-obstruction"

    def __init__(self, log: EventLog) -> None:
        self.log = log

    def admit(self, obstruction: object) -> EventReceipt:
        """Record a certified obstruction; anything else — a diagnostic, a raw reply — is refused."""
        if not isinstance(obstruction, CertifiedObstruction):
            raise ObstructionRefusal(f"{type(obstruction).__name__} is not a certified obstruction")
        payload = {
            "kind": obstruction.kind,
            "judgment": obstruction.judgment,
            "theorem": obstruction.theorem,
            "request": obstruction.request,
            "value": obstruction.value,
            "kernel_consistency_hash": obstruction.kernel_consistency_hash,
        }
        return self.log.append(self.KIND, payload, idempotency_scope=self.KIND, idempotency_key=obstruction.digest)
