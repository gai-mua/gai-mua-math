"""The eight thin-waist interfaces of §1.6 (`[GM-KER-030]`), with their signatures and authority notes as printed.

An implementation of a waist operation declares the note it acts under; a note that differs from the printed one
is a widening, and is refused before the operation runs.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Final

from gaimua.trace import implements


class WaistRefusal(PermissionError):  # noqa: N818
    """A call outside the printed interface."""

    def __init__(self, code: str, detail: str) -> None:
        super().__init__(f"{code}: {detail}")
        self.code = code


@dataclass(frozen=True, slots=True)
class Interface:
    """One waist interface."""

    name: str
    signature: str
    authority_note: str


WAIST: Final = (
    Interface("GetArtifact", "ArtifactId → ArtifactRecord | NotFound", "reads without changing lifecycle or status"),
    Interface(
        "AppendEvent",
        "EventEnvelope → EventReceipt | EventFailure",
        "appends under scoped idempotency; duplicate delivery has one logical effect",
    ),
    Interface(
        "LinkProvenance",
        "ProvenanceEdge → ProvenanceReceipt | ProvenanceFailure",
        "records a directed relation; no inverse and no evidential authority",
    ),
    Interface(
        "ResolveCitation",
        "SourceLocator → LocatorJudgment",
        "judges a locator against a pinned snapshot; retrieval rank and filename resemblance are not accepted",
    ),
    Interface(
        "VerifyTargetFidelity",
        "(TheoremCard, FormalTask, TranslationWitness?) → FidelityJudgment",
        "judges fidelity in the required direction",
    ),
    Interface(
        "ProposeProof",
        "(FormalTask, PinnedEnvironment, Budget) → ProofCandidate | Unknown | AdapterFailure",
        "an untrusted adapter proposes; it does not establish",
    ),
    Interface(
        "KernelReplay",
        "(ProofCandidate, FormalTask, PinnedEnvironment) → ReplayResult",
        "checks the submitted object against the submitted target in the pinned environment",
    ),
    Interface(
        "IssueProofReceipt",
        "(FidelityJudgment, ReplayResult, AxiomClosure) → ProofReceipt | ReceiptFailure",
        "assembles mutually consistent accepted judgments",
    ),
)


@implements("GM-KER-030")
def require_note(name: str, note: str) -> Interface:
    """The interface `name`, provided the caller acts under exactly its printed authority note."""
    for i in WAIST:
        if i.name == name:
            if note != i.authority_note:
                raise WaistRefusal("F-KER-OP-NOT-PERMITTED", f"{name}: the authority note is widened")
            return i
    raise WaistRefusal("F-KER-OP-NOT-PERMITTED", f"{name} is not a waist interface")
