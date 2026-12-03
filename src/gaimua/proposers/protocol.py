"""The proposer protocol (M3.5-2; extension PRP): requests in, typed candidates out, nothing judged.

A request is inert data — a task digest, a statement, its imports and namespaces, the accepted tactic prefix, the
goals of the current state, retrieved premises and the diagnostic of the previous attempt. A candidate is one of four
typed variants: a whole proof, one tactic, a lemma with its proof, or a proposal to extend a world. Every candidate is
a proposal for the kernel; the proposer's own confidence (log-probability) is a search score, never evidence.

Every call is recorded as a `ProposalRecord`: the backend layer, the model and its revision, the digest of the
weights, the quantisation, the decoding parameters and seed, the digests of the prompt and of the reply bytes, the
time and the tokens. The record is what the ledger keeps; replay re-checks the recorded reply bytes, so a proposal
can be judged again without regenerating it.
"""

from __future__ import annotations

import hashlib
from dataclasses import dataclass, field
from typing import Literal, Protocol

from gaimua.trace import implements

Layer = Literal["local", "hosted", "mcp"]


@dataclass(frozen=True, slots=True)
class ProposalRequest:
    """What a proposer may read. All fields are data; none is a capability."""

    task_digest: str
    statement: str
    goals: tuple[str, ...]
    prefix: tuple[str, ...] = ()
    premises: tuple[str, ...] = ()
    diagnostic: str = ""
    n: int = 1


@dataclass(frozen=True, slots=True)
class WholeProof:
    """A whole proof term or tactic block."""

    proof: str
    score: float
    kind: Literal["proof"] = "proof"


@dataclass(frozen=True, slots=True)
class Tactic:
    """One tactic for the current state."""

    tactic: str
    score: float
    kind: Literal["tactic"] = "tactic"


@dataclass(frozen=True, slots=True)
class Lemma:
    """An auxiliary lemma with its proof, to be checked on its own before it is used."""

    statement: str
    proof: str
    score: float
    kind: Literal["lemma"] = "lemma"


@dataclass(frozen=True, slots=True)
class WorldExtension:
    """A proposed new generator of a world (a cycle, a correspondence); admitted only through the TNCA path."""

    generator: str
    rationale: str
    score: float
    kind: Literal["world-extension"] = "world-extension"


Candidate = WholeProof | Tactic | Lemma | WorldExtension


@dataclass(frozen=True, slots=True)
class ModelIdentity:
    """The exact model a proposal came from (work/m35/models.yaml)."""

    layer: Layer
    name: str
    revision: str
    weights_sha256: str
    quant: str


@implements("GM-PRP-003")
@dataclass(frozen=True, slots=True)
class ProposalRecord:
    """One call to a proposer, as the ledger keeps it."""

    model: ModelIdentity
    decoding: dict[str, float | int | str]
    prompt_sha256: str
    reply_sha256: str
    reply: str
    candidates: tuple[Candidate, ...]
    seconds: float
    prompt_tokens: int
    completion_tokens: int
    extra: dict[str, str] = field(default_factory=dict[str, str])


def sha256_text(s: str) -> str:
    """The SHA-256 of the UTF-8 bytes of `s`, hexadecimal."""
    return hashlib.sha256(s.encode("utf-8")).hexdigest()


class Proposer(Protocol):
    """A backend: a request in, candidates and the record of the call out.

    It holds no kernel client, no store writer and no signing key (import-linter contract).
    """

    identity: ModelIdentity

    def propose(self, request: ProposalRequest) -> ProposalRecord:
        """Return the candidates for `request` with the record of the call."""
        ...
