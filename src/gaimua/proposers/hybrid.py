"""The hybrid proposer (M3.5-3; D43 item 3): the model's tactics, then Lean's own search and closers.

For every state the candidates are, in order: the tactics of the model (ordered by its log-probability); the library
search `exact?`, whose "Try this" suggestion replaces it in the proof; and the closing tactics of the symbolic
portfolio. The model proposes the step that opens a proof; Lean's tactics often finish what the model opened. The
scores below the model's are a fixed order, not a confidence. The record of the call is the model's, with the added
candidates named in `extra`.
"""

from __future__ import annotations

from dataclasses import dataclass, field, replace

from gaimua.proposers.protocol import ModelIdentity, ProposalRecord, ProposalRequest, Proposer, Tactic
from gaimua.trace import implements

SEARCH: tuple[str, ...] = ("exact?",)
CLOSERS: tuple[str, ...] = ("norm_num", "simp", "omega", "linarith", "nlinarith", "positivity", "decide", "aesop")


@implements("GM-PRP-001")
@dataclass(slots=True)
class HybridProposer:
    """A model proposer followed by Lean's search and closing tactics."""

    model: Proposer
    search: tuple[str, ...] = field(default=SEARCH)
    closers: tuple[str, ...] = field(default=CLOSERS)

    @property
    def identity(self) -> ModelIdentity:
        """The identity of the model; the added tactics are recorded in each call's `extra`."""
        return self.model.identity

    def propose(self, request: ProposalRequest) -> ProposalRecord:
        """The model's candidates, then the search tactics, then the closers; duplicates keep the first."""
        rec = self.model.propose(request)
        cands = [c for c in rec.candidates if isinstance(c, Tactic)]
        seen = {c.tactic for c in cands}
        floor = min((c.score for c in cands), default=0.0) - 1.0
        added: list[str] = []
        for i, t in enumerate((*self.search, *self.closers)):
            if t not in seen:
                cands.append(Tactic(t, floor - 0.1 * i))
                seen.add(t)
                added.append(t)
        return replace(rec, candidates=tuple(cands), extra={**rec.extra, "hybrid_added": "\u0000".join(added)})
