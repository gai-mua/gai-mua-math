"""The pure-symbolic tier (M3.5-6): a fixed portfolio of Lean tactics, proposed in a fixed order.

The baseline every model tier is reported against (resource parity, `[GM-RSJ-012]`): the same search, the same
kernel calls and budget, with the proposer replaced by the closing and normalising tactics of BUILD-SOFTWARE §5. No
model is involved; the scores are a fixed order, not a confidence.
"""

from __future__ import annotations

import time
from dataclasses import dataclass, field

from gaimua.proposers.protocol import ModelIdentity, ProposalRecord, ProposalRequest, Tactic, sha256_text
from gaimua.trace import implements

PORTFOLIO: tuple[str, ...] = (
    "norm_num",
    "simp",
    "omega",
    "decide",
    "linarith",
    "nlinarith",
    "positivity",
    "ring_nf",
    "field_simp",
    "aesop",
    "simp_all",
    "constructor",
)

SYMBOLIC = ModelIdentity("local", "symbolic-portfolio", "v1", "", "none")


@implements("GM-PRP-001")
@dataclass(slots=True)
class SymbolicProposer:
    """The portfolio as a proposer: every tactic for every state, in order."""

    identity: ModelIdentity = SYMBOLIC
    portfolio: tuple[str, ...] = field(default=PORTFOLIO)

    def propose(self, request: ProposalRequest) -> ProposalRecord:
        """The whole portfolio, in its fixed order, for any state."""
        t0 = time.monotonic()
        cands = tuple(Tactic(t, -float(i)) for i, t in enumerate(self.portfolio))
        text = "\u0000".join(self.portfolio)
        return ProposalRecord(
            model=self.identity,
            decoding={"order": "fixed"},
            prompt_sha256=sha256_text("\n\n".join(request.goals)),
            reply_sha256=sha256_text(text),
            reply=text,
            candidates=cands,
            seconds=time.monotonic() - t0,
            prompt_tokens=0,
            completion_tokens=0,
        )
