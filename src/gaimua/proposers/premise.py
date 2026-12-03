"""The premise proposer (M4-6): the library's most relevant theorems, applied (ring R2 selection, no model).

For a statement, the kernel ranks the theorems of the loaded library by the constants they share with it
(`index.premises`, `GaiMua.Attack.rankPremises`). The proposer turns the top premises into tactics that apply them —
`exact P _`, `exact P _ _`, `apply P` — followed by Lean's library search `exact?` and the closing tactics of the
symbolic portfolio. Promoted lemmas (`gaimua.discover.promote.lemmas_of`, M4-6), when a source is given, come first
as `have` steps. It concludes nothing: every candidate is run through `tactic.step` and the proof through the
kernel's `check`. The ranking is a suggestion of ring R2; the scores below are a fixed order, not a confidence.
"""

from __future__ import annotations

import time
from collections.abc import Callable
from dataclasses import dataclass, field
from typing import Any, cast

from gaimua.proposers.protocol import ModelIdentity, ProposalRecord, ProposalRequest, Tactic, sha256_text
from gaimua.trace import implements

Call = Callable[[str, dict[str, Any]], dict[str, Any]]
PREMISE = ModelIdentity("local", "premise-index", "v1", "", "none")
CLOSERS: tuple[str, ...] = ("exact?", "simp", "aesop", "decide")


def _term(proof: str) -> str:
    """A proof as one term: a tactic proof is parenthesised with its lines indented."""
    if not proof.startswith("by"):
        return f"({proof})"
    return "(" + "\n      ".join(proof.split("\n")) + ")"


@implements("GM-PRP-001")
@dataclass(slots=True)
class PremiseProposer:
    """Apply the top premises of the statement, then search and close."""

    call: Call
    k: int = 8
    identity: ModelIdentity = PREMISE
    closers: tuple[str, ...] = field(default=CLOSERS)
    _cache: dict[str, list[str]] = field(default_factory=dict[str, list[str]])
    lemmas: Callable[[], list[tuple[str, str]]] | None = None  # promoted (statement, proof) pairs, when kept

    def premises(self, statement: str) -> list[str]:
        """The names the kernel ranks first for `statement`."""
        if statement not in self._cache:
            rep = self.call("index.premises", {"statement": statement, "k": self.k})
            v = cast(dict[str, Any], cast(dict[str, Any], rep.get("outcome") or {}).get("value") or {})
            self._cache[statement] = [str(p["name"]) for p in cast(list[dict[str, Any]], v.get("premises") or [])]
        return self._cache[statement]

    def propose(self, request: ProposalRequest) -> ProposalRecord:
        """Tactics applying the premises, then the closers."""
        t0 = time.monotonic()
        tacs: list[str] = []
        for i, (stmt, proof) in enumerate(self.lemmas() if self.lemmas is not None else []):
            tacs.append(f"have hlemma{i} : ({stmt}) := {_term(proof)}")
        for p in self.premises(request.statement):
            tacs += [f"exact {p} _", f"exact {p} _ _", f"apply {p}"]
        tacs += [c for c in self.closers if c not in tacs]
        cands = tuple(Tactic(t, -float(i)) for i, t in enumerate(tacs))
        text = "\u0000".join(tacs)
        return ProposalRecord(
            model=self.identity,
            decoding={"order": "premise-rank"},
            prompt_sha256=sha256_text(request.statement + "\n\n" + "\n\n".join(request.goals)),
            reply_sha256=sha256_text(text),
            reply=text,
            candidates=cands,
            seconds=time.monotonic() - t0,
            prompt_tokens=0,
            completion_tokens=0,
        )
