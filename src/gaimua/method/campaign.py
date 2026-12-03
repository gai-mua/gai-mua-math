"""The toy-model-first campaign (E8): toy stage, decision to start, target stage.

1. toy stage: the kernel checks the skeleton's instance in the toy world (`method.check`); its statement digest is
   the receipt of the stage;
2. decision: ring R1 decides, with that receipt, whether the campaign may start in the target world, and gives the
   transfer plan — each role a direct migration, a substitute or a gap (`method.gap`);
3. target stage, only when the decision is "start": the kernel checks the instance in the target world, or reports
   its role gaps, each with the manifest of the rising-sea event it triggers.

The record keeps every reply as the kernel gave it; a refused or failed stage is kept, never retried until it
passes (Chapter 100).
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any

from gaimua.method.client import MethodClient
from gaimua.trace import implements


@dataclass(slots=True)
class CampaignRecord:
    """The kernel's replies of the three stages of one campaign."""

    skeleton: str
    toy_world: str
    target: str
    toy: dict[str, Any] = field(default_factory=dict[str, Any])
    decision: dict[str, Any] = field(default_factory=dict[str, Any])
    transfer: list[dict[str, Any]] = field(default_factory=list[dict[str, Any]])
    target_stage: dict[str, Any] = field(default_factory=dict[str, Any])

    @property
    def started(self) -> bool:
        """Whether ring R1 decided that the campaign may start in the target world."""
        return self.decision.get("decision") == "start"

    @property
    def gaps(self) -> list[dict[str, Any]]:
        """The role gaps of the target stage, each with its rising-sea manifest."""
        return list(self.target_stage.get("gaps", []))


def _outcome(reply: Any) -> dict[str, Any]:
    return reply.result.get("outcome", {})


@implements("GM-MCL-008", "GM-MCL-009")
def run_toy_first(
    client: MethodClient, skeleton: str, toy_world: str, target: str, *, budget: int = 8
) -> CampaignRecord:
    """Run the toy stage, ask ring R1 whether the campaign may start, and run the target stage if it may."""
    rec = CampaignRecord(skeleton, toy_world, target)
    rec.toy = _outcome(client.check(skeleton, toy_world, budget=budget))
    receipt = rec.toy.get("value", {}).get("statement_sha256", "") if rec.toy.get("tag") == "Success" else ""
    g = _outcome(client.gap(skeleton, target, toy_world=toy_world, toy_receipt=receipt))
    value = g.get("value", {})
    refused = {"decision": "refuse", "code": g.get("code", ""), "detail": g.get("detail", "")}
    rec.decision = value.get("may_start", refused)
    rec.transfer = list(value.get("transfer", []))
    if rec.started:
        rec.target_stage = _outcome(client.check(skeleton, target, budget=budget))
    return rec
