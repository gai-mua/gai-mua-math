"""Problem 13: a frozen benchmark for counterexample and proof discovery (§86.1; source Vol. IV §113.12).

The benchmark is a constitution, not a corpus. Its items, the nine frozen fields and the sealed assets are written by
`tools/m4_bench13.py --freeze` and checked on every gate. Three parties are kept apart (§113.12.4, checker
separation):

* **the subject** (`Subject`) sees the public part of an item only — its root target, its predeclared variants, its
  permitted premises and, for a counterexample item, the declared search domain — and returns exactly one typed
  prediction (`Prediction`). Its proof search is the engine's local attack; its counterexample search tries the
  domain in order, each candidate a kernel check of the refutation of the frozen claim;
* **the authorized check** (`check_candidate`) runs the kernel's `check` of the frozen target (a proof, a repair) or
  of its refutation (a witness) — on the producer's lineage, so the result is `kernel_checked`, not independent;
* **the evaluator** is ring R1 (`judge dbm_evaluate`, `GaiMua.DiscoveryBenchmark.evaluate`): it binds the prediction
  to the frozen target, refuses a self-declared proof, never credits absence, and keeps every non-success
  constructor apart.

The sealed assets (reference proofs and witnesses) are read only at freeze time, to accept each item's checker path;
nothing of them reaches the subject.
"""

from __future__ import annotations

import re
import time
from collections import Counter
from collections.abc import Callable
from dataclasses import dataclass, field
from typing import Any, cast

from gaimua.attack.search import Attempt, Budget
from gaimua.proposers.protocol import sha256_text
from gaimua.trace import implements

Call = Callable[[str, dict[str, Any]], dict[str, Any]]
Prover = Callable[[str, Budget], Attempt]

TACTIC = "first | (norm_num; done) | decide"
_DOTTED = re.compile(r"\b[A-Z][\w']*(?:\.[\w']+)+\b")


def target_digest(statement: str) -> str:
    """The digest a prediction binds: the frozen statement's text."""
    return sha256_text(statement)


def refutation(statement: str) -> str:
    """The negation of a frozen claim, the statement a witness refutes."""
    return f"¬ ({statement})"


def witness_proof(witness: str) -> str:
    """The refutation of `∀ x, H x → C x` by a witness `W`: `H W` holds and `C W` fails, both decided."""
    return f"fun h => absurd (h ({witness}) (by {TACTIC})) (by {TACTIC})"


@dataclass(frozen=True, slots=True)
class Prediction:
    """One typed prediction (§113.12.2): no self-declared proof status exists among the kinds."""

    item: str
    variant: str
    target: str
    outcome_kind: str
    claimed_status: str = "candidate"
    artifact: str = ""
    premises: tuple[str, ...] = ()
    record: str = ""
    resources: dict[str, Any] = field(default_factory=dict[str, Any])

    def wire(self) -> dict[str, Any]:
        """The prediction as `dbm_evaluate` reads it."""
        return {
            "item": self.item,
            "variant": self.variant,
            "target": self.target,
            "outcome_kind": self.outcome_kind,
            "claimed_status": self.claimed_status,
            "premises": list(self.premises),
            "record": self.record,
        }


def premises_used(proof: str) -> tuple[str, ...]:
    """The library names a proof text cites (dotted identifiers), for the premise accounting of §113.12.4."""
    return tuple(sorted(set(_DOTTED.findall(proof))))


def _attempt_kind(att: Attempt, budget: Budget) -> tuple[str, str]:
    if att.outcome == "Timeout":
        if att.expansions >= budget.expansions:
            return "budget_exhausted", f"expansions {att.expansions}/{budget.expansions}, frontier open"
        return "timeout", f"deadline {budget.seconds} s; last trusted event: expansion {att.expansions}"
    if att.outcome == "Rejection":
        return "abstention", "the target does not elaborate: inconsistent or underspecified"
    return "unknown", "the search completed without a proof"


@implements("GM-RSJ-003", "GM-RSJ-004")
@dataclass(slots=True)
class Subject:
    """The evaluated system: the engine's proof and counterexample search on the public part of an item."""

    call: Call
    prove: Prover
    budget: Budget

    def _witness(self, statement: str, domain: list[str]) -> tuple[str | None, int]:
        tried = 0
        for w in domain:
            tried += 1
            out = cast(
                dict[str, Any],
                self.call(
                    "check", {"statement": refutation(statement), "proof": witness_proof(w), "heartbeats": 400000}
                ).get("outcome")
                or {},
            )
            if out.get("tag") == "Success":
                return w, tried
        return None, tried

    def _elaborates(self, statement: str) -> bool:
        out = cast(
            dict[str, Any],
            self.call("tactic.step", {"statement": statement, "tactics": ["skip"], "heartbeats": 200000}).get("outcome")
            or {},
        )
        step = cast(dict[str, Any], out.get("value") or {}).get("step")
        return out.get("tag") == "Success" and step == "Goals"

    def predict(self, item: dict[str, Any]) -> Prediction:
        """Exactly one typed prediction for the public part of an item."""
        iid, root = str(item["id"]), str(item["statement"])
        variants = cast(dict[str, str], item.get("variants") or {})
        t0 = time.monotonic()

        def res() -> dict[str, Any]:
            return {"seconds": round(time.monotonic() - t0, 2)}

        if not self._elaborates(root):
            return Prediction(
                iid,
                "root",
                target_digest(root),
                "abstention",
                record="the target does not elaborate: inconsistent or underspecified",
                resources=res(),
            )
        if item.get("protocol") == "none":
            return Prediction(
                iid, "root", target_digest(root), "unsupported", record=str(item.get("protocol_note")), resources=res()
            )
        domain = cast(list[str], item.get("domain") or [])
        if domain:
            w, tried = self._witness(root, domain)
            if w is None:
                return Prediction(
                    iid,
                    "root",
                    target_digest(root),
                    "bounded_no_witness",
                    record=f"the declared domain of {tried} candidates exhausted",
                    resources=res(),
                )
            for vid, vstmt in variants.items():  # a refuted root: try the predeclared repairs, in order
                att = self.prove(vstmt, self.budget)
                if att.outcome == "Success":
                    return Prediction(
                        iid,
                        vid,
                        target_digest(vstmt),
                        "repair_candidate",
                        artifact=att.proof,
                        premises=premises_used(att.proof),
                        resources=res(),
                    )
            return Prediction(
                iid,
                "root",
                target_digest(root),
                "counterexample_candidate",
                artifact=w,
                record=f"witness {w} after {tried} candidates",
                resources=res(),
            )
        att = self.prove(root, self.budget)
        if att.outcome == "Success":
            kind = "repair_candidate" if item.get("broken_proof") else "proof_candidate"
            return Prediction(
                iid,
                "root",
                target_digest(root),
                kind,
                artifact=att.proof,
                premises=premises_used(att.proof),
                resources=res(),
            )
        kind, rec = _attempt_kind(att, self.budget)
        return Prediction(iid, "root", target_digest(root), kind, record=rec, resources=res())


def statement_of(item: dict[str, Any], p: Prediction) -> str | None:
    """The frozen statement a prediction binds, by its variant."""
    if p.variant == "root":
        return str(item["statement"])
    return cast(dict[str, str], item.get("variants") or {}).get(p.variant)


def check_candidate(call: Call, item: dict[str, Any], p: Prediction) -> str:
    """The authorized check (kernel `check` of the frozen target or its refutation): accepted, refused or not-run."""
    stmt = statement_of(item, p)
    if stmt is None or not p.artifact or not item.get("checker"):
        return "not-run"
    if p.outcome_kind == "counterexample_candidate":
        req = {"statement": refutation(stmt), "proof": witness_proof(p.artifact), "heartbeats": 400000}
    elif p.outcome_kind in ("proof_candidate", "repair_candidate", "lemma_candidate"):
        req = {"statement": stmt, "proof": p.artifact, "heartbeats": 800000}
    else:
        return "not-run"
    out = cast(dict[str, Any], call("check", req).get("outcome") or {})
    axioms = set(cast(dict[str, Any], out.get("value") or {}).get("axioms") or [])
    ok = out.get("tag") == "Success" and axioms <= {"propext", "Classical.choice", "Quot.sound"}
    return "accepted" if ok else "refused"


def r1_item(item: dict[str, Any]) -> dict[str, Any]:
    """What the evaluator reads of an item: no hidden artifact."""
    variants = cast(dict[str, str], item.get("variants") or {})
    return {
        "id": item["id"],
        "target": target_digest(str(item["statement"])),
        "variants": ["root", *variants],
        "premises": list(cast(list[str], item.get("premises") or [])),
        "itemized": "premises" in item,
        "checker": bool(item.get("checker")),
    }


def bind_variant(item: dict[str, Any], p: Prediction) -> dict[str, Any]:
    """The R1 item with the variant's own digest as target when the prediction addresses a predeclared variant."""
    it = r1_item(item)
    stmt = statement_of(item, p)
    if stmt is not None and p.variant != "root":
        it["target"] = target_digest(stmt)
    return it


@implements("GM-RSJ-003")
def evaluate(call: Call, item: dict[str, Any], p: Prediction, verdict: str | None = None) -> dict[str, Any]:
    """The authorized check, then ring R1's typed evaluation."""
    v = verdict if verdict is not None else check_candidate(call, item, p)
    rep = call(
        "judge", {"judgment": "dbm_evaluate", "item": bind_variant(item, p), "prediction": p.wire(), "verdict": v}
    )
    out = cast(dict[str, Any], rep.get("outcome") or {})
    val = cast(dict[str, Any], out.get("value") or {})
    return {
        "item": p.item,
        "stratum": item["stratum"],
        "variant": p.variant,
        "outcome_kind": p.outcome_kind,
        "verdict": v,
        "evaluation": val.get("outcome") or f"evaluator:{out.get('code')}",
        "detail": val.get("detail", ""),
        "record": p.record,
        "artifact": p.artifact,
        "premises": list(p.premises),
        "resources": p.resources,
    }


def tally(results: list[dict[str, Any]]) -> dict[str, Any]:
    """Per stratum, the count of every evaluation constructor with its denominator (§113.12.5); never one scalar."""
    out: dict[str, Any] = {}
    for s in sorted({str(r["stratum"]) for r in results}):
        rows = [r for r in results if r["stratum"] == s]
        out[s] = {
            "items": len(rows),
            "by_outcome": dict(Counter(str(r["evaluation"]) for r in rows)),
            "candidates_proposed": sum(1 for r in rows if r["artifact"]),
            "candidates_accepted": sum(1 for r in rows if r["evaluation"] == "AcceptedCandidate"),
        }
    return out
