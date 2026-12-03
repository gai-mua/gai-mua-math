"""Chapter 75 through the kernel: the conformance tests T-CJG-001 to T-CJG-014 (`judge cjg_*`)."""

from __future__ import annotations

from collections.abc import Iterator
from typing import Any

import pytest

from gaimua.kernel_client import KernelConfig, KernelProcess

pytestmark = pytest.mark.lean

OBS: dict[str, Any] = {
    "target": "t", "operation": "glue", "objects": ["D"], "environment": "kernel", "witness": "w",
    "kind": "nonzero-defect", "force": "refutes-route-only", "faithful": True, "semantics_digest": "t",
}  # fmt: skip
CAND: dict[str, Any] = {
    "derivation": "grammatical", "reported_supported": False, "completeness": False, "implications": [],
    "transform": "restrict-class", "scope": ["finite-fields"], "formal": "∀ q, ...", "obligation": "",
    "dispatched": True,
}  # fmt: skip
FALS = {"class": "small-model-search", "bound": "q ≤ 9", "checker": "kernel", "faithfulness": "exact",
        "semantics": "a replayed refutation defeats"}  # fmt: skip


@pytest.fixture(scope="module")
def k() -> Iterator[KernelProcess]:
    cfg = KernelConfig()
    if not cfg.executable.is_file():
        pytest.skip("gaimua-kernel is not built")
    with KernelProcess(cfg) as kp:
        yield kp


def judge(k: KernelProcess, **p: Any) -> dict[str, Any]:
    return k.call("judge", p).result["outcome"]


def code(k: KernelProcess, **p: Any) -> str:
    return str(judge(k, **p).get("code", ""))


@pytest.mark.requirement("GM-RMD-032", "GM-RMD-033", "GM-RMD-034")
def test_input_controls(k: KernelProcess) -> None:
    assert code(k, judgment="cjg_infer", claim="missing-hypothesis") == "F-CJG-FORBIDDEN-TRANSFORM"
    assert code(k, judgment="cjg_infer", claim="negation") == "F-CJG-FORBIDDEN-TRANSFORM"
    o = {"judgment": "cjg_obstruction", "locked_target": "t"}
    assert judge(k, **o, obstruction=OBS)["tag"] == "Success"
    assert code(k, **o, obstruction={**OBS, "kind": "the prover got stuck"}) == "F-CJG-UNTYPED-OBSTRUCTION"
    assert code(k, **o, obstruction={**OBS, "faithful": False}) == "F-CJG-UNFAITHFUL-WITNESS"
    assert code(k, **o, obstruction={**OBS, "semantics_digest": "other coefficients"}) == "F-CJG-TARGET-DIGEST-MISMATCH"


@pytest.mark.requirement("GM-RMD-035", "GM-RMD-036", "GM-RMD-037", "GM-RMD-038", "GM-RMD-039")
def test_candidate_controls(k: KernelProcess) -> None:
    c = {"judgment": "cjg_candidate", "authorised": ["finite-fields"]}
    assert judge(k, **c, candidate=CAND)["tag"] == "Success"
    assert code(k, **c, candidate={**CAND, "reported_supported": True}) == "F-CJG-FORBIDDEN-TRANSFORM"
    one_side = {**CAND, "completeness": True, "implications": [{"direction": "⇒", "falsifiers": ["f"]}]}
    assert code(k, **c, candidate=one_side) == "F-CJG-MISSING-FALSIFIER"
    assert code(k, **c, candidate={**CAND, "transform": "equality-to-isomorphism"}) == "F-CJG-FORBIDDEN-TRANSFORM"
    assert code(k, **c, candidate={**CAND, "scope": ["all-fields"]}) == "F-CJG-SCOPE-INFLATION"
    assert code(k, **c, candidate={**CAND, "formal": ""}) == "F-CJG-ILL-TYPED-CANDIDATE"
    f = {"judgment": "cjg_falsifiers", "applicable": ["small-model-search"]}
    assert code(k, **f, falsifiers=[]) == "F-CJG-MISSING-FALSIFIER"
    assert code(k, **f, falsifiers=[{**FALS, "checker": ""}]) == "F-CJG-MISSING-FALSIFIER"
    assert judge(k, **f, falsifiers=[FALS])["tag"] == "Success"


@pytest.mark.requirement("GM-RMD-040", "GM-RMD-041")
def test_outcomes_and_ranking(k: KernelProcess) -> None:
    o = {"judgment": "cjg_outcomes", "rank": 3}
    removed = judge(k, **o, outcomes=["no-refutation-within-bound", "replayed-refutation"], reading="investigation")
    assert removed["value"]["standing"] == "removed"
    many = ["no-refutation-within-bound"] * 50
    assert judge(k, **o, outcomes=many, reading="investigation")["value"]["standing"] == "live"
    assert code(k, **o, outcomes=many, reading="supported") == "F-CJG-ABSENCE-AS-SUPPORT"
    assert code(k, **o, outcomes=["replayed-refutation"], reading="ranked-lower") == "F-CJG-REFUTED-RETAINED"
    for ground in ("frequency", "agreement", "linguistic-novelty"):
        assert code(k, judgment="cjg_status", ground=ground) == "F-CJG-FREQUENCY-AS-STATUS"


@pytest.mark.requirement("GM-RMD-042", "GM-RMD-043", "GM-RMD-044", "GM-RMD-045")
def test_package_promotion_novelty(k: KernelProcess) -> None:
    s = {"judgment": "cjg_seal", "partial_outcomes": ["timeout"]}
    sealed = judge(k, **s, exhausted=False, exhausted_stage="")["value"]
    assert (sealed["status"], sealed["proof_receipt_ref"], sealed["promotion_eligible"]) == (
        "research-candidate",
        None,
        False,
    )
    assert code(k, **s, exhausted=True, exhausted_stage="falsifiers") == "F-CJG-PARTIAL-AS-COMPLETE"
    assert judge(k, **s, exhausted=True, exhausted_stage="falsifiers", unexamined=7)["value"]["unexamined"] == 7
    assert code(k, **s, exhausted=False, exhausted_stage="", proof_receipt="producer") == "F-CJG-RECEIPT-IMITATED"
    p = {"judgment": "cjg_promote", "links": ["research-candidate"]}
    assert code(k, **p, substitutes=["falsifier-survival"]) == "F-CJG-ABSENCE-AS-SUPPORT"
    assert code(k, **p, substitutes=["agent-agreement"]) == "F-CJG-FREQUENCY-AS-STATUS"
    assert code(k, **p, substitutes=[]) == "F-GAT-EVIDENCE-ABSENT"
    n = {"judgment": "cjg_novelty", "coverage_complete": False}
    assert judge(k, **n, potential_equivalent="Thm X", claim_new=True)["value"]["novelty"] == "obligation"
    assert code(k, **n, claim_new=True) == "F-CJG-CORPUS-INCOMPLETENESS"
    assert judge(k, **n, claim_new=False)["value"]["novelty"] == "open"
    bad = {"judgment": "cjg_path", "path": ["OBSTRUCTIONS_REPLAYED", "CANDIDATES_GENERATED"]}
    assert code(k, **bad) == "F-GAT-TRANSITION-UNNAMED"
