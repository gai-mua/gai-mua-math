"""M3-2, Chapter 46: GRA, the source-audited research lane (T-GRA-001 to T-GRA-011).

Normalisation is checked against NFC over the pinned Unicode tables in ring R1 (`GaiMua.Unicode.nfc`); printed page
coordinates are checked against the page table of the witness (here the printed labels of [S01, Vol. III,
pp. 8476-8480], the pages of Chapter 26 in the locked corpus).
"""

from __future__ import annotations

from typing import Any

import pytest

from gaimua import outcome
from gaimua.kernel_client import KernelProcess

pytestmark = pytest.mark.lean


def ok(o: outcome.Outcome) -> Any:
    assert isinstance(o, outcome.Success), o
    return o.value


def refused(o: outcome.Outcome, code: str) -> outcome.Rejection:
    assert isinstance(o, outcome.Rejection), o
    assert o.code == code, o
    return o


@pytest.mark.requirement("GM-GRA-001")
def test_t_gra_001(kernel: KernelProcess) -> None:
    refused(kernel.judge("gra_output", status="E"), "F-GRA-CEILING-EXCEEDED")
    ok(kernel.judge("gra_output", status="S"))
    ok(kernel.judge("gra_output", status="E", independent_evidence="receipt:chapter-27-migration"))
    refused(kernel.judge("gra_output", status="R"), "F-GRA-CEILING-EXCEEDED")


@pytest.mark.requirement("GM-GRA-002")
def test_t_gra_002(kernel: KernelProcess) -> None:
    refused(
        kernel.judge("gra_retrieved", locator="[S01, Vol. III, p. 8477]", admitted_as="applicability"),
        "F-GRA-RELEVANCE-AS-TRUTH",
    )
    ok(kernel.judge("gra_retrieved", locator="[S01, Vol. III, p. 8477]", admitted_as="candidate-evidence"))
    refused(kernel.judge("gra_retrieved", locator="", admitted_as="candidate-evidence"), "F-GRA-RELEVANCE-AS-TRUTH")


@pytest.mark.requirement("GM-GRA-003")
def test_t_gra_003(kernel: KernelProcess) -> None:
    math = "\U0001d465 + \U0001d466"  # mathematical italic x and y
    ok(kernel.judge("gra_normalise", original=math, normalised=math, policy="NFC"))
    ok(kernel.judge("gra_normalise", original="é", normalised="é", policy="NFC"))
    refused(
        kernel.judge("gra_normalise", original=math, normalised="x + y", policy="NFC"), "F-GRA-NORMALISATION-ALTERS"
    )
    refused(
        kernel.judge("gra_normalise", original=math, normalised="x + y", policy="NFKC"), "F-GRA-NORMALISATION-ALTERS"
    )
    refused(kernel.judge("gra_normalise", normalised=math, policy="NFC"), "F-GRA-ORIGINAL-REPLACED")


CHAPTER_26 = ["8476", "8477", "8478", "8479", "8480"]


@pytest.mark.requirement("GM-GRA-004")
def test_t_gra_004(kernel: KernelProcess) -> None:
    refused(
        kernel.judge("gra_coordinate", page_labels=CHAPTER_26, coordinate={"digital": 8477}), "F-GRA-COORDINATE-DIGITAL"
    )
    ok(kernel.judge("gra_coordinate", page_labels=CHAPTER_26, coordinate={"printed": "8477"}))
    refused(
        kernel.judge("gra_coordinate", page_labels=CHAPTER_26, coordinate={"printed": "9000"}),
        "F-GRA-COORDINATE-DIGITAL",
    )


@pytest.mark.requirement("GM-GRA-005")
def test_t_gra_005(kernel: KernelProcess) -> None:
    steps = [("source-fact", []), ("interpretation", ["fact:1"]), ("later-realisation", []), ("open-question", [])]
    for kind, facts in steps:
        ok(kernel.judge("gra_entry", entry_kind=kind, ledger=kind, supporting_facts=facts))
    refused(
        kernel.judge("gra_entry", entry_kind="interpretation", ledger="source-fact", supporting_facts=["fact:1"]),
        "F-GRA-LEDGERS-MERGED",
    )
    refused(kernel.judge("gra_entry", entry_kind="interpretation", ledger="interpretation"), "F-GRA-LEDGERS-MERGED")


@pytest.mark.requirement("GM-GRA-006")
def test_t_gra_006(kernel: KernelProcess) -> None:
    refused(kernel.judge("gra_path_conclusion", edges=3), "F-GRA-PATH-AS-PROOF")
    ok(kernel.judge("gra_edge", relation="reformulates", ledger="later-realisation", conclusion_effect="None"))
    refused(
        kernel.judge("gra_edge", relation="influenced", ledger="interpretation", conclusion_effect="None"),
        "F-GRA-EDGE-UNTYPED",
    )
    refused(kernel.judge("gra_edge", relation="reformulates", conclusion_effect="None"), "F-GRA-EDGE-UNTYPED")


@pytest.mark.requirement("GM-GRA-007")
def test_t_gra_007(kernel: KernelProcess) -> None:
    refused(kernel.judge("gra_corroborate", basis="agreement-with-retrieved"), "F-GRA-CORROBORATION-AS-EVIDENCE")
    refused(kernel.judge("gra_disagreement", resolved_by="GRA"), "F-GRA-LANE-ADJUDICATES")
    ok(kernel.judge("gra_disagreement", resolved_by="migration-gate"))


@pytest.mark.requirement("GM-GRA-008")
def test_t_gra_008(kernel: KernelProcess) -> None:
    refused(kernel.judge("gra_operator", tests_run=["boundary-type"], evidence="tests"), "F-GRA-LINEAGE-INFERRED")
    refused(
        kernel.judge("gra_operator", tests_run=["boundary-type", "invariant-mutation"], evidence="fork-record"),
        "F-GRA-LINEAGE-INFERRED",
    )
    ok(kernel.judge("gra_operator", tests_run=["boundary-type", "invariant-mutation"], evidence="tests"))


LAYER = {
    "policy": "policy:ocr-1",
    "producer": "extractor:1",
    "validation": "reviewed",
    "uncertainty": "low",
    "loss": "ligatures",
}


@pytest.mark.requirement("GM-GRA-009")
def test_t_gra_009(kernel: KernelProcess) -> None:
    ok(kernel.judge("gra_layer", kind="reviewed-transcription", parent_kind="raw-extraction", **LAYER))
    refused(
        kernel.judge("gra_layer", kind="raw-extraction", parent_kind="reviewed-transcription", **LAYER),
        "F-GRA-LAYERS-COLLAPSED",
    )
    refused(
        kernel.judge(
            "gra_layer", kind="normalized-record", parent_kind="reviewed-transcription", **{**LAYER, "loss": ""}
        ),
        "F-GRA-LAYERS-COLLAPSED",
    )


EVENT = {
    "locators": ["[S01, Vol. III, p. 8648]"],
    "before": "config:before",
    "after": "config:after",
    "signature": "localization",
    "method": "extractor:1",
    "readings": 1,
    "recorded_as": "event",
    "destination": "review-queue",
}


@pytest.mark.requirement("GM-GRA-010")
def test_t_gra_010(kernel: KernelProcess) -> None:
    ok(kernel.judge("gra_event", event=EVENT))
    refused(kernel.judge("gra_event", event={**EVENT, "readings": 2}), "F-GRA-EVENT-UNBOUND")
    ok(kernel.judge("gra_event", event={**EVENT, "readings": 2, "recorded_as": "ambiguous"}))
    refused(kernel.judge("gra_event", event={**EVENT, "destination": "research-graph"}), "F-GRA-EVENT-UNBOUND")


def lineage(src: str, tgt: str, **kw: str) -> dict[str, str]:
    return {
        "src": src,
        "tgt": tgt,
        "kind": "mathematical-dependence",
        "basis": "cited-proof",
        "record": f"rec:{src}",
        **kw,
    }


@pytest.mark.requirement("GM-GRA-011")
def test_t_gra_011(kernel: KernelProcess) -> None:
    refused(kernel.judge("gra_lineage", edge=lineage("a", "b", kind="influenced")), "F-GRA-LINEAGE-INFERRED")
    refused(kernel.judge("gra_lineage", edge=lineage("a", "b", basis="chronology")), "F-GRA-LINEAGE-INFERRED")
    ok(kernel.judge("gra_path", path=[lineage("a", "b"), lineage("b", "c")]))
    refused(kernel.judge("gra_path", path=[lineage("a", "b"), lineage("x", "c")]), "F-GRA-LINEAGE-INFERRED")
    refused(
        kernel.judge("gra_path", path=[lineage("a", "b"), lineage("b", "c", basis="shared-terminology")]),
        "F-GRA-LINEAGE-INFERRED",
    )
