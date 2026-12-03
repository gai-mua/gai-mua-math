"""Part VII Chapters 56 and 66 through the Lean kernel: the contract register, classes, the outcome envelope."""

from __future__ import annotations

import json
from pathlib import Path
from typing import Any

import pytest

from gaimua import outcome
from gaimua.kernel_client import KernelProcess

pytestmark = pytest.mark.lean
PROJECT = Path(__file__).resolve().parents[2]
CONTRACTS: list[dict[str, Any]] = json.loads((PROJECT / "work" / "m2" / "contracts.json").read_text(encoding="utf-8"))[
    "contracts"
]
BINDINGS: dict[str, str] = {c["id"]: c["implemented_by"] for c in CONTRACTS if c["implemented_by"]}


def ok(o: outcome.Outcome) -> Any:
    assert isinstance(o, outcome.Success), o
    return o.value


def refused(o: outcome.Outcome, code: str) -> outcome.Rejection:
    assert isinstance(o, outcome.Rejection), o
    assert o.code == code, o
    return o


def claims() -> list[dict[str, str]]:
    return [{"id": a["id"], "status": "implemented" if a["id"] in BINDINGS else "absent"} for a in CONTRACTS]


@pytest.mark.requirement("GM-ALG-001")
def test_t_mth_005(kernel: KernelProcess) -> None:
    for via in ("runtime-flag", "producer-annotation"):
        o = refused(kernel.judge("contract_class", id="ALG-025", via=via, requested="ALG-E"), "F-ALG-CLASS-MUTATED")
        assert "ALG-H" in o.detail
    for a in CONTRACTS:
        assert ok(kernel.judge("contract", id=a["id"]))["class"] == a["class_code"]


@pytest.mark.requirement("GM-ALG-017")
def test_t_alg_014(kernel: KernelProcess) -> None:
    for act in ("execute", "verify", "promote"):
        refused(kernel.judge("registry", act=act), "F-ALG-REGISTRY-EXECUTES")
    v = ok(kernel.judge("registry", act="snapshot"))
    assert v["contracts"] == 126
    assert len(v["unimplemented"]) == 126 - len(BINDINGS)


@pytest.mark.requirement("GM-ALG-020")
def test_t_alg_017(kernel: KernelProcess) -> None:
    c = claims()
    ok(kernel.judge("conformance", claims=c))
    unbound = next(x for x in c if x["status"] == "absent")
    o = refused(kernel.judge("conformance", claims=[x for x in c if x is not unbound]), "F-DER-STATUS-UNDECLARED")
    assert unbound["id"] in o.detail
    v = ok(kernel.judge("contract", id=unbound["id"]))
    assert v["implementation"] == {"status": "absent", "declared": True}


@pytest.mark.requirement("GM-ALG-136")
def test_t_der_014(kernel: KernelProcess) -> None:
    c = claims()
    research = next(a["id"] for a in CONTRACTS if a["class_code"] == "ALG-R")
    flipped = [{**x, "status": "implemented"} if x["id"] == research else x for x in c]
    refused(kernel.judge("conformance", claims=flipped), "F-DER-RESEARCH-IMPLEMENTED")
    absent = next(x["id"] for x in c if x["status"] == "absent" and x["id"] != research)
    overclaim = [{**x, "status": "implemented"} if x["id"] == absent else x for x in c]
    refused(kernel.judge("conformance", claims=overclaim), "F-ALG-BINDING-OMITTED")
    refused(kernel.judge("conformance", claims=[*c, {"id": "ALG-127", "status": "absent"}]), "F-DER-STATUS-UNDECLARED")


H = "a" * 64


@pytest.mark.requirement("GM-ALG-009")
def test_t_alg_006(kernel: KernelProcess) -> None:
    good: dict[str, Any] = {
        "kind": "Success",
        "contract_id": "ALG-021",
        "class_tag": "ALG-E",
        "postcondition": "matching-family uniqueness on the supplied site",
        "witnesses_or_residuals": [],
        "input_hash": H,
        "contract_hash": H,
        "trace": ["census"],
    }
    ok(kernel.judge("contract_envelope", subject=good))
    for f in ("trace", "input_hash", "contract_hash", "postcondition"):
        o = refused(
            kernel.judge("contract_envelope", subject={k: v for k, v in good.items() if k != f}),
            "F-ALG-EVIDENCE-ABSENT",
        )
        assert o.field == f


@pytest.mark.requirement("GM-ALG-010")
def test_t_alg_007_envelope(kernel: KernelProcess) -> None:
    f: dict[str, Any] = {"kind": "Failure", "contract_id": "ALG-019", "class_tag": "ALG-E"}
    refused(kernel.judge("contract_envelope", subject=f), "F-ALG-SILENT-FALLBACK")
    ok(kernel.judge("contract_envelope", subject={**f, "violated_predicate": "stability", "last_valid_state": {}}))


@pytest.mark.requirement("GM-ALG-011")
def test_t_alg_008_envelope(kernel: KernelProcess) -> None:
    a: dict[str, Any] = {"kind": "Abstain", "contract_id": "ALG-025", "class_tag": "ALG-H", "reason": "budget"}
    refused(kernel.judge("contract_envelope", subject=a), "F-ALG-ABSTENTION-AS-FALSE")
    ok(kernel.judge("contract_envelope", subject={**a, "budget_record": {"used": 10}, "open_obligation": "o:1"}))


@pytest.mark.requirement("GM-ALG-016")
def test_t_alg_013(kernel: KernelProcess) -> None:
    good: dict[str, Any] = {
        "kind": "Abstain",
        "contract_id": "ALG-025",
        "class_tag": "ALG-H",
        "reason": "budget",
        "budget_record": {},
        "open_obligation": "o:1",
    }
    ok(kernel.judge("contract_envelope", subject=good))
    o = refused(kernel.judge("contract_envelope", subject={**good, "class_tag": "ALG-E"}), "F-ALG-CLASS-MUTATED")
    assert o.field == "class_tag"
    o = refused(kernel.judge("contract_envelope", subject={**good, "budget_record": None}), "F-ALG-ABSTENTION-AS-FALSE")
    assert o.field == "budget_record"
