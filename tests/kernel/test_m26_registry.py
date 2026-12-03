"""M2.6-2, the method calculus (E1, E8): registry, substitute search, role gaps, the toy-model-first protocol.

Every instance is assembled from registry entries by the search of ring R2 and checked by the kernel; every gap,
plan and start decision is a judgment of ring R1 (`method.gap`). Python only calls and records.
"""

from __future__ import annotations

from typing import Any

import pytest

from gaimua import outcome
from gaimua.kernel_client import KernelProcess
from gaimua.method import MethodClient, load, run_toy_first

pytestmark = pytest.mark.lean

REG = load()
ADMITTED = {"propext", "Classical.choice", "Quot.sound"}


@pytest.fixture(scope="module")
def method(kernel: KernelProcess) -> MethodClient:
    return MethodClient(kernel)


def raw(reply: Any) -> dict[str, Any]:
    return reply.result["outcome"]


@pytest.mark.requirement("GM-MCL-004")
def test_registry_is_the_kernel_export(method: MethodClient) -> None:
    lib = method.library().outcome
    assert isinstance(lib, outcome.Success), lib
    assert lib.value == REG.raw
    assert len(REG.skeletons) == 17
    # four families proved in M2.6, four in M3 (GaiMua.Core.Method.Families.Proved), five in M4.5 and three for route M
    assert {s.family for s in REG.skeletons if s.proved} == {
        "AuxFunction",
        "Amplify",
        "Positivity",
        "Bootstrap",
        "LocalGlobal",
        "Density",
        "Pigeonhole",
        "Compactness",
        "EffectiveModule",
        "Involution",
        "Landau",
        "Chain",
        "Integrality",
        "Domination",
        "Lift",
        "Window",
    }


@pytest.mark.requirement("GM-MCL-004")
def test_entry_well_formedness_decided(kernel: KernelProcess) -> None:
    good = '⟨"w", "positivity.binary-form", "positive-form", "s", .proof, "c", ["p"], "[Ext:K]"⟩'
    for entry, verdict in (
        (good, "true"),
        ('⟨"w", "positivity.binary-form", "no-such-role", "s", .proof, "c", ["p"], "[Ext:K]"⟩', "false"),
        ('⟨"w", "aux-function.linear", "vanishing", "s", .literature, "c", ["p"], "[Ext:K]"⟩', "false"),
        ('⟨"w", "positivity.binary-form", "positive-form", "s", .proof, "c", [], "[Ext:K]"⟩', "false"),
        ('⟨"w", "no-such-skeleton", "positive-form", "s", .proof, "c", ["p"], "[Ext:K]"⟩', "false"),
    ):
        stmt = f"GaiMua.Method.entryOk GaiMua.Method.Library.all ({entry} : GaiMua.Method.Entry) = {verdict}"
        r = kernel.call("check", {"statement": stmt, "proof": "by decide", "heartbeats": 400000})
        assert isinstance(r.outcome, outcome.Success), (entry, r.outcome)


COMPLETE = [b for b in REG.bindings if REG.combinations(b.world, b.skeleton) > 0]


@pytest.mark.requirement("GM-MCL-002", "GM-MCL-006")
@pytest.mark.parametrize("binding", COMPLETE, ids=[f"{b.skeleton}@{b.world}" for b in COMPLETE])
def test_every_binding_kernel_checked(method: MethodClient, binding: Any) -> None:
    o = method.check(binding.skeleton, binding.world, budget=4).outcome
    assert isinstance(o, outcome.Success), o
    v = o.value
    assert v["status"] == "E"
    assert set(v["axioms"]) <= ADMITTED
    roles = [r.name for r in REG.skeleton(binding.skeleton).roles]
    assert [e["role"] for e in v["entries"]] == roles
    assert all(e["world"] == binding.world for e in v["entries"])


@pytest.mark.requirement("GM-MCL-002")
def test_forged_registry_certificate_refused(method: MethodClient) -> None:
    # the certificate of the positive form for another pair of sequences does not certify this instance
    r = method.check(
        "positivity.binary-form",
        "real-finite-sums",
        certificates=["GaiMua.Method.Instances.cs_form_nonneg ![1, 2, 3] ![4, 5, 7]", "rfl"],
    )
    o = raw(r)
    assert (o["tag"], o["code"]) == ("Rejection", "F-MCL-CERTIFICATE-REFUSED")
    assert o["trace"][0]["code"] == "F-KRN-ELABORATION-FAILED"
    short = raw(method.check("positivity.binary-form", "real-finite-sums", certificates=["rfl"]))
    assert short["code"] == "F-MCL-ROLE-UNFILLED"


@pytest.mark.requirement("GM-MCL-001", "GM-MCL-005")
@pytest.mark.parametrize("skeleton", ["pigeonhole.siegel", "local-global.descent", "density.increment"])
def test_proved_family_without_entries(method: MethodClient, skeleton: str) -> None:
    # proved in M3, so the soundness gate passes; the world has no entry for the roles, which are reported as gaps
    o = raw(method.check(skeleton, "real-line"))
    assert (o["tag"], o["code"]) == ("Rejection", "F-MCL-ROLE-UNFILLED")
    assert [g["role"] for g in o["gaps"]] == [r.name for r in REG.skeleton(skeleton).roles]


@pytest.mark.requirement("GM-MCL-005")
def test_deleted_entry_reports_its_gap(method: MethodClient) -> None:
    g = method.gap("amplify.tensor-power", "real-matrices", without=[("real-matrices", "single-bound")]).outcome
    assert isinstance(g, outcome.Success), g
    (gap,) = g.value["gaps"]
    assert (gap["role"], gap["world"], gap["skeleton"]) == ("single-bound", "real-matrices", "amplify.tensor-power")
    assert gap["interface"] == REG.skeleton("amplify.tensor-power").roles[2].interface
    assert [p["role"] for p in g.value["plan"]] == [r.name for r in REG.skeleton("amplify.tensor-power").roles]
    o = raw(method.check("amplify.tensor-power", "real-matrices", without=[("real-matrices", "single-bound")]))
    assert (o["code"], [x["role"] for x in o["gaps"]]) == ("F-MCL-ROLE-UNFILLED", ["single-bound"])


@pytest.mark.requirement("GM-MCL-005")
def test_gap_triggers_a_rising_sea_event(kernel: KernelProcess, method: MethodClient) -> None:
    # Weil's positivity has a stand-in for every role over F_5 and lacks the positive form over Q
    assert method.gap("positivity.binary-form", "curve-over-F5").outcome.value["complete"] is True  # type: ignore[union-attr]
    g = method.gap("positivity.binary-form", "number-field-Q").outcome
    assert isinstance(g, outcome.Success), g
    (gap,) = g.value["gaps"]
    assert gap["role"] == "positive-form"
    frozen = kernel.judge("rs_freeze", manifest=gap["rising_sea_manifest"])
    assert isinstance(frozen, outcome.Success), frozen


@pytest.mark.requirement("GM-MCL-008", "GM-MCL-009")
def test_toy_first_campaign(method: MethodClient) -> None:
    rec = run_toy_first(method, "positivity.binary-form", "real-finite-sums", "number-field-Q")
    assert rec.toy["tag"] == "Success"
    assert rec.started
    assert {t["role"]: t["migration"] for t in rec.transfer} == {
        "positive-form": "gap",
        "measured-quantity": "substitute",
    }
    assert rec.target_stage["code"] == "F-MCL-ROLE-UNFILLED"
    assert [g["role"] for g in rec.gaps] == ["positive-form"]


@pytest.mark.requirement("GM-MCL-008")
def test_campaign_start_refused(method: MethodClient) -> None:
    def decision(**kw: Any) -> dict[str, Any]:
        return method.gap("amplify.tensor-power", "real-line", **kw).outcome.value["may_start"]  # type: ignore[union-attr]

    assert decision(toy_world="real-matrices", toy_receipt="")["code"] == "F-MCL-TOY-STAGE-MISSING"
    assert decision(toy_world="real-line", toy_receipt="r")["code"] == "F-MCL-TOY-STAGE-MISSING"  # not a toy world
    gappy = decision(toy_world="real-matrices", toy_receipt="r", without=[("real-matrices", "single-bound")])
    assert gappy["code"] == "F-MCL-TOY-STAGE-MISSING"
    assert decision(toy_world="real-matrices", toy_receipt="r") == {"decision": "start"}
    # proved in M3, the pigeonhole family passes the soundness gate and stops at its toy stage, which has no entries
    assert (
        method.gap("pigeonhole.siegel", "real-line", toy_world="real-matrices", toy_receipt="r").outcome.value[  # type: ignore[union-attr]
            "may_start"
        ]["code"]
        == "F-MCL-TOY-STAGE-MISSING"
    )


@pytest.mark.requirement("GM-MCL-009")
def test_transfer_plan_direct(method: MethodClient) -> None:
    # the same stand-in registered in both worlds migrates directly
    g = method.gap("bootstrap.discrete", "real-line", toy_world="real-line", toy_receipt="r").outcome
    assert isinstance(g, outcome.Success), g
    assert {t["migration"] for t in g.value["transfer"]} == {"direct"}
