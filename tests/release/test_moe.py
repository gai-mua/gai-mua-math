"""Topos-MoE in GAI-MUA Math 1.0 (Chapter 35; RELEASE-PLAN.md E4): declarations, coverage, records, routing."""

from __future__ import annotations

import copy
from typing import Any

import pytest

from gaimua.discover import moe
from gaimua.kernel_client import KernelProcess


def _call(kernel: KernelProcess) -> Any:
    return lambda m, p: kernel.call(m, p).result


@pytest.mark.lean
@pytest.mark.requirement("GM-TOP-136", "GM-TOP-137", "GM-MAT-001")
def test_declarations_admitted_by_the_kernel(kernel: KernelProcess) -> None:
    out = moe.check_declarations(_call(kernel), moe.load_experts())
    assert [d["expert"] for d in out] == ["E0", "E3", "E2"]
    assert all(d["competence_region"] == d["expert_subtopos"] == "Success" for d in out)


@pytest.mark.lean
@pytest.mark.requirement("GM-TOP-136", "GM-MAT-001")
def test_region_not_down_closed_refused(kernel: KernelProcess) -> None:
    decl = copy.deepcopy(moe.load_experts())
    decl["experts"][1]["region"] = [1]  # E3 without class 0: not down-closed, not a subterminal object
    with pytest.raises(ValueError, match="E3"):
        moe.check_declarations(_call(kernel), decl)


@pytest.mark.requirement("GM-TOP-142", "GM-MAT-002")
def test_selection_is_decided_by_the_regions() -> None:
    decl = moe.load_experts()
    assert moe.select(decl, {0, 1}, {"E0", "E3"}) == (["E0", "E3"], True, [])
    assert moe.select(decl, {0}, {"E0", "E3"}) == (["E0"], True, [])
    # without E3, class 1 is uncovered: the family is not admitted, whatever an expert might score
    assert moe.select(decl, {0, 1}, {"E0"}) == (["E0"], False, [1])
    # unrouted experts never enter a family
    assert moe.select(decl, {0, 1, 2}, {"E0", "E5", "E4"}) == (["E0"], False, [1, 2])


@pytest.mark.lean
@pytest.mark.requirement("GM-TOP-142", "GM-TOP-143", "GM-TOP-151", "GM-TOP-153", "GM-MAT-004")
def test_records_accepted_by_the_kernel(kernel: KernelProcess) -> None:
    call = _call(kernel)
    decl = moe.load_experts()
    fam = moe.routed_family(decl, ["E2", "E0", "E3"], sufficient=True)
    assert fam["objective_value"] == 21
    assert moe.record_verdict(call, "RoutedFamily", fam) == "Success"
    pieces = [{"goal": "g0"}, {"goal": "g1"}]
    glue = moe.gluing_record(pieces, "by\n  simp", accepted=True)
    assert glue["class_status"] == "Reported"
    assert moe.record_verdict(call, "ExpertGluingRecord", glue) == "Success"
    assert moe.gluing_record(pieces[:1], None, accepted=False)["class_status"] == "NoEdges"
    bad = {k: v for k, v in fam.items() if k != "sufficiency"}
    assert moe.record_verdict(call, "RoutedFamily", bad).startswith("Refused")
    no_link = {k: v for k, v in glue.items() if k != "combine_link"}
    assert moe.record_verdict(call, "ExpertGluingRecord", no_link).startswith("Refused")


@pytest.mark.lean
@pytest.mark.requirement("GM-TOP-142", "GM-TOP-151", "GM-MAT-003", "GM-MAT-004")
def test_prove_routes_a_closable_statement_to_e0() -> None:
    r = moe.prove("2 + 2 = 4", use_models=False, kernels=1)
    assert r.proved
    assert r.by[0]["expert"] == "E0"
    assert r.routed_family is not None
    assert r.routed_family["selected"] == ["E0"]
    assert r.verdicts == {"RoutedFamily": "Success", "ExpertGluingRecord": "Success"}
    assert r.gluing is not None
    assert r.gluing["class_status"] == "NoEdges"


@pytest.mark.lean
@pytest.mark.requirement("GM-TOP-142", "GM-MAT-002")
def test_prove_without_models_reports_the_uncovered_class() -> None:
    r = moe.prove("∀ n : ℕ, 2 ≤ n → ∃ p, Nat.Prime p ∧ n < p ∧ p < 2 * n", use_models=False, kernels=1)
    assert not r.proved
    assert r.obstruction is not None
    assert r.obstruction["code"] == "F-MOE-NOT-COVERING"
    assert r.routed_family is not None
    assert r.routed_family["sufficiency"] == "NotCovering"
    assert r.verdicts["RoutedFamily"] == "Success"
