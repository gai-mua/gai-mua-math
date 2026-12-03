"""M4-2: the tower as a pipeline on residue tasks (L0 site, L6 forcing and decomposition, L4 gluing).

The forcing judgment is the kernel's (`forcing_status`, `topForced_iff`): a mixed cover forces the top, a missing class
leaves its stage outside the support and is a certified forcing failure, and the gate authorizes the decomposition.
The gluing is replayed on the local receipts of the recorded M4-2 run of D1 at the small budget (the mixed cover
L6 produced: `1, 2 mod 3` directly, `0 mod 3` through its children modulo 9), and the kernel accepts the glued proof.
"""

from __future__ import annotations

from collections.abc import Iterator
from typing import Any

import pytest

from gaimua.attack.obstruction import CertifiedObstruction, certify
from gaimua.discover import tower
from gaimua.discover.trigger import Gate
from gaimua.kernel_client import KernelConfig, KernelProcess

pytestmark = pytest.mark.lean

MIXED = [[3, 0], [9, 1], [9, 4], [9, 7], [9, 2], [9, 5], [9, 8]]
D1 = tower.ResidueTask("n ^ 3 % 9 = 0 ∨ n ^ 3 % 9 = 1 ∨ n ^ 3 % 9 = 8", 9)
# the local receipts of out/m4/tower/D1-e8.json, as the local attack found them
RECEIPTS = {
    (3, 1): "by\n  intro n h\n  have m := h\n  simp [pow_succ, Int.add_emod, Int.mul_emod, h]\n  classical\n"
    "     have : n % 9 < 9 := Int.emod_lt n (by decide)\n     have : n % 9 > -9 := by omega\n"
    "     interval_cases h : n % 9 <;> simp_all",
    (3, 2): "by\n  intro n h\n  have := h\n  simp [pow_three, Int.add_emod, Int.mul_emod, this]\n  classical\n"
    "    have : n % 9 < 9 := Int.emod_lt _ (by norm_num)\n    have : n % 9 > -9 := by omega\n"
    "    interval_cases h : n % 9 <;> simp_all (config := {decide := true}) "
    "[Int.mul_emod, Int.add_emod, Int.emod_emod_of_dvd]",
    (9, 0): "by\n  intro n h\n  simp [pow_three, Int.mul_emod, h]",
    (9, 3): "by\n  intro n h\n  simp [pow_three, Int.mul_emod, Int.add_emod, h]",
    (9, 6): "by\n  intro n h\n  simp [pow_three, Int.add_emod, Int.mul_emod, h]",
}
COVERS = {
    (1, 0): "by\n  intro n\n  revert n\n  refine' fun i => by omega",
    (3, 0): "by\n  intro n h\n  have := h  <;> omega",
}


@pytest.fixture(scope="module")
def k() -> Iterator[KernelProcess]:
    cfg = KernelConfig(imports=("GaiMua", "Mathlib"), start_timeout_s=900, call_timeout_s=300)
    if not cfg.executable.is_file():
        pytest.skip("gaimua-kernel is not built")
    with KernelProcess(cfg) as kp:
        yield kp


def forcing(k: KernelProcess, chain: list[int], receipts: list[list[int]]) -> dict[str, Any]:
    return k.call("judge", {"judgment": "forcing_status", "chain": chain, "receipts": receipts}).result


@pytest.mark.requirement("GM-TGD-006")
def test_l0_builds_the_chain_of_the_task() -> None:
    assert tower.chain_of(9) == [1, 3, 9]
    assert tower.chain_of(12) == [1, 2, 4, 12]
    assert tower.children((3, 2), [1, 3, 9]) == [(9, 2), (9, 5), (9, 8)]
    assert tower.children((9, 2), [1, 3, 9]) == []


@pytest.mark.requirement("GM-TGD-006")
def test_a_mixed_cover_forces_the_top(k: KernelProcess) -> None:
    v = forcing(k, [1, 3, 9], MIXED)["outcome"]["value"]
    assert v["class"] == "forced"
    assert v["site"]["coverage_certificate"]["checker"] == "ALG-019"
    assert [1, 0] in v["support"]
    assert [3, 1] in v["support"]  # every child of 1 mod 3 has a receipt


@pytest.mark.requirement("GM-TGD-006")
def test_a_missing_class_is_a_certified_forcing_failure(k: KernelProcess) -> None:
    req = {"judgment": "forcing_status", "chain": [1, 3, 9], "receipts": MIXED[:-1]}
    rep = k.call("judge", req).result
    v = rep["outcome"]["value"]
    assert v["class"] == "forcing-failure"
    assert [3, 2] in v["unforced"]
    assert [9, 8] in v["unforced"]
    assert [3, 1] not in v["unforced"]
    ob = certify(req, rep)
    assert isinstance(ob, CertifiedObstruction)
    assert ob.kind == "forcing-failure"
    gate = Gate(lambda m, p: k.call(m, p).result)
    assert gate.authorize(ob, "decomposeBySupport").action == "decomposeBySupport"


@pytest.mark.requirement("GM-TGD-006")
def test_malformed_sites_are_refused(k: KernelProcess) -> None:
    assert forcing(k, [1, 4], [])["outcome"]["tag"] == "Rejection"  # 4 is not a prime step
    assert forcing(k, [1, 3, 9], [[5, 0]])["outcome"]["tag"] == "Rejection"  # not a stage
    assert forcing(k, [1, 2, 4, 8, 16], [])["outcome"]["tag"] == "Rejection"  # too large for the exact check


@pytest.mark.requirement("GM-TGD-006")
def test_l4_glues_the_mixed_cover_and_the_kernel_accepts(k: KernelProcess) -> None:
    run = tower.TowerRun(D1.statement, [1, 3, 9], receipts=dict(RECEIPTS), covers=dict(COVERS))
    proof = tower.glue(D1, run)
    rep = k.call("check", {"statement": D1.statement, "proof": proof, "heartbeats": 1600000}).result["outcome"]
    assert rep["tag"] == "Success", rep
    assert set(rep["value"]["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"}
    wrong = "by\n  intro n h\n  left\n  rfl"
    broken = tower.TowerRun(D1.statement, [1, 3, 9], receipts={**RECEIPTS, (9, 6): wrong}, covers=dict(COVERS))
    bad = k.call("check", {"statement": D1.statement, "proof": tower.glue(D1, broken), "heartbeats": 1600000})
    assert bad.result["outcome"]["tag"] != "Success"  # a false receipt does not glue
