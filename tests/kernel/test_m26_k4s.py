"""Campaign K4-S (M2.6-7, the breakthrough line): the path quadric, kernel-checked statement by statement.

Each statement below is the theorem's type written out; the kernel elaborates it, replays the proof and compares the
two, so a theorem that proved something weaker would fail here. The finite instances are certified by the kernel at
build time (`GaiMua.Core.Campaigns.K4SInstances`) and their table is rerun by `tools/campaign_tables.py --check`.
"""

from __future__ import annotations

import json
from pathlib import Path

import pytest

from gaimua import outcome
from gaimua.kernel_client import KernelProcess

pytestmark = pytest.mark.lean

K = "GaiMua.Campaigns.K4S"
P = "{q : ℕ} [Fact q.Prime]"
LEDGER = Path(__file__).resolve().parents[2] / "campaigns" / "K4S" / "LEDGER.json"
STATEMENTS = {
    "identity": (
        f"∀ {P} (t : ZMod q → ℂ) (k : ℕ), (q : ℂ) * {K}.N t k = {K}.M t ^ (k + 1) + {K}.R t k",
        f"fun t k => {K}.identity t k",
    ),
    "K_parseval": (
        f"∀ {P} (h : ZMod q), h ≠ 0 → ∀ v : ZMod q → ℂ, {K}.S ({K}.K h v) = q * {K}.S v",
        f"fun h hh v => {K}.K_parseval h hh v",
    ),
    "R_bound": (
        f"∀ {P} (t : ZMod q → ℂ) (B : ℝ), 0 ≤ B → (∀ a, ‖t a‖ ≤ B) → ∀ k : ℕ, "
        f"‖{K}.R t (k + 1)‖ ^ 2 ≤ ((q : ℝ) - 1) ^ 2 * ({K}.S t ^ 2 * B ^ (2 * k) * q ^ (k + 1))",
        f"fun t B hB0 hB k => {K}.R_bound t B hB0 hB k",
    ),
    "R_one": (
        f"∀ {P} (k : ℕ), {K}.R (fun _ : ZMod q => (1 : ℂ)) k = ((q : ℂ) - 1) * (q : ℂ) ^ ((k + 2) / 2)",
        f"fun k => {K}.R_one k",
    ),
    "R_punctured": (
        f"∀ {P} (k : ℕ), {K}.R ({K}.punctured : ZMod q → ℂ) k = (-1 : ℂ) ^ k * ((q : ℂ) - 1) ^ 2",
        f"fun k => {K}.R_punctured k",
    ),
    "R_ge": (
        f"∀ {P} (t : ZMod q → ℝ), (∀ a, 0 ≤ t a) → ∀ k : ℕ, "
        f"-({K}.M (fun a => (t a : ℂ))).re ^ (k + 1) ≤ ({K}.R (fun a => (t a : ℂ)) k).re",
        f"fun t ht k => {K}.R_ge t ht k",
    ),
    "count_eq": (
        f"∀ {P} (A : Finset (ZMod q)) (k : ℕ), ({K}.count A k : ℂ) = {K}.N (fun a => if a ∈ A then (1 : ℂ) else 0) k",
        f"fun A k => {K}.count_eq A k",
    ),
}
REQ = {
    "identity": "GM-MCL-024",
    "K_parseval": "GM-MCL-025",
    "R_bound": "GM-MCL-025",
    "R_one": "GM-MCL-026",
    "R_punctured": "GM-MCL-026",
    "R_ge": "GM-MCL-026",
    "count_eq": "GM-MCL-027",
}


@pytest.mark.requirement("GM-MCL-024", "GM-MCL-025", "GM-MCL-026", "GM-MCL-027")
@pytest.mark.parametrize("name", sorted(STATEMENTS))
def test_theorem_kernel_checked(kernel: KernelProcess, name: str) -> None:
    stmt, proof = STATEMENTS[name]
    r = kernel.call("check", {"statement": stmt, "proof": proof, "heartbeats": 2000000})
    assert isinstance(r.outcome, outcome.Success), (name, r.outcome)
    assert set(r.outcome.value["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"}


@pytest.mark.requirement("GM-MCL-027")
def test_instance_rechecked_by_the_kernel(kernel: KernelProcess) -> None:
    led = json.loads(LEDGER.read_text(encoding="utf-8"))
    row = next(r for r in led["instances"] if (r["q"], r["set_name"], r["n"]) == (13, "residues", 3))
    finset = "{" + ", ".join(map(str, row["set"])) + "}"
    stmt = f"{K}.count (q := 13) ({finset} : Finset (ZMod 13)) 2 = {row['N']}"
    r = kernel.call("check", {"statement": stmt, "proof": row["theorem"], "heartbeats": 400000})
    assert isinstance(r.outcome, outcome.Success), r.outcome
    wrong = kernel.call(
        "check",
        {
            "statement": stmt.replace(f"= {row['N']}", f"= {row['N'] + 1}"),
            "proof": row["theorem"],
            "heartbeats": 400000,
        },
    )
    assert isinstance(wrong.outcome, outcome.Rejection), wrong.outcome


@pytest.mark.requirement("GM-MCL-026")
def test_ledger_conjecture_and_exact_cases() -> None:
    led = json.loads(LEDGER.read_text(encoding="utf-8"))
    assert led["status"]["S4-sign"] == "C"
    c = led["conjecture"]
    assert (c["status"], c["violations"]) == ("C", [])
    assert c["tested"] > 100
    assert c["falsifier"]
    for r in led["instances"]:
        assert r["within_bound"]
        assert r["exact_agrees"]
        if r["set_name"] == "all" and r["n"] % 2 == 1:
            assert r["sharp"]  # the bound of S2 is attained for t = 1 and an odd number of variables


ST = "GaiMua.Campaigns.K4St"


@pytest.mark.requirement("GM-MCL-028")
def test_k4st_lemmas_kernel_checked(kernel: KernelProcess) -> None:
    lemmas = {
        "vanishing_bound": (
            "∀ (P : Polynomial ℚ) (T : Finset ℚ) (ℓ : ℕ), (∀ a ∈ T, ℓ ≤ Polynomial.rootMultiplicity a P) → "
            "ℓ * T.card ≤ P.natDegree",
            f"fun P T ℓ h => {ST}.vanishing_bound P T ℓ h",
        ),
        "aux_exists": (
            "∀ ev : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ), ∃ v, v ≠ 0 ∧ ev v = 0",
            f"fun ev => {ST}.aux_exists ev (by simp)",
        ),
    }
    for name, (stmt, proof) in lemmas.items():
        r = kernel.call("check", {"statement": stmt, "proof": proof, "heartbeats": 2000000})
        assert isinstance(r.outcome, outcome.Success), (name, r.outcome)
    # the degree bound is sharp: (X - 1)^2 (X - 2)^2 vanishes to order 2 at two points and has degree 4
    stmt = "((Polynomial.X - Polynomial.C (1 : ℚ)) ^ 2 * (Polynomial.X - Polynomial.C 2) ^ 2).natDegree = 4"
    r = kernel.call("check", {"statement": stmt, "proof": "by compute_degree!", "heartbeats": 2000000})
    assert isinstance(r.outcome, outcome.Success), r.outcome
