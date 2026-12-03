"""M2.6-1, the method calculus (E1): the skeleton families, checked by the Lean kernel through `check`.

Every statement is elaborated in the pinned environment and replayed through the kernel, its axioms audited; the
statements are the typed form of the soundness metatheorems and of the negative controls, so a theorem with the
right name and the wrong statement fails here. A forged certificate is a term that does not have the type of the
role's certificate: the kernel refuses it and nothing is concluded (`[GM-MCL-002]`).
"""

from __future__ import annotations

import pytest

from gaimua import outcome
from gaimua.kernel_client import KernelProcess

pytestmark = pytest.mark.lean

M = "GaiMua.Method"
HB = 400000


def check(kernel: KernelProcess, statement: str, proof: str) -> outcome.Outcome:
    return kernel.call("check", {"statement": statement, "proof": proof, "heartbeats": HB}).outcome


def accepted(kernel: KernelProcess, statement: str, proof: str) -> None:
    o = check(kernel, statement, proof)
    assert isinstance(o, outcome.Success), o
    assert set(o.value["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"}


SOUND = {
    "AuxFunction": (
        f"∀ i : {M}.AuxFunction.Inst ℚ (Fin 3 → ℚ) (Fin 2 → ℚ), "
        f"({M}.AuxFunction.skeleton ℚ (Fin 3 → ℚ) (Fin 2 → ℚ)).Certified i → i.N ≤ i.c",
        f"fun i h => {M}.AuxFunction.sound i h",
    ),
    "Amplify": (f"∀ i : {M}.Amplify.Inst, {M}.Amplify.skeleton.Certified i → i.a ≤ i.b", f"{M}.Amplify.sound"),
    "Positivity": (
        f"∀ i : {M}.Positivity.Inst ℤ, ({M}.Positivity.skeleton ℤ).Certified i → i.measured ^ 2 ≤ 4 * i.α * i.γ",
        f"fun i h => {M}.Positivity.sound i h",
    ),
    "Bootstrap.continuity": (
        f"∀ i : {M}.Bootstrap.ContInst, {M}.Bootstrap.continuity.Certified i → ∀ t ∈ Set.Icc (0 : ℝ) 1, i.f t ≤ i.K'",
        f"{M}.Bootstrap.continuity_sound",
    ),
    "Bootstrap.discrete": (
        f"∀ i : {M}.Bootstrap.DiscInst, {M}.Bootstrap.discrete.Certified i → {M}.Bootstrap.FixedLimit i.T i.x₀ i.U",
        f"{M}.Bootstrap.discrete_sound",
    ),
    # the four families stated in M2.6, proved in M3 (GaiMua.Core.Method.Families.Proved)
    "LocalGlobal": (f"{M}.LocalGlobal.SoundStatement", f"{M}.LocalGlobal.sound"),
    "Density": (f"{M}.Density.SoundStatement", f"{M}.Density.sound"),
    "Pigeonhole": (f"{M}.Pigeonhole.SoundStatement", f"{M}.Pigeonhole.sound"),
    "Compactness": (f"{M}.Compactness.SoundStatement", f"{M}.Compactness.sound"),
}

NECESSARY = [
    (f"{M}.AllNecessary {M}.Amplify.skeleton", f"{M}.Amplify.all_necessary"),
    (f"{M}.AllNecessary ({M}.Positivity.skeleton ℤ)", f"{M}.Positivity.all_necessary"),
    (f"{M}.AllNecessary {M}.Bootstrap.continuity", f"{M}.Bootstrap.continuity_necessary"),
    (f"{M}.AllNecessary {M}.Bootstrap.discrete", f"{M}.Bootstrap.discrete_necessary"),
    (
        f"({M}.AuxFunction.skeleton ℚ ℚ ℚ).Necessary (({M}.AuxFunction.skeleton ℚ ℚ ℚ).role 0)",
        f"{M}.AuxFunction.necessary_auxiliary",
    ),
    (
        f"({M}.AuxFunction.skeleton ℚ ℚ ℚ).Necessary (({M}.AuxFunction.skeleton ℚ ℚ ℚ).role 1)",
        f"{M}.AuxFunction.necessary_vanishing",
    ),
    (
        f"({M}.AuxFunction.skeleton ℚ (Fin 2 → ℚ) ℚ).Necessary (({M}.AuxFunction.skeleton ℚ (Fin 2 → ℚ) ℚ).role 2)",
        f"{M}.AuxFunction.necessary_size",
    ),
    *[
        (f"{M}.{fam}.skeleton.Necessary ({M}.{fam}.skeleton.role {r})", f"{M}.{fam}.{name}")
        for fam, r, name in [
            ("LocalGlobal", 0, "necessary_cover"),
            ("LocalGlobal", 2, "necessary_compatibility"),
            ("Density", 2, "necessary_increment"),
            ("Density", 3, "necessary_termination"),
            ("Pigeonhole", 1, "necessary_equations"),
            ("Compactness", 0, "necessary_finite_levels"),
        ]
    ],
]


@pytest.mark.requirement("GM-MCL-001")
@pytest.mark.parametrize("family", sorted(SOUND))
def test_soundness_metatheorem(kernel: KernelProcess, family: str) -> None:
    accepted(kernel, *SOUND[family])


@pytest.mark.requirement("GM-MCL-001")
def test_existence_mode(kernel: KernelProcess) -> None:
    accepted(
        kernel,
        "∀ ev : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ), ∃ v, v ≠ 0 ∧ ev v = 0",
        f"fun ev => {M}.AuxFunction.exists_aux ev (by simp)",
    )


@pytest.mark.requirement("GM-MCL-007")
@pytest.mark.parametrize(("statement", "proof"), NECESSARY, ids=[p.removeprefix(f"{M}.") for _, p in NECESSARY])
def test_every_role_necessary(kernel: KernelProcess, statement: str, proof: str) -> None:
    accepted(kernel, statement, proof)


FORGED_INSTANCE = f"(⟨2, 1, 1, fun _ => 0, fun _ => 1⟩ : {M}.Amplify.Inst)"


@pytest.mark.requirement("GM-MCL-002")
def test_forged_certificate_refused(kernel: KernelProcess) -> None:
    # amp ≡ 0 is not 2ⁿ: the certificate of role 0 is forged, the kernel refuses it and 2 ≤ 1 is not concluded
    forged = (
        f"{M}.Amplify.sound {FORGED_INSTANCE} ({M}.certified3.2 ⟨⟨fun n => rfl, by norm_num⟩, "
        "⟨fun n => (one_pow n).symm, zero_le_one⟩, fun _ _ => by norm_num⟩)"
    )
    o = check(kernel, f"{FORGED_INSTANCE}.a ≤ {FORGED_INSTANCE}.b", forged)
    assert isinstance(o, outcome.Rejection), o
    assert o.code == "F-KRN-ELABORATION-FAILED"


@pytest.mark.requirement("GM-MCL-002")
def test_missing_certificate_refused(kernel: KernelProcess) -> None:
    # a certificate left open is the admitted step `sorryAx`: the axiom closure refuses it
    o = check(kernel, f"{FORGED_INSTANCE}.a ≤ {FORGED_INSTANCE}.b", f"{M}.Amplify.sound {FORGED_INSTANCE} sorry")
    assert isinstance(o, outcome.Rejection), o
    assert o.code == "F-AXM-ADMITTED-STEP"


@pytest.mark.requirement("GM-MCL-002")
def test_dropped_role_refused(kernel: KernelProcess) -> None:
    # two certificates for a three-role skeleton do not make an instance certified
    o = check(
        kernel,
        f"{FORGED_INSTANCE}.a ≤ {FORGED_INSTANCE}.b",
        f"{M}.Amplify.sound {FORGED_INSTANCE} ({M}.certified2.2 ⟨⟨fun n => (one_pow n).symm, zero_le_one⟩, "
        "fun _ _ => by norm_num⟩)",
    )
    assert isinstance(o, outcome.Rejection), o


@pytest.mark.requirement("GM-MCL-003")
def test_library_history(kernel: KernelProcess) -> None:
    accepted(kernel, f"∀ d ∈ {M}.Library.all, d.wellFormed = true", f"{M}.Library.all_wellFormed")
    accepted(
        kernel,
        f"({M}.Library.proved.map (·.family)).eraseDups = "
        '["AuxFunction", "Amplify", "Positivity", "Bootstrap", "LocalGlobal", "Density", "Pigeonhole", "Compactness", '
        '"EffectiveModule", "Involution", "Landau", "Chain", "Integrality", "Domination", "Lift", "Window"]',
        f"{M}.Library.proved_families",
    )
    # a family with two historical instances in one field is not well formed
    two = f"{{ {M}.Library.amplify with history := {M}.Library.amplify.history.take 2 }}"
    accepted(kernel, f"({two} : {M}.SkeletonDecl).wellFormed = false", "by decide")


@pytest.mark.requirement("GM-MCL-001")
@pytest.mark.parametrize(
    ("family", "name"),
    [
        ("localGlobal", "LocalGlobal"),
        ("density", "Density"),
        ("pigeonhole", "Pigeonhole"),
        ("compactness", "Compactness"),
    ],
)
def test_m3_families_record_their_soundness(kernel: KernelProcess, family: str, name: str) -> None:
    # stated in M2.6 with no soundness theorem; proved in M3, the library records the theorem (D36, M3-7)
    accepted(kernel, f'{M}.Library.{family}.soundTheorem = some "GaiMua.Method.{name}.sound"', "rfl")
