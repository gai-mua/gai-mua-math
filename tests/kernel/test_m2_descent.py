"""Part II Chapter 13 and Part VII Chapter 59 through the Lean kernel: descent, nerves, cocycles."""

from __future__ import annotations

from typing import Any

import pytest
from m2_fixtures import CIRCLE_3, EFFECTIVE_3, F_1216, INCOHERENT_3, SITE_1216, Z2, datum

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


@pytest.mark.requirement("GM-SIT-011")
def test_t_dsc_001(kernel: KernelProcess) -> None:
    v = ok(kernel.judge("descent", datum=CIRCLE_3))
    assert v["formation"] == "Discharged"
    assert v["coherence"]["status"] == "Discharged"
    assert v["effectivity"] == "NotEffective"
    assert "global_object" not in v
    refused(kernel.judge("descent", datum=CIRCLE_3, request_global=True), "F-DSC-COHERENCE-AS-EFFECTIVITY")
    v = ok(kernel.judge("descent", datum=EFFECTIVE_3, request_global=True))
    assert v["effectivity"] == "Effective"
    triv = {i: m[0] / m[1] for i, m in v["global_object"]["trivialisation"]}
    assert triv[1] == 2 * triv[0]
    assert triv[2] == 6 * triv[0]


@pytest.mark.requirement("GM-SIT-012")
def test_t_dsc_002(kernel: KernelProcess) -> None:
    v = ok(kernel.judge("descent", datum=EFFECTIVE_3, fragment="fpqc"))
    assert v["effectivity"] == "Open"
    assert "global_object" not in v
    refused(
        kernel.judge("descent", datum=EFFECTIVE_3, fragment="fpqc", request_global=True),
        "F-DSC-GLOBAL-WITHOUT-EFFECTIVITY",
    )


@pytest.mark.requirement("GM-SIT-013")
def test_t_dsc_003(kernel: KernelProcess) -> None:
    no_orientation = datum([(0, 1, 2), (1, 2, 3), (0, 2, 6)], [[0, 1, 2]], orientation=None)
    o = refused(kernel.judge("descent", datum=no_orientation), "F-DSC-ORIENTATION-UNRECORDED")
    assert "orientation" in o.detail
    strict = datum([(0, 1, 2), (1, 2, 3), (0, 2, 6)], [[0, 1, 2]], choice_level=None)
    o = refused(kernel.judge("descent", datum=strict), "F-DSC-COMPOSITOR-OMITTED")
    assert "choice level" in o.detail


@pytest.mark.requirement("GM-SIT-014", "GM-SIT-019")
def test_t_dsc_004(kernel: KernelProcess) -> None:
    ob = ok(kernel.judge("descent", datum=CIRCLE_3, cover_ref="cover:circle-3"))["obstruction"]
    assert ob["degree"] == 1
    assert ob["coefficient_system"]
    assert ob["representative"]
    assert ob["walk"][0] == ob["walk"][-1]
    assert ob["holonomy"] != [1, 1]
    assert {tuple(sorted(e)) for e in ob["support"]} == {(0, 1), (1, 2), (0, 2)}
    assert "refinement" in ob["does_not_establish"]
    # the obstruction the kernel returns is a complete ObstructionClass record (§13.14)
    assert isinstance(kernel.judge("record", shape="ObstructionClass", subject=ob), outcome.Success)


@pytest.mark.requirement("GM-SIT-016")
def test_t_dsc_006(kernel: KernelProcess) -> None:
    rec = {"property": "flat", "topology": "fpqc", "descends": "Established", "hypotheses": ["faithfully flat"]}
    ok(kernel.judge("property_descent", record=rec, property="flat", topology="fpqc"))
    refused(
        kernel.judge("property_descent", record=rec, property="flat", topology="Zariski"), "F-DSC-TOPOLOGY-TRANSFER"
    )
    refused(
        kernel.judge("property_descent", record={**rec, "descends": "Open"}, property="flat", topology="fpqc"),
        "F-DSC-THEOREM-UNCITED",
    )


@pytest.mark.requirement("GM-SIT-017")
def test_t_dsc_007(kernel: KernelProcess) -> None:
    coh = ok(kernel.judge("descent", datum=EFFECTIVE_3))["coherence"]
    assert coh["checked_through"] == 2
    assert coh["open_from"] == 3


@pytest.mark.requirement("GM-SIT-038")
def test_t_dsc_011(kernel: KernelProcess) -> None:
    o = refused(kernel.judge("descent", datum=INCOHERENT_3), "F-DSC-DEFECT-NONVANISHING")
    assert "automorphism" in o.detail
    assert "6/5" in o.detail


@pytest.mark.requirement("GM-SIT-039")
def test_t_dsc_012(kernel: KernelProcess) -> None:
    lvl = "underlying-object"
    refused(
        kernel.judge("obstruction_report", earliest_failed_gate="coverage", label="H1", structural_level=lvl),
        "F-DSC-GATE-RELABELLED",
    )
    ok(kernel.judge("obstruction_report", earliest_failed_gate="effectivity", label="H1", structural_level=lvl))
    refused(kernel.judge("obstruction_report", label="H1", structural_level=lvl), "F-DSC-OBSTRUCTION-UNLOCATED")


@pytest.mark.requirement("GM-SIT-040")
def test_t_dsc_013(kernel: KernelProcess) -> None:
    refused(
        kernel.judge("obstruction_report", earliest_failed_gate="comparison", label="mismatch"), "F-DSC-LEVEL-UNNAMED"
    )
    for level in ("underlying-object", "equipped-object", "chosen-trivialisation"):
        ok(
            kernel.judge(
                "obstruction_report", earliest_failed_gate="comparison", label="mismatch", structural_level=level
            )
        )


# ------------------------------------------------------------------------------------------------- Chapter 59
@pytest.mark.requirement("GM-ALG-043")
def test_t_ssc_005(kernel: KernelProcess) -> None:
    cover = [[10, 1], [11, 2], [12, 1]]
    refused(
        kernel.judge("nerve", site=SITE_1216, object=0, cover=cover, degree=1, dedupe=True), "F-SIT-DUPLICATE-ERASED"
    )
    v = ok(kernel.judge("nerve", site=SITE_1216, object=0, cover=cover, degree=1))
    assert v["augmentation"] == 0
    assert v["duplicates"] == [[10, 12]]
    assert v["ledger_category"] == "Fam_f(C)"
    d0, d1 = v["degrees"]
    assert d0["components"] == 3
    assert d1["components"] == 9
    assert {"indices": [10, 11], "object": 3} in d1["ledger"]


@pytest.mark.requirement("GM-ALG-044")
def test_t_ssc_006(kernel: KernelProcess) -> None:
    base: dict[str, Any] = {"site": SITE_1216, "coefficients": Z2, "cover": [1, 2]}
    refused(
        kernel.judge("cocycle", **base, degree=0, cochain=[[[0], 1], [[1], 1]], asks=["cocycle", "cohomology_class"]),
        "F-SIT-FIVE-COLLAPSED",
    )
    assert ok(kernel.judge("cocycle", **base, degree=0, cochain=[[[0], 1], [[1], 1]]))["verdict"] == "Cocycle"
    v = ok(kernel.judge("cocycle", **base, degree=0, cochain=[[[0], 1], [[1], 0]]))
    assert v == {"verdict": "NonzeroDifferential", "at": [0, 1], "value": 1}
    one = [[[0, 1], 1]]
    v = ok(kernel.judge("cocycle", **base, degree=1, cochain=one, primitive=[[[0], 0], [[1], 1]]))
    assert v["verdict"] == "SuppliedCoboundary"
    v = ok(kernel.judge("cocycle", **base, degree=1, cochain=one, primitive=[[[0], 0], [[1], 0]]))
    assert v["verdict"] == "PrimitiveResidual"
    assert v["at"] == [0, 1]
    refused(kernel.judge("cocycle", **base, degree=1, cochain=[]), "F-SIT-COCHAIN-DOMAIN")
    bad = {"modulus": [[u, 2] for u in (0, 1, 2, 3)], "mult": []}
    refused(kernel.judge("cocycle", **{**base, "coefficients": bad}, degree=0, cochain=[]), "F-SIT-COEFFICIENT-LAW")


@pytest.mark.requirement("GM-ALG-045")
def test_t_ssc_007(kernel: KernelProcess) -> None:
    args: dict[str, Any] = {"site": SITE_1216, "presheaf": F_1216, "object": 0, "sieve": [1, 2]}
    v = ok(kernel.judge("section_descent", **args, family=[0, 0]))
    assert v["kind"] == "SectionDescentReceipt"
    assert v["global_section"] == 0
    assert v["object_descent_certified"] is False
    v = ok(kernel.judge("section_descent", **args, family=[0, 1]))
    assert v["kind"] == "Obstruction"
    assert v["reason"] == "no amalgamation"
    refused(kernel.judge("section_descent", **args, family=[0, 0], object_certificate=True), "F-SIT-SECTION-AS-OBJECT")


@pytest.mark.requirement("GM-ALG-046")
def test_t_ssc_008(kernel: KernelProcess) -> None:
    ok(kernel.judge("refinement", reading="SearchProposal"))
    for reading in ("ObstructionRemoved", "Recertified", "RepairedProof", "Lineage"):
        refused(kernel.judge("refinement", reading=reading), "F-SIT-REFINEMENT-AS-REPAIR")


@pytest.mark.requirement("GM-ALG-047")
def test_t_ssc_009(kernel: KernelProcess) -> None:
    refused(kernel.judge("hypercover", degree=2, claim="Hypercover"), "F-SIT-PREFIX-AS-HYPERCOVER")
    refused(kernel.judge("hypercover", degree=0, claim="Hyperdescent"), "F-SIT-DEGREE-ZERO-AS-HYPERDESCENT")
    v = ok(kernel.judge("hypercover", degree=2))
    assert len(v["obligations"]) == 3
    assert "above 2" in v["open_residual"]
    assert v["status"] == "O"
