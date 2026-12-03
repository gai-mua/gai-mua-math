"""Part IV layers L0, L3, L6, L7-L8 and Part II Chapters 11, 15-18 through the Lean kernel."""

from __future__ import annotations

from fractions import Fraction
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


def q(j: Any) -> Fraction:
    return Fraction(j[0], j[1]) if isinstance(j, list) else Fraction(j)


# four atoms: 1 below 0 (1 entails 0), and a 2-cycle 2 <-> 3 that atomises to one class
REL = [[1, 0], [2, 3], [3, 2]]


# ------------------------------------------------------------------------------------------------- L0
@pytest.mark.requirement("GM-TOP-009", "GM-TOP-207")
def test_t_ctx_001_012(kernel: KernelProcess) -> None:
    v = ok(kernel.judge("context_site", atoms=4, relation=REL))
    assert v["classes"] == [0, 1, 2]
    assert v["coverage_certificate"]["checker"] == "ALG-019"
    assert [0, 1] in v["contexts"]
    refused(kernel.judge("context_site", atoms=4, relation=REL, lattice="linear-subspaces"), "F-CTX-LINEAR-COVERAGE")
    span = kernel.judge("context_covers", atoms=4, relation=REL, context=[0], family=[[0]])
    refused(span, "F-CTX-SPAN-CONTEXT")


@pytest.mark.requirement("GM-TOP-010")
def test_t_ctx_002(kernel: KernelProcess) -> None:
    assert ok(kernel.judge("context_covers", atoms=4, relation=REL, context=[0, 1, 2], family=[[0, 1], [2]])) is True
    assert ok(kernel.judge("context_covers", atoms=4, relation=REL, context=[0, 1, 2], family=[[0, 1]])) is False
    refused(
        kernel.judge("context_covers", atoms=4, relation=REL, context=[0, 1, 2], family=[[0]], criterion="similarity"),
        "F-CTX-SIMILARITY-COVER",
    )


@pytest.mark.requirement("GM-TOP-013", "GM-TOP-014", "GM-TOP-019", "GM-TOP-208")
def test_t_ctx_005_013(kernel: KernelProcess) -> None:
    # §29.12: four regions of three atoms; top-3 by similarity takes one region; greedy takes three and names the fourth
    bank = [[0, 1, 2], [0, 1], [0], [3, 4, 5], [6, 7, 8], [9, 10, 11]]
    v = ok(kernel.judge("cover_select", target=list(range(12)), bank=bank, budget=3))
    assert v["name"] == "RelativeMaximumCoverage"
    assert v["msc"] == "UNDETERMINED"
    assert len(v["uncovered_demand"]) == 3
    assert v["ratio"]
    exact = [[0, 1, 2], [3, 4, 5], [6, 7, 8], [9, 10, 11], [0, 1]]
    refused(
        kernel.judge("msc_verify", target=list(range(12)), bank=exact, family=[0, 1, 2, 3]), "F-CTX-MSC-UNWITNESSED"
    )
    w = ok(
        kernel.judge("msc_verify", target=list(range(12)), bank=exact, family=[0, 1, 2, 3], injectivity_witness=True)
    )
    assert w["msc"] == "MinimalSufficientCover"
    redundant = [[0, 1, 2], [3, 4, 5], [6, 7, 8], [9, 10, 11], [0, 1]]
    refused(
        kernel.judge(
            "msc_verify", target=list(range(12)), bank=redundant, family=[0, 1, 2, 3, 4], injectivity_witness=True
        ),
        "F-CTX-MSC-UNWITNESSED",
    )


# ------------------------------------------------------------------------------------------------- L6
@pytest.mark.requirement("GM-TOP-091")
def test_t_log_002(kernel: KernelProcess) -> None:
    r = ok(kernel.judge("logic_report", atoms=3, relation=[]))
    assert r["boolean"] is True
    r = ok(kernel.judge("logic_report", atoms=3, relation=[[1, 0]]))
    assert r["boolean"] is False
    refused(kernel.judge("logic_delete", atoms=3, relation=[], ground="proper-cover"), "F-LOG-COVER-AS-BOOLEANITY")


@pytest.mark.requirement("GM-TOP-092", "GM-TOP-093")
def test_t_log_003_004(kernel: KernelProcess) -> None:
    r = ok(kernel.judge("logic_report", atoms=3, relation=[]))
    assert r["deletable"] is True
    assert r["order_complex_signature"] == [3]
    top = ok(kernel.judge("logic_report", atoms=3, relation=[[0, 2], [1, 2]]))
    assert top["shape_trivial"] is True
    assert top["boolean"] is False
    assert top["disagreement"] is True
    refused(
        kernel.judge("logic_delete", atoms=3, relation=[[0, 2], [1, 2]], ground="booleanity"), "F-LOG-DELETED-ON-SHAPE"
    )
    ok(kernel.judge("logic_delete", atoms=3, relation=[], ground="booleanity"))


@pytest.mark.requirement("GM-TOP-090", "GM-TOP-094", "GM-TOP-106")
def test_t_log_001_005_017(kernel: KernelProcess) -> None:
    site = {"atoms": 2, "relation": []}
    contexts = ok(kernel.judge("context_site", **site))["contexts"]
    full = contexts.index([0, 1])
    only0 = contexts.index([0])
    probe = {"op": "probe", "name": "p"}
    v = ok(kernel.judge("logic_evaluate", **site, context=full, formula=probe, probes={"p": [only0]}, stage=only0))
    assert v["forced_at_stage"] is True
    assert only0 in v["support"]
    assert full not in v["support"]
    refused(
        kernel.judge(
            "logic_evaluate", **site, context=full, formula=probe, probes={"p": [only0]}, **{"return": "scalar"}
        ),
        "F-LOG-SCALAR-TRUTH",
    )
    refused(
        kernel.judge("logic_evaluate", **site, context=full, formula=probe, probes={"p": [only0]}, test="nonempty"),
        "F-LOG-NONEMPTY-AS-FORCED",
    )
    neg = {"op": "not", "arg": probe}
    refused(kernel.judge("logic_evaluate", **site, context=full, formula=neg, probes={}), "F-LOG-NONGEOMETRIC-SILENT")
    v = ok(kernel.judge("logic_evaluate", **site, context=full, formula=neg, probes={}, allow_non_geometric=True))
    assert v["site_local"] is True


@pytest.mark.requirement("GM-TOP-099", "GM-TOP-100", "GM-TOP-101")
def test_t_log_010_011_012(kernel: KernelProcess) -> None:
    assert ok(kernel.judge("logic_compare", a=[1, 2], b=[2, 3])) == "Incomparable"
    refused(kernel.judge("logic_compare", a=[1, 2], b=[1, 2], identify=True), "F-LOG-SUPPORTS-IDENTIFIED")
    refused(kernel.judge("logic_compare", a=[1], b=[2, 3], by="fraction"), "F-LOG-FRACTION-ORDER")
    v = ok(kernel.judge("logic_evaluate", atoms=1, relation=[], context=1, formula={"op": "top"}, probes={}))
    assert v["naturality_residual"] == 0


# ------------------------------------------------------------------------------------------------- L3
@pytest.mark.requirement("GM-TOP-044", "GM-TOP-045")
def test_t_nuc_001_002(kernel: KernelProcess) -> None:
    v = ok(kernel.judge("nucleus", threshold=[0, [1, 2]], sections=[-1, 1], index=[7], certificate=[9]))
    assert [q(x) for x in v["sections"]] == [0, 1]
    assert v["index"] == [7]
    assert v["certificate"] == [9]
    assert v["idempotence_defect"] == 0
    assert v["coherence_defect"] == 0


@pytest.mark.requirement("GM-TOP-050", "GM-TOP-051")
def test_t_nuc_007_008(kernel: KernelProcess) -> None:
    w = ok(kernel.judge("pool_witness"))
    assert w["pool"] != w["pool_pool"]
    assert w["idempotent"] is False
    refused(
        kernel.judge("nucleus_schedule", dim=2, thresholds=[[0, 1], [1, 0]], join="pointwise"), "F-NUC-JOIN-POINTWISE"
    )
    v = ok(kernel.judge("nucleus_schedule", dim=2, thresholds=[[0, 1], [1, 0]]))
    assert [q(x) for x in v["composite_threshold"]] == [1, 1]


@pytest.mark.requirement("GM-TOP-055")
def test_t_nuc_012(kernel: KernelProcess) -> None:
    ok(kernel.judge("row_monomial", restriction=[[2, 0], [0, 1]]))
    refused(kernel.judge("row_monomial", restriction=[[1, 1], [0, 1]]), "F-NUC-NATURALITY-CLAIMED")
    refused(kernel.judge("row_monomial", restriction=[[-1, 0], [0, 1]]), "F-NUC-NATURALITY-CLAIMED")


# ------------------------------------------------------------------------------------------------- L7-L8
ROT90 = [[0, -1], [1, 0]]
I2 = [[1, 0], [0, 1]]


@pytest.mark.requirement("GM-TOP-113", "GM-TOP-114", "GM-TOP-120", "GM-TOP-121", "GM-TOP-122")
def test_t_hol_001_008_010(kernel: KernelProcess) -> None:
    edges = [
        {"source": 0, "target": 1, "transport": I2},
        {"source": 1, "target": 2, "transport": I2},
        {"source": 2, "target": 0, "transport": ROT90},
    ]
    v = ok(kernel.judge("holonomy", dim=2, vertices=[0, 1, 2], edges=edges, base=0, bound=16))
    assert v["verdict"] == "CertifiedVirtuallyAbelian"
    assert v["witness_kind"] == "finite group of order 4"
    assert v["free_reachable"] is False
    assert v["spanning_tree"]
    singular = [{"source": 0, "target": 1, "transport": [[1, 0], [0, 0]]}]
    refused(kernel.judge("holonomy", dim=2, vertices=[0, 1], edges=singular, base=0, bound=16), "F-HOL-SINGULAR-GROUP")
    # an irrational-angle rotation by (3/5, 4/5) generates an infinite group: no finite closure, verdict undetermined
    rot = [[[3, 5], [-4, 5]], [[4, 5], [3, 5]]]
    loop = [{"source": 0, "target": 1, "transport": I2}, {"source": 1, "target": 0, "transport": rot}]
    v = ok(kernel.judge("holonomy", dim=2, vertices=[0, 1], edges=loop, base=0, bound=12))
    assert v["verdict"] == "Undetermined"
    assert v["budget"] == 12


@pytest.mark.requirement("GM-TOP-117")
def test_t_hol_005(kernel: KernelProcess) -> None:
    a = {"source_digest": "s0", "target_digest": "s1", "site_version": "v1", "field": "Q", "checkpoint": "c1", "dim": 2}
    ok(kernel.judge("transport_compose", first=a, second={**a, "source_digest": "s1", "target_digest": "s2"}))
    refused(
        kernel.judge("transport_compose", first=a, second={**a, "source_digest": "s1", "checkpoint": "c2"}),
        "F-HOL-UNTYPED-CHAIN",
    )


@pytest.mark.requirement("GM-TOP-127", "GM-TOP-128")
def test_t_hol_015_016(kernel: KernelProcess) -> None:
    ok(kernel.judge("corpus_extension", old=[0, 1], new={"objects": [0, 1, 2], "le": [[0, 0], [1, 1], [2, 2], [0, 2]]}))
    refused(
        kernel.judge(
            "corpus_extension", old=[0, 1], new={"objects": [0, 1, 2], "le": [[0, 0], [1, 1], [2, 2], [2, 0]]}
        ),
        "F-HOL-NOT-DOWNWARD-CLOSED",
    )
    ok(kernel.judge("alignment", old=[0, 1], new=[10, 11, 12], alignment=[[10, [0]], [11, [0]], [12, [1]]]))
    refused(kernel.judge("alignment", old=[0, 1], new=[10], alignment=[[10, [0, 1]]]), "F-HOL-MERGING-ALIGNMENT")


# ------------------------------------------------------------------------------------------------- Chapter 11
FP7 = {"p": 7, "dimension": 1, "unit": [1], "structure_constants": [[[1]]]}
FIELD49 = {"p": 7, "dimension": 2, "unit": [1, 0], "structure_constants": [[[1, 0], [0, 1]], [[0, 1], [3, 0]]]}
DUAL = {"p": 7, "dimension": 2, "unit": [1, 0], "structure_constants": [[[1, 0], [0, 1]], [[0, 1], [0, 0]]]}


@pytest.mark.requirement("GM-ALG-034")
def test_t_scc_003(kernel: KernelProcess) -> None:
    v = ok(
        kernel.judge("spec_morphism", source=FP7, target=FIELD49, source_name="F7", target_name="F49", images=[[1, 0]])
    )
    assert v["morphism_source"] == "Spec F49"
    assert v["morphism_target"] == "Spec F7"
    refused(
        kernel.judge("spec_morphism", source=FP7, target=FIELD49, images=[[1, 0]], preserve_direction=True),
        "F-SCH-DIRECTION-PRESERVED",
    )


@pytest.mark.requirement("GM-ALG-035", "GM-MTH-024")
def test_t_scc_004_t_sch_008(kernel: KernelProcess) -> None:
    v = ok(kernel.judge("fibre_product", left=FIELD49, right=FIELD49))
    assert v["dimension"] == 4
    assert v["coprojections_checked"] is True
    assert len(v["factors"]) == 2
    refused(
        kernel.judge("fibre_product", left=FIELD49, right=FIELD49, pullback_of_rings=True), "F-SCH-PULLBACK-OF-RINGS"
    )


@pytest.mark.requirement("GM-MTH-021")
def test_t_sch_002(kernel: KernelProcess) -> None:
    v = ok(kernel.judge("nilradical", algebra=DUAL))
    assert v["nilradical_dimension"] == 1
    assert v["preservation_profile"]["lost"] == ["nilpotents"]
    assert ok(kernel.judge("nilradical", algebra=FIELD49))["nilradical_dimension"] == 0


@pytest.mark.requirement("GM-MTH-022", "GM-ALG-032")
def test_t_sch_003(kernel: KernelProcess) -> None:
    refused(kernel.judge("nilradical", algebra={**FIELD49, "p": 8}), "F-SCH-FRAGMENT-ESCAPE")


@pytest.mark.requirement("GM-SIT-001", "GM-SIT-002")
def test_t_sch_004_005(kernel: KernelProcess) -> None:
    datum = {
        "charts": [0, 1, 2],
        "orientation": "i-to-j",
        "choice_level": "Chosen",
        "triples": [[0, 1, 2]],
        "comparisons": [{"i": 0, "j": 1, "value": 2}, {"i": 1, "j": 2, "value": 3}, {"i": 0, "j": 2, "value": 6}],
    }
    refused(kernel.judge("glue", datum=datum, stages=[]), "F-SCH-COCYCLE-BEFORE-DOMAIN")
    v = ok(
        kernel.judge(
            "glue",
            datum=datum,
            triple_domain_discharged=True,
            stages=["quotient", "glued-sheaf", "stalk-identification"],
        )
    )
    assert v["result"] == "CandidateWithCocycleProof"
    assert v["open_stages"] == ["local-affineness"]
    v = ok(
        kernel.judge(
            "glue",
            datum=datum,
            triple_domain_discharged=True,
            stages=["quotient", "glued-sheaf", "stalk-identification", "local-affineness"],
        )
    )
    assert v["result"] == "GluedScheme"


@pytest.mark.requirement("GM-MTH-026", "GM-ALG-037")
def test_t_sch_010(kernel: KernelProcess) -> None:
    refused(kernel.judge("morphism_obligations", property="smooth", request_decision=True), "F-SCH-PROPERTY-DECIDED")
    v = ok(kernel.judge("morphism_obligations", property="smooth"))
    assert v["property_asserted"] is False
    assert all(o["status"] == "open" for o in v["obligations"])


# ------------------------------------------------------------------------------------------------- Chapter 15
@pytest.mark.requirement("GM-MTH-035")
def test_t_hom_003(kernel: KernelProcess) -> None:
    # the simplicial chain complex of a circle (three vertices, three edges) over F_2: H^0 = 1, H^1 = 1
    c = {
        "p": 2,
        "lowest_degree": 0,
        "dims": [3, 3],
        "world": "F_2",
        "differentials": [[[1, 1, 0], [0, 1, 1], [1, 0, 1]]],
    }
    v = ok(kernel.judge("complex", complex=c, presentation="explicit-bounded"))
    assert [h["dimension"] for h in v["homology"]] == [1, 1]
    refused(kernel.judge("complex", complex=c, presentation="bounded"), "F-HOM-ABSTRACT-AS-EXPLICIT")
    bad = {**c, "dims": [1, 1, 1], "differentials": [[[1]], [[1]]]}
    refused(kernel.judge("complex", complex=bad, presentation="explicit-bounded"), "F-HOM-COMPLEX-UNVERIFIED")


@pytest.mark.requirement("GM-MTH-086")
def test_t_hom_007(kernel: KernelProcess) -> None:
    refused(kernel.judge("compare_worlds", first="F_2", second="Q"), "F-HOM-COEFFICIENT-WORLD")
    ok(kernel.judge("compare_worlds", first="F_2", second="Q", change_of_world=True))


@pytest.mark.requirement("GM-MTH-038")
def test_t_hom_006(kernel: KernelProcess) -> None:
    refused(kernel.judge("truncation", truncation=1, degree=2), "F-HOM-TRUNCATION-EXCEEDED")
    ok(kernel.judge("truncation", truncation=2, degree=2))


# ------------------------------------------------------------------------------------------------- Chapter 16
def expression(**over: Any) -> dict[str, Any]:
    e: dict[str, Any] = {
        "categories": [
            {"id": "DX", "geometry": "X", "coefficient": "Z/l", "universe": "U0", "derived_level": "D+"},
            {"id": "DY", "geometry": "Y", "coefficient": "Z/l", "universe": "U0", "derived_level": "D+"},
        ],
        "morphisms": [
            {
                "id": "f",
                "source": "X",
                "target": "Y",
                "available_operations": ["pullback", "pushforward", "shriek_push", "shriek_pullback"],
            }
        ],
        "objects": [{"id": "K", "category": "DY"}, {"id": "L", "category": "DX"}],
        "nodes": [
            {"id": "n1", "op": "object", "object": "K"},
            {"id": "n2", "op": "pullback", "morphism": "f", "args": ["n1"]},
            {"id": "n3", "op": "object", "object": "L"},
            {"id": "n4", "op": "tensor", "args": ["n2", "n3"]},
            {"id": "n5", "op": "pushforward", "morphism": "f", "args": ["n4"]},
        ],
        "roots": ["n5"],
    }
    e.update(over)
    return e


@pytest.mark.requirement("GM-MTH-039", "GM-MTH-040", "GM-ALG-063")
def test_t_six_001_002(kernel: KernelProcess) -> None:
    v = ok(kernel.judge("six_type", expression=expression()))
    assert v["typed_dag"] == {"n1": "DY", "n2": "DX", "n3": "DX", "n4": "DX", "n5": "DY"}
    assert v["evaluated"] is False
    refused(kernel.judge("six_value", operation="Rf_*"), "F-SIX-VALUE-RETURNED")
    wrong = expression(
        nodes=[
            {"id": "n1", "op": "object", "object": "L"},
            {"id": "n2", "op": "pullback", "morphism": "f", "args": ["n1"]},
        ],
        roots=["n2"],
    )
    o = refused(kernel.judge("six_type", expression=wrong), "F-SIX-PASSPORT-MISMATCH")
    assert "wrong variance" in o.detail
    cats = expression()["categories"]
    mismatched = expression(categories=[cats[0], {**cats[1], "derived_level": "Db"}])
    refused(kernel.judge("six_type", expression=mismatched), "F-SIX-PASSPORT-MISMATCH")


@pytest.mark.requirement("GM-MTH-079", "GM-MTH-078", "GM-MTH-041")
def test_t_six_003_013(kernel: KernelProcess) -> None:
    refused(
        kernel.judge("six_identity", expression=expression(), lhs="n5", rhs="n4", identity="ProjectionFormula"),
        "F-SIX-PASSPORT-MISMATCH",
    )
    v = ok(kernel.judge("six_identity", expression=expression(), lhs="n2", rhs="n4", identity="ProjectionFormula"))
    assert v["status"] == "O"
    assert all(o["status"] == "open" for o in v["obligations"])
    assert v["promotion_eligible"] is False


# ------------------------------------------------------------------------------------------------- Chapter 17
DIAG = {
    "vertices": {"a": 1, "b": 1, "c": 1},
    "edges": [
        {"id": "f", "source": "a", "target": "b"},
        {"id": "g", "source": "b", "target": "c"},
        {"id": "h", "source": "a", "target": "c"},
    ],
    "relations": [{"from": "a", "left": ["f", "g"], "right": ["h"]}],
}


@pytest.mark.requirement("GM-MUE-002", "GM-ALG-064")
def test_t_mot_001(kernel: KernelProcess) -> None:
    v = ok(kernel.judge("diagram", diagram=DIAG, max_vertices=4, max_edges=4))
    assert v["kind"] == "finite_nori_style_diagram"
    refused(
        kernel.judge("diagram", diagram=DIAG, max_vertices=4, max_edges=4, label="ChowMotive"), "F-MOT-NAME-OVERREACH"
    )


def test_realisation_relations(kernel: KernelProcess) -> None:
    good = {"f": [[2]], "g": [[3]], "h": [[6]]}
    assert ok(kernel.judge("realisation", diagram=DIAG, realisation=good))["relations_checked"] is True
    refused(kernel.judge("realisation", diagram=DIAG, realisation={**good, "h": [[5]]}), "F-MOT-FINITE-AS-EQUIVALENT")


@pytest.mark.requirement("GM-MUE-041")
def test_t_mot_011(kernel: KernelProcess) -> None:
    r1 = {"f": [[2]], "g": [[3]], "h": [[6]]}
    r2 = {"f": [[4]], "g": [[3]], "h": [[12]]}
    comp = {"a": [[1]], "b": [[2]], "c": [[2]]}
    v = ok(kernel.judge("compatibility", diagram=DIAG, first=r1, second=r2, comparison=comp))
    assert v["compatible"] is True
    assert v["equivalence"] is False
    bad = ok(kernel.judge("compatibility", diagram=DIAG, first=r1, second={**r2, "g": [[5]]}, comparison=comp))
    assert bad["compatible"] is False
    assert bad["failing_face"] == "g"
    refused(
        kernel.judge("compatibility", diagram=DIAG, first=r1, second=r2, comparison=comp, read_as_equivalence=True),
        "F-MOT-FAN-AS-EQUIVALENCE",
    )


@pytest.mark.requirement("GM-MUE-007")
def test_t_mot_006(kernel: KernelProcess) -> None:
    v = ok(kernel.judge("idempotent", matrix=[[1, 0], [0, 0]], dim=2))
    assert q(v["image_dimension"]) == 1
    assert v["facade"] == "proxy"
    refused(kernel.judge("idempotent", matrix=[[1, 0], [0, [1, 1000]]], dim=2), "F-MOT-APPROX-PROJECTOR")


@pytest.mark.requirement("GM-MUE-005")
def test_t_mot_004(kernel: KernelProcess) -> None:
    ok(kernel.judge("disagreement", how="record", witness={"invariant": "dimension", "values": [1, 2]}))
    for how in ("average", "reconcile", "select"):
        refused(kernel.judge("disagreement", how=how), "F-MOT-DISAGREEMENT-RECONCILED")


# ------------------------------------------------------------------------------------------------- Chapter 18
@pytest.mark.requirement("GM-MTH-051")
def test_t_prx_008(kernel: KernelProcess) -> None:
    refused(kernel.judge("plane", antecedents=["A", "B"], plane="B", promote=True), "F-PRX-TAINTED-PROMOTION")
    refused(kernel.judge("plane", antecedents=["A", "C"], plane="A"), "F-PRX-TAINT-DROPPED")
    refused(kernel.judge("plane", antecedents=["A"]), "F-PRX-PLANE-UNLABELLED")
    assert ok(kernel.judge("plane", antecedents=["A", "A"], plane="A", promote=True))["plane"] == "A"


@pytest.mark.requirement("GM-MTH-044")
def test_t_prx_001(kernel: KernelProcess) -> None:
    assert ok(kernel.judge("almost_zero", idempotent=[1, 0], module=[0, 3])) == "AlmostZeroNotZero"
    assert ok(kernel.judge("almost_zero", idempotent=[1, 0], module=[2, 0])) == "NotAlmostZero"
    refused(kernel.judge("almost_zero", module=[0, 3]), "F-PRX-IDEAL-IMPLICIT")


@pytest.mark.requirement("GM-MTH-045")
def test_t_prx_002(kernel: KernelProcess) -> None:
    conds = {"complete": "verified", "frobenius-surjective": "assumed", "rank-one": "unverifiable"}
    v = ok(kernel.judge("validation_report", conditions=conds))
    assert v["conclusion_scope"] == ["complete"]
    refused(
        kernel.judge("validation_report", conditions=conds, claimed_established=["frobenius-surjective"]),
        "F-PRX-ASSUMED-AS-VERIFIED",
    )


@pytest.mark.requirement("GM-MTH-048", "GM-ALG-084")
def test_t_prx_005(kernel: KernelProcess) -> None:
    data = {"ring": "Z_p", "ideal": "(p)", "frobenius_lift": "id", "nygaard_data": "N"}
    v = ok(kernel.judge("prism", data=data))
    assert set(v["axioms"].values()) == {"open"}
    for f in data:
        refused(kernel.judge("prism", data={k: x for k, x in data.items() if k != f}), "F-HAP-FIELDS-AS-AXIOMS")


@pytest.mark.requirement("GM-MTH-047")
def test_t_prx_004(kernel: KernelProcess) -> None:
    refused(
        kernel.judge("valuation_envelope", declared="ValuationInputEnvelope", expected="ValuationErrorEnvelope"),
        "F-PRX-ENVELOPE-IMPLICIT-CONVERSION",
    )
    ok(
        kernel.judge(
            "valuation_envelope",
            declared="ValuationInputEnvelope",
            expected="ValuationErrorEnvelope",
            explicit_conversion=True,
        )
    )
