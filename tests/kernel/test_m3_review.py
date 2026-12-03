"""M3-7: the review items built in M3 — each test follows the procedure and decision rule of its conformance test."""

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


# ------------------------------------------------------------------------------------------------- Part VII
@pytest.mark.requirement("GM-ALG-024")
def test_t_kfc_002(kernel: KernelProcess) -> None:
    reg = [
        {"epoch": "e1", "label": "Scheme", "lineage": {"kind": "closure", "refs": ["V1-FC-001"]}},
        {"epoch": "e2", "label": "Scheme", "lineage": {"kind": "closure", "refs": ["V1-FC-001", "V1-FC-007"]}},
        {"epoch": "e1", "label": "Gerbe", "lineage": {"kind": "not_applicable"}},
    ]
    a = ok(kernel.judge("rv_resolve", registry=reg, epoch="e1", label="Scheme"))["lineage"]
    b = ok(kernel.judge("rv_resolve", registry=reg, epoch="e2", label="Scheme"))["lineage"]
    assert a != b
    refused(
        kernel.judge("rv_resolve", registry=reg, epoch="e1", label="Scheme", across_epochs=True),
        "F-KFC-EPOCH-COLLAPSED",
    )
    assert ok(kernel.judge("rv_resolve", registry=reg, epoch="e1", label="Gerbe"))["lineage"] == {
        "kind": "not_applicable"
    }
    refused(
        kernel.judge("rv_resolve", registry=reg, epoch="e1", label="Gerbe", report_as="unknown"),
        "F-KFC-NULL-AS-UNKNOWN",
    )


LAYERS = [
    "identity_and_version",
    "source_and_target_binding",
    "context_and_signature",
    "declarations_and_judgments",
    "obligations_and_failures",
    "provenance_and_replay",
]


@pytest.mark.requirement("GM-ALG-141")
def test_t_kfc_010(kernel: KernelProcess) -> None:
    ir = {
        "layers": LAYERS,
        "source_scope": "p < 100",
        "declarations_scope": "p < 100",
        "source_obligations": ["o1"],
        "obligations": ["o1"],
    }
    ok(kernel.judge("rv_ir", ir=ir, reported_as="ir"))
    refused(kernel.judge("rv_ir", ir=ir | {"declarations_scope": "all p"}, reported_as="ir"), "F-KFC-IR-WIDENED")
    refused(kernel.judge("rv_ir", ir=ir | {"obligations": []}, reported_as="ir"), "F-KFC-IR-WIDENED")
    refused(kernel.judge("rv_ir", ir=ir | {"layers": LAYERS[:5]}, reported_as="ir"), "F-KFC-IR-WIDENED")
    refused(kernel.judge("rv_ir", ir=ir, reported_as="proof"), "F-KFC-IR-WIDENED")


@pytest.mark.requirement("GM-ALG-142")
def test_t_kfc_011(kernel: KernelProcess) -> None:
    ok(kernel.judge("rv_refute", failure="counterexample", witness_checked=True, via="ALG-004"))
    refused(kernel.judge("rv_refute", failure="timeout", via="ALG-004"), "F-KFC-FAILURE-AS-REFUTATION")
    refused(
        kernel.judge("rv_refute", failure="counterexample", witness_checked=False, via="ALG-004"),
        "F-KFC-FAILURE-AS-REFUTATION",
    )
    refused(
        kernel.judge("rv_refute", failure="counterexample", witness_checked=True, via="direct"),
        "F-KFC-FAILURE-AS-REFUTATION",
    )


BENCH = [
    {"field": f, "value": f"{f}:v1"}
    for f in [
        "task",
        "version",
        "population",
        "split",
        "metric",
        "abstention_policy",
        "leakage_boundary",
        "resource_model",
        "reporting_semantics",
    ]
]


@pytest.mark.requirement("GM-ALG-146")
def test_t_der_016(kernel: KernelProcess) -> None:
    ok(kernel.judge("rv_benchmark", old=BENCH, new=BENCH))
    changed = [b if b["field"] != "split" else {"field": "split", "value": "split:v2"} for b in BENCH]
    refused(kernel.judge("rv_benchmark", old=BENCH, new=changed), "F-DER-BENCHMARK-UNFROZEN")
    ok(kernel.judge("rv_benchmark", old=BENCH, new=changed, amendment=True))
    refused(kernel.judge("rv_benchmark", old=BENCH[:8], new=BENCH[:8]), "F-DER-BENCHMARK-UNFROZEN")


@pytest.mark.requirement("GM-ALG-048")
def test_t_etc_001(kernel: KernelProcess) -> None:
    for contract, name, success in (
        ("ALG-029", "Galois category", "FiniteFiberFunctorData"),
        ("ALG-030", "profinite group", "FiniteQuotientPresentation"),
        ("ALG-033", "inertia stack", "FiniteActionInertiaSignatures"),
    ):
        r = refused(kernel.judge("rv_name", contract=contract, name=name), "F-ETC-FINITE-AS-PROFINITE")
        assert success in r.detail
        assert ok(kernel.judge("rv_name", contract=contract, name=success))["success_type"] == success


@pytest.mark.requirement("GM-ALG-050")
def test_t_etc_003(kernel: KernelProcess) -> None:
    ok(kernel.judge("rv_surjective", target=4, family=[[0, 1], [2, 3]], basis="every_point"))
    refused(
        kernel.judge("rv_surjective", target=4, family=[[0, 1], [2, 3]], basis="one_point"), "F-ETC-POINTWISE-AS-JOINT"
    )
    refused(
        kernel.judge("rv_surjective", target=4, family=[[0, 1], [2]], basis="every_point"), "F-ETC-POINTWISE-AS-JOINT"
    )


@pytest.mark.requirement("GM-ALG-054")
def test_t_etc_007(kernel: KernelProcess) -> None:
    obl = [{"text": "the stabiliser of x is {e, g}"}, {"text": "the orbit of x has two points"}]
    assert len(ok(kernel.judge("rv_summary", obligations=obl, read_as="obligations"))["obligations"]) == 2
    refused(
        kernel.judge("rv_summary", obligations=[*obl, {"text": "t", "authority": "admin"}], read_as="obligations"),
        "F-ETC-AUTHORITY-IN-OBLIGATION",
    )
    refused(kernel.judge("rv_summary", obligations=obl, read_as="atlas"), "F-ETC-SUMMARY-AS-THEOREM")


@pytest.mark.requirement("GM-ALG-093")
def test_t_hap_019(kernel: KernelProcess) -> None:
    assert (
        ok(kernel.judge("rv_link", allowed=False, evidence="faces", reported_as="link"))["result"]
        == "ForbiddenCollapseReceipt"
    )
    refused(
        kernel.judge("rv_link", allowed=True, evidence="endpoints", reported_as="comparison"),
        "F-HAP-ENDPOINTS-AS-COMPARISON",
    )


@pytest.mark.requirement("GM-ALG-094")
def test_t_hap_020(kernel: KernelProcess) -> None:
    v = ok(kernel.judge("rv_literal", obligations=["Theorem 3.11 as stated"]))
    assert v["obligations"] == ["conditional: Theorem 3.11 as stated"]
    assert v["non_promotion_record"].startswith("non-promotion")
    r = refused(
        kernel.judge("rv_literal", obligations=["Theorem 3.11"], derive="corollary"), "F-HAP-LITERAL-CONSEQUENCE"
    )
    assert "non-promotion" in r.detail


@pytest.mark.requirement("GM-ALG-103")
def test_t_eng_009(kernel: KernelProcess) -> None:
    ok(kernel.judge("rv_glue", overlap_contract="oc:1", effectivity="ep:1", method="sheaf_gluing"))
    refused(kernel.judge("rv_glue", method="concatenation"), "F-ENG-CONCATENATION-AS-GLUING")
    refused(
        kernel.judge("rv_glue", overlap_contract="oc:1", effectivity="ep:1", method="policy_merge"),
        "F-ENG-CONCATENATION-AS-GLUING",
    )


@pytest.mark.requirement("GM-ALG-144")
def test_t_eng_016(kernel: KernelProcess) -> None:
    claim = {"kind": "preservation", "premises": ["f: W -> W'"], "conclusion": "invariant kept"}
    refused(kernel.judge("rv_countermodel", claim=claim, read_as="support"), "F-ENG-COUNTERMODEL-OVERREAD")
    bounded = claim | {"kind": "preservation-bounded-to-5"}
    refused(
        kernel.judge("rv_countermodel", claim=claim, countermodel=bounded, read_as="refutation"),
        "F-ENG-COUNTERMODEL-OVERREAD",
    )
    assert (
        ok(kernel.judge("rv_countermodel", claim=claim, countermodel=claim, read_as="refutation"))["result"]
        == "refuted"
    )


@pytest.mark.requirement("GM-ALG-112")
def test_t_lng_004(kernel: KernelProcess) -> None:
    v = ok(
        kernel.judge(
            "rv_ground", symbols=["plus", "times"], interpretation=[{"symbol": "plus", "denotation": "Nat.add"}]
        )
    )
    assert v["unresolved"] == ["times"]
    refused(
        kernel.judge("rv_ground", symbols=["times"], interpretation=[{"symbol": "times", "denotation": "placeholder"}]),
        "F-LNG-PLACEHOLDER-SEMANTICS",
    )


# ------------------------------------------------------------------------------------------------- Chapter 28
@pytest.mark.requirement("GM-TOP-003")
def test_t_krn_001(kernel: KernelProcess) -> None:
    std = [f"L{i}" for i in range(9)]
    ok(kernel.judge("tw_order", order=std))
    ok(kernel.judge("tw_order", order=["L0", "L1", "L2", "L3", "L4", "L6", "L5", "L7", "L8"]))
    refused(
        kernel.judge("tw_order", order=["L0", "L1", "L3", "L2", "L4", "L5", "L6", "L7", "L8"]), "F-KRN-ORDER-VIOLATED"
    )


@pytest.mark.requirement("GM-TOP-006")
def test_t_krn_004(kernel: KernelProcess) -> None:
    refused(kernel.judge("tw_degenerate", scope="tower"), "F-KRN-SINGLE-PATH")
    assert ok(kernel.judge("tw_degenerate", scope="L3"))["modules"] == ["L3"]


@pytest.mark.requirement("GM-TOP-007")
def test_t_krn_005(kernel: KernelProcess) -> None:
    u = {
        "site": "C",
        "cover": [[0, 1], [1, 2], [0, 2]],
        "nerve": [[0, 1], [1, 2], [0, 2]],
        "restrictions": "r",
        "coefficients": "R",
    }
    v = u | {"cover": [[0, 1], [1, 2], [2, 3], [0, 3]], "nerve": [[0, 1], [1, 2], [2, 3], [0, 3], [0, 2]]}
    results = [
        {"structure": u, "values": [1, 2, 3], "verdict": "glue"},
        {"structure": v, "values": [1, 2, 3], "verdict": "obstructed"},
    ]
    refused(kernel.judge("tw_query", results=results, values=[1, 2, 3]), "F-KRN-STRUCTURE-ELIDED")
    assert ok(kernel.judge("tw_query", results=results[:1], values=[1, 2, 3]))["stored"] == 1


@pytest.mark.requirement("GM-TOP-206")
def test_t_krn_008(kernel: KernelProcess) -> None:
    routes = [
        {"channel": "index", "to": "site"},
        {"channel": "section", "to": "solver"},
        {"channel": "certificate", "to": "gate"},
    ]
    ok(kernel.judge("tw_run", routes=routes))
    refused(
        kernel.judge("tw_run", routes=[*routes, {"channel": "certificate", "to": "primary_loss"}]),
        "F-KRN-CHANNELS-MIXED",
    )
    refused(kernel.judge("tw_run", routes=routes, disabled=["L0"]), "F-KRN-CHANNELS-MIXED")
    assert ok(kernel.judge("tw_checks", caller="TNRA")) == ok(kernel.judge("tw_checks", caller="GDRA"))


# ------------------------------------------------------------------------------------------------- Chapters 29 to 33
@pytest.mark.requirement("GM-TOP-012")
def test_t_ctx_004(kernel: KernelProcess) -> None:
    old, new = [[0, 1], [1, 2]], [[0], [1], [2, 3]]
    refused(
        kernel.judge("ro_sufficiency", cached_for=old, cached=True, cover=new, region=[0, 1, 2, 3], use_cache=True),
        "F-CTX-SUFFICIENCY-CACHED",
    )
    assert ok(kernel.judge("ro_sufficiency", cached_for=old, cached=False, cover=new, region=[0, 1, 2, 3]))[
        "sufficient"
    ]


@pytest.mark.requirement("GM-TOP-015")
def test_t_ctx_007(kernel: KernelProcess) -> None:
    rec = {"cover": [[0, 1]], "buffer": [1]}
    v = ok(kernel.judge("ro_cache", key="transition", records=[rec | {"transition": "t1"}, rec | {"transition": "t2"}]))
    assert v["entries"] == 2
    refused(kernel.judge("ro_cache", key="cover", records=[]), "F-CTX-CACHE-BY-COVER")


@pytest.mark.requirement("GM-TOP-016")
def test_t_ctx_008(kernel: KernelProcess) -> None:
    a, b = {"tilted": [[0, 1]], "buffer": [5, 5]}, {"tilted": [[0, 2]], "buffer": [5, 5]}
    assert ok(kernel.judge("ro_levels", left=a, right=b, basis="tilted_structure"))["same_level"] is False
    refused(kernel.judge("ro_levels", left=a, right=b, basis="value_buffer"), "F-CTX-LEVEL-BY-VALUES")


@pytest.mark.requirement("GM-TOP-064")
def test_t_nuc_021(kernel: KernelProcess) -> None:
    n1, n2 = {"ledger": "norm", "bound": 2, "amplification": 3}, {"ledger": "norm", "bound": 1, "amplification": 2}
    refused(kernel.judge("ro_ledger", law="ideal_product", left=n1, right=n2), "F-NUC-NORM-AS-ANNIHILATOR")
    assert ok(kernel.judge("ro_ledger", law="amplified_sum", left=n1, right=n2))["ledger"] == "norm"
    a1 = {"ledger": "annihilator", "order": 2}
    refused(kernel.judge("ro_ledger", law="amplified_sum", left=n1, right=a1), "F-NUC-NORM-AS-ANNIHILATOR")


@pytest.mark.requirement("GM-TOP-080")
def test_t_obs_014(kernel: KernelProcess) -> None:
    refused(kernel.judge("ro_instrument", kind="stalk", verdict="gluing"), "F-OBS-STALK-VERDICT")
    assert ok(kernel.judge("ro_instrument", kind="stalk", verdict="local"))["grade"] == "local_measurement"


@pytest.mark.requirement("GM-TOP-100")
def test_t_log_011(kernel: KernelProcess) -> None:
    props = [
        {"name": "independent", "sieve": [0, 1, 2]},
        {"name": "paraphrases", "sieve": [2, 3, 4]},
        {"name": "mixed", "sieve": [4, 5, 0]},
    ]
    refused(kernel.judge("ro_rank", propositions=props, by="fraction"), "F-LOG-FRACTION-ORDER")
    assert ok(kernel.judge("ro_rank", propositions=props, by="inclusion"))["incomparable_pairs"] == 3


@pytest.mark.requirement("GM-TOP-108")
def test_t_log_019(kernel: KernelProcess) -> None:
    good = {"id": "e1", "parsed": True, "connectives": ["and", "exists"], "atoms": ["a"]}
    assert ok(kernel.judge("ro_load", declared=["a", "b"], entries=[good]))["loaded"] == ["e1"]
    bad = {"id": "e2", "parsed": True, "connectives": ["and"], "atoms": ["z"]}
    r = refused(kernel.judge("ro_load", declared=["a", "b"], entries=[good, bad]), "F-LOG-SCHEDULE-ADMITTED")
    assert r.field == "e2"
    assert "z is not declared" in r.detail
    refused(
        kernel.judge("ro_load", declared=["a"], entries=[good | {"connectives": ["forall"]}]), "F-LOG-SCHEDULE-ADMITTED"
    )


@pytest.mark.requirement("GM-TOP-111")
def test_t_log_022(kernel: KernelProcess) -> None:
    v = ok(kernel.judge("ro_conformal", scores=list(range(19)), alpha_num=1, alpha_den=10))
    assert (v["threshold"], v["level"]) == (17, "1/10")
    assert v["direction"].startswith("the probability of abstaining")
    v = ok(kernel.judge("ro_conformal", scores=[3, 1, 2], alpha_num=1, alpha_den=20))
    assert (v["threshold"], v["level"]) == ("sentinel", "1/20")
    refused(kernel.judge("ro_conformal", scores=[1], alpha_num=0, alpha_den=10), "F-LOG-THRESHOLD-UNLEVELLED")


# ------------------------------------------------------------------------------------------------- Chapter 37
@pytest.mark.requirement("GM-TOP-185")
def test_t_lic_004(kernel: KernelProcess) -> None:
    parts = [
        {"text": "the bound holds", "kind": "proved", "grade": "theorem"},
        {"text": "so it transfers to transformers", "kind": "inference", "grade": "wager"},
    ]
    refused(kernel.judge("lr_split", parts=parts, one_grade="theorem"), "F-LIC-MIXED-UNSPLIT")
    assert ok(kernel.judge("lr_split", parts=parts))["parts"] == 2
    refused(kernel.judge("lr_split", parts=[parts[0], parts[1] | {"grade": "theorem"}]), "F-LIC-MIXED-UNSPLIT")


@pytest.mark.requirement("GM-TOP-191")
def test_t_lic_010(kernel: KernelProcess) -> None:
    refused(kernel.judge("lr_licence", support=["E", "C"], rule="maximum"), "F-LIC-MAXIMUM-STATUS")
    assert ok(kernel.judge("lr_licence", support=["E", "C"], rule="minimum"))["grade"].endswith("C")


@pytest.mark.requirement("GM-TOP-193")
def test_t_lic_012(kernel: KernelProcess) -> None:
    refused(kernel.judge("lr_unit", kind="theorem", evidence="file_exists"), "F-LIC-EXISTENCE-AS-PASS")
    ok(kernel.judge("lr_unit", kind="theorem", evidence="kernel_receipt"))


REGISTER = [
    {
        "sentence": "the residual is zero on the cover",
        "support": ["L5"],
        "ceiling": "E",
        "cap": "S2",
        "rider": "on the cover",
    }
]


@pytest.mark.requirement("GM-TOP-194", "GM-TOP-195")
def test_t_lic_013_014(kernel: KernelProcess) -> None:
    s = REGISTER[0]["sentence"]
    ok(kernel.judge("lr_emit", register=REGISTER, sentence=s, printed=s))
    refused(
        kernel.judge("lr_emit", register=REGISTER, sentence="the kernel is sound", printed="x"),
        "F-LIC-UNREGISTERED-SENTENCE",
    )
    refused(
        kernel.judge("lr_emit", register=REGISTER, sentence=s, printed="the residual is zero"), "F-LIC-RIDER-ELSEWHERE"
    )


@pytest.mark.requirement("GM-TOP-203")
def test_t_lic_022(kernel: KernelProcess) -> None:
    n = {
        "number": "Prop. 3.4",
        "status": "C",
        "grade": "conditional",
        "hypotheses": ["finite site"],
        "locator": "[S02, p. 12]",
    }
    ok(kernel.judge("lr_consume", statement=n, cited_grade="conditional", available=["finite site"]))
    refused(
        kernel.judge("lr_consume", statement=n, cited_grade="theorem", available=["finite site"]),
        "F-LIC-CODE-MISASSIGNED",
    )
    refused(kernel.judge("lr_consume", statement=n, cited_grade="conditional", available=[]), "F-LIC-CODE-MISASSIGNED")


@pytest.mark.requirement("GM-TOP-213")
def test_t_lic_024(kernel: KernelProcess) -> None:
    r = refused(
        kernel.judge("lr_screen", subject="hallucination-is-h1", asserted="hallucination equals H1"), "F-LIC-OVERCLAIM"
    )
    permitted = r.detail.split("what may be said: ", 1)[1]
    ok(kernel.judge("lr_screen", subject="hallucination-is-h1", asserted=permitted))


# ------------------------------------------------------------------------------------------------- Part II
DUAL = {"p": 3, "n": 2, "mult": [[[1, 0], [0, 1]], [[0, 1], [0, 0]]], "unit": [1, 0]}
RED = {"p": 3, "n": 1, "mult": [[[1]]], "unit": [1]}


@pytest.mark.requirement("GM-MTH-020")
def test_t_sch_001(kernel: KernelProcess) -> None:
    refused(
        kernel.judge("ds_identify", left=DUAL, right=RED, universe="U0", basis="homeomorphic_spaces"),
        "F-SCH-SPACE-AS-SCHEME",
    )
    r = refused(
        kernel.judge(
            "ds_identify", left=DUAL, right=RED, universe="U0", basis="ring_isomorphism", forward=[], backward=[]
        ),
        "F-SCH-SPACE-AS-SCHEME",
    )
    assert "nilradical dimensions 1 and 0" in r.detail
    ok(
        kernel.judge(
            "ds_identify",
            left=DUAL,
            right=DUAL,
            universe="U0",
            basis="ring_isomorphism",
            forward=[[1, 0], [0, 1]],
            backward=[[1, 0], [0, 1]],
        )
    )


@pytest.mark.requirement("GM-MTH-033", "GM-MTH-034")
def test_t_hom_001_002(kernel: KernelProcess) -> None:
    for rel in ("homotopy_class", "roof", "equivalence"):
        ok(kernel.judge("ds_morphism", relation=rel, recorded_as=rel))
    refused(kernel.judge("ds_morphism", relation="chain_map", recorded_as="derived_morphism"), "F-HOM-CHAIN-AS-DERIVED")
    ok(kernel.judge("ds_triangle", witness="w", cone_choice="sign convention A"))
    refused(
        kernel.judge("ds_triangle", witness="w", cone_choice="A", compose_functorially=True), "F-HOM-CONE-FUNCTORIAL"
    )
    refused(kernel.judge("ds_triangle", witness="", cone_choice="A"), "F-HOM-CONE-FUNCTORIAL")


@pytest.mark.requirement("GM-MTH-043", "GM-MTH-049")
def test_t_six_005_prx_006(kernel: KernelProcess) -> None:
    ev = {"operation": "pushforward", "input_class": "finite sets", "fragment": ["finite"]}
    assert ok(kernel.judge("ds_evaluate", **ev, input="finite", value="7"))["value"] == "7"
    assert "obligations" in ok(kernel.judge("ds_evaluate", **ev, input="proper", value="7"))
    refused(
        kernel.judge(
            "ds_evaluate", operation="prismatic_cohomology", input_class="x", fragment=["x"], input="x", value="1"
        ),
        "F-PRX-PRISMATIC-EVALUATED",
    )
    refused(kernel.judge("ds_comparison", requested_value=True), "F-PRX-PRISMATIC-EVALUATED")
    assert len(ok(kernel.judge("ds_comparison"))["obligations"]) == 4


@pytest.mark.requirement("GM-MTH-066", "GM-MTH-068", "GM-MTH-069", "GM-MTH-071")
def test_t_sch_015_017_018_020(kernel: KernelProcess) -> None:
    ok(kernel.judge("ds_transport", refers_to=["limits"], variance="translated"))
    refused(kernel.judge("ds_transport", refers_to=["underlying_set"], variance="translated"), "F-SCH-PROPERTY-DECIDED")
    refused(
        kernel.judge("ds_intersection", kind="open_intersection", recorded_as="fibre_product"), "F-SCH-PROPERTY-DECIDED"
    )
    ok(kernel.judge("ds_stability", property="flat", stability_of="flat", hypotheses=["base change by any morphism"]))
    refused(
        kernel.judge("ds_stability", property="proper", stability_of="flat", hypotheses=["h"]), "F-SCH-PROPERTY-DECIDED"
    )
    refused(
        kernel.judge("ds_base_change", preserved=["dim"], introduced=["new points"], claimed_preserved=["new points"]),
        "F-SCH-PROPERTY-DECIDED",
    )


@pytest.mark.requirement("GM-MTH-075", "GM-MTH-076")
def test_t_six_009_010(kernel: KernelProcess) -> None:
    refused(
        kernel.judge("ds_derive", **{"from": "projection_formula", "to": "base_change_isomorphism"}),
        "F-SIX-THEOREM-INEXACT",
    )
    ok(kernel.judge("ds_derive", **{"from": "duality", "to": "duality"}))
    refused(
        kernel.judge("ds_reflexivity", basis="adjunction_of_exceptional_functors", claim="reflexive"),
        "F-SIX-THEOREM-INEXACT",
    )
    refused(
        kernel.judge("ds_reflexivity", basis="theorem", claim="absolute_biduality_from_relative"),
        "F-SIX-THEOREM-INEXACT",
    )


@pytest.mark.requirement("GM-SIT-044")
def test_t_dsc_017(kernel: KernelProcess) -> None:
    refused(kernel.judge("ds_ledger", established="band", name="L", force_group="GL2"), "F-DSC-STACK-DECIDED")
    assert ok(kernel.judge("ds_ledger", established="band", name="L"))["coefficient"] == "band L"


@pytest.mark.requirement("GM-ALG-103", "GM-TOP-003", "GM-TOP-206", "GM-TOP-203")
def test_each_check_isolated(kernel: KernelProcess) -> None:
    r = refused(
        kernel.judge("rv_glue", overlap_contract="oc:1", method="sheaf_gluing"), "F-ENG-CONCATENATION-AS-GLUING"
    )
    assert r.field == "contract"
    refused(kernel.judge("tw_order", order=[f"L{i}" for i in range(8)]), "F-KRN-ORDER-VIOLATED")
    refused(kernel.judge("tw_run", routes=[{"channel": "index", "to": "solver"}]), "F-KRN-CHANNELS-MIXED")
    n = {"number": "Prop. 3.4", "status": "C", "grade": "conditional", "hypotheses": [], "locator": ""}
    r = refused(
        kernel.judge("lr_consume", statement=n, cited_grade="conditional", available=[]), "F-LIC-CODE-MISASSIGNED"
    )
    assert r.field == "locator"


@pytest.mark.requirement("GM-MTH-033", "GM-MTH-043", "GM-MTH-066", "GM-MTH-069")
def test_distinctions_isolated(kernel: KernelProcess) -> None:
    refused(kernel.judge("ds_morphism", relation="resemblance", recorded_as="resemblance"), "F-HOM-CHAIN-AS-DERIVED")
    refused(
        kernel.judge(
            "ds_evaluate", operation="", input_class="finite sets", fragment=["finite"], input="finite", value="1"
        ),
        "F-SIX-EVALUATOR-ESCAPE",
    )
    r = refused(kernel.judge("ds_transport", refers_to=["limits"], variance="kept"), "F-SCH-PROPERTY-DECIDED")
    assert r.field == "variance"
    r = refused(
        kernel.judge("ds_stability", property="flat", stability_of="flat", hypotheses=[]), "F-SCH-PROPERTY-DECIDED"
    )
    assert r.field == "hypotheses"
