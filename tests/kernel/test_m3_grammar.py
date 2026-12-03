"""M3-3, Chapter 50: grammar, formation and interpretation (T-GRM-001 to T-GRM-025).

The worked example of §50.14 is run by ring R1 (`GaiMua.Language.Grammar.judge`): the expression `lam x:A. f(x, y)`
in a context holding `x` and `y`, under three versions of the package — v1 (alpha-insensitive binding, shadowing
allowed), v2 (shadowing forbidden) and v3 (the binder sort narrowed).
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


LAM = {"name": "lam", "args": [{"binder_sorts": ["A"], "sort": "A"}], "result": "A"}
F = {"name": "f", "args": [{"binder_sorts": [], "sort": "A"}, {"binder_sorts": [], "sort": "A"}], "result": "A"}
V1 = {"version": "v1", "constructors": [LAM, F], "shadowing": True, "alpha_insensitive": True}
V2 = {**V1, "version": "v2", "shadowing": False}
V3 = {**V1, "version": "v3", "constructors": [{**LAM, "args": [{"binder_sorts": ["B"], "sort": "A"}]}, F]}
TERM = {
    "con": "lam",
    "args": [
        {
            "binders": [{"var": "x", "sort": "A"}],
            "body": {"con": "f", "args": [{"body": {"var": "x"}}, {"body": {"var": "y"}}]},
        }
    ],
}
CTX = [{"var": "x", "sort": "A"}, {"var": "y", "sort": "A"}]


def run(kernel: KernelProcess, pkg: dict[str, Any]) -> dict[str, Any]:
    return ok(kernel.judge("grm_judge", package=pkg, term=TERM, context=CTX, parsed=True))


@pytest.mark.requirement("GM-GML-070")
def test_t_grm_001(kernel: KernelProcess) -> None:
    v1, v2, v3 = run(kernel, V1), run(kernel, V2), run(kernel, V3)
    assert v1["stage"] == "formed"
    assert v2["scope"] == {"verdict": "refused", "reason": "illegal shadowing"}
    assert v2["formation"] == {"verdict": "not-attempted"}
    assert v3["scope"] == {"verdict": "accepted"}
    assert v3["formation"]["verdict"] == "refused"
    assert "binder sort mismatch" in v3["formation"]["reason"]
    for v in (v1, v2, v3):
        assert v["parse"] == {"verdict": "accepted"}
        ok(
            kernel.judge(
                "grm_verdicts", verdicts={k: v[k] for k in ("parse", "scope", "formation", "inference", "validation")}
            )
        )
    # a formation verdict with no scope verdict is a derived verdict
    refused(
        kernel.judge(
            "grm_verdicts",
            verdicts={
                "parse": {"verdict": "accepted"},
                "scope": {"verdict": "refused"},
                "formation": {"verdict": "accepted"},
            },
        ),
        "F-GRM-STAGES-CONFLATED",
    )


@pytest.mark.requirement("GM-GML-071")
def test_t_grm_002(kernel: KernelProcess) -> None:
    refused(kernel.judge("grm_metatheory", route="architecture"), "F-GRM-METATHEOREM-INFERRED")
    ok(kernel.judge("grm_metatheory", route="obligation:subject-reduction"))


@pytest.mark.requirement("GM-GML-072")
def test_t_grm_003(kernel: KernelProcess) -> None:
    refused(kernel.judge("grm_hierarchy", declared_by_package=False), "F-GRM-HIERARCHY-ASSUMED")


@pytest.mark.requirement("GM-GML-073")
def test_t_grm_004(kernel: KernelProcess) -> None:
    refused(kernel.judge("grm_structural", rule="weakening", declared=["exchange"]), "F-GRM-STRUCTURAL-ASSUMED")
    ok(kernel.judge("grm_structural", rule="exchange", declared=["exchange"]))


@pytest.mark.requirement("GM-GML-074")
def test_t_grm_005(kernel: KernelProcess) -> None:
    refused(kernel.judge("grm_read", stage="formation", claimed="truth"), "F-GRM-STAGES-CONFLATED")


@pytest.mark.requirement("GM-GML-075")
def test_t_grm_006(kernel: KernelProcess) -> None:
    refused(kernel.judge("grm_binding", source="surface-layout"), "F-GRM-BINDING-INFERRED")
    ok(kernel.judge("grm_binding", source="declared-signature"))


@pytest.mark.requirement("GM-GML-076")
def test_t_grm_007(kernel: KernelProcess) -> None:
    refused(kernel.judge("grm_alpha", alpha_insensitive=False), "F-GRM-ALPHA-ASSUMED")
    ok(kernel.judge("grm_alpha", alpha_insensitive=True))


@pytest.mark.requirement("GM-GML-077")
def test_t_grm_008(kernel: KernelProcess) -> None:
    unbound = {"con": "f", "args": [{"body": {"var": "x"}}, {"body": {"var": "z"}}]}
    v = ok(kernel.judge("grm_judge", package=V1, term=unbound, context=CTX, parsed=True))
    assert v["scope"]["verdict"] == "refused"
    refused(kernel.judge("grm_apply_rule", scope=v["scope"]), "F-GRM-RULE-REPAIRS")


SUBST = {
    "source": [{"var": "x", "sort": "A"}],
    "target": [{"var": "u", "sort": "A"}],
    "images": [{"var": "x", "image": "u"}],
    "unmapped": "identity",
    "under_binders": "capture-avoiding",
    "order": "left-to-right",
    "version": "v1",
}


@pytest.mark.requirement("GM-GML-078")
def test_t_grm_009(kernel: KernelProcess) -> None:
    ok(kernel.judge("grm_substitution", substitution=SUBST))
    refused(
        kernel.judge("grm_substitution", substitution={**SUBST, "target": [{"var": "u", "sort": "B"}]}),
        "F-GRM-SUBST-UNCHECKED",
    )
    refused(kernel.judge("grm_substitution", substitution={**SUBST, "order": ""}), "F-GRM-SUBST-UNCHECKED")


@pytest.mark.requirement("GM-GML-079")
def test_t_grm_010(kernel: KernelProcess) -> None:
    refused(kernel.judge("grm_read_substitution", **{"as": "judgment-preserved"}), "F-GRM-SUBST-AS-PRESERVATION")


@pytest.mark.requirement("GM-GML-080")
def test_t_grm_011(kernel: KernelProcess) -> None:
    v3 = run(kernel, V3)
    refused(kernel.judge("grm_require_formed", verdicts=v3), "F-GRM-SCOPED-AS-FORMED")
    ok(kernel.judge("grm_require_formed", verdicts=run(kernel, V1)))
    refused(kernel.judge("grm_read", stage="formation", claimed="derivability"), "F-GRM-STAGES-CONFLATED")


@pytest.mark.requirement("GM-GML-081")
def test_t_grm_012(kernel: KernelProcess) -> None:
    refused(kernel.judge("grm_compile_rule", modes=[], evidence=["e"], from_display=True), "F-GRM-DISPLAY-CONSUMED")
    ok(kernel.judge("grm_compile_rule", modes=["in", "out"], freshness=["x"], evidence=["derivation:1"]))


@pytest.mark.requirement("GM-GML-082")
def test_t_grm_013(kernel: KernelProcess) -> None:
    four = [
        {"kind": k, "validator": "validator:1", "evidence": f"e:{k}"}
        for k in ("context", "substitution", "equality", "structural-rule")
    ]
    ok(kernel.judge("grm_preservation", dispositions=four))
    refused(
        kernel.judge("grm_preservation", dispositions=[{"kind": "combined", "validator": "v", "evidence": "e"}]),
        "F-GRM-PRESERVATION-MERGED",
    )


@pytest.mark.requirement("GM-GML-083")
def test_t_grm_014(kernel: KernelProcess) -> None:
    refused(
        kernel.judge("grm_transition", current="validated", next="staged", validation_passed=False),
        "F-GRM-GUARD-BYPASSED",
    )
    refused(
        kernel.judge("grm_transition", current="staged", next="active", activated_by="package"), "F-GRM-GUARD-BYPASSED"
    )
    ok(kernel.judge("grm_transition", current="staged", next="active", activated_by="activation-authority"))
    refused(
        kernel.judge("grm_transition", current="proposed", next="validated", validation_passed=True),
        "F-GRM-GUARD-BYPASSED",
    )
    refused(kernel.judge("grm_new_version", initial="active"), "F-GRM-VERSION-INHERITS")


@pytest.mark.requirement("GM-GML-084")
def test_t_grm_015(kernel: KernelProcess) -> None:
    refused(kernel.judge("grm_certificate", **{"as": "proof-of-impossibility"}), "F-GRM-CERTIFICATE-AS-PROOF")


@pytest.mark.requirement("GM-GML-085")
def test_t_grm_016(kernel: KernelProcess) -> None:
    refused(kernel.judge("grm_suite", **{"as": "normalisation-theorem"}), "F-GRM-TESTS-AS-THEOREM")
    ok(kernel.judge("grm_suite", **{"as": "evidence-about-tested-cases"}))


@pytest.mark.requirement("GM-GML-086")
def test_t_grm_017(kernel: KernelProcess) -> None:
    refused(kernel.judge("grm_world", world="ambient"), "F-GRM-WORLD-AMBIENT")
    ok(kernel.judge("grm_world", world="world:W@3"))


CONDITIONS = [
    "world-pinned",
    "declarations-covered",
    "environment-typed",
    "denotations-exist",
    "logical-form-supported",
    "side-conditions-met",
]


@pytest.mark.requirement("GM-GML-087")
def test_t_grm_018(kernel: KernelProcess) -> None:
    r = refused(
        kernel.judge("grm_satisfaction", holding=[c for c in CONDITIONS if c != "declarations-covered"]),
        "F-GRM-SATISFACTION-UNCONDITIONED",
    )
    assert "declarations-covered" in r.detail
    ok(kernel.judge("grm_satisfaction", holding=CONDITIONS))
    refused(kernel.judge("grm_satisfaction", holding=CONDITIONS, as_label=True), "F-GRM-SATISFACTION-UNCONDITIONED")


@pytest.mark.requirement("GM-GML-088")
def test_t_grm_019(kernel: KernelProcess) -> None:
    refused(kernel.judge("grm_gap", kind="note", establishes=""), "F-GRM-GAP-AS-REMARK")
    ok(kernel.judge("grm_gap", kind="obligation", establishes="a carrier for the third symbol"))


@pytest.mark.requirement("GM-GML-089")
def test_t_grm_020(kernel: KernelProcess) -> None:
    refused(kernel.judge("grm_coherence", relation="agree"), "F-GRM-AGREEMENT-UNNAMED")


@pytest.mark.requirement("GM-GML-090")
def test_t_grm_021(kernel: KernelProcess) -> None:
    refused(
        kernel.judge("grm_coherence", relation="specified-isomorphism", isomorphism="iso:1", reported_strict=True),
        "F-GRM-ISO-SUPPRESSED",
    )
    refused(kernel.judge("grm_coherence", relation="specified-isomorphism"), "F-GRM-ISO-SUPPRESSED")
    ok(kernel.judge("grm_coherence", relation="specified-isomorphism", isomorphism="iso:1"))


@pytest.mark.requirement("GM-GML-091")
def test_t_grm_022(kernel: KernelProcess) -> None:
    refused(
        kernel.judge("grm_unresolved", blocks_assembly=True, invalidates_fragments=True), "F-GRM-FRAGMENTS-INVALIDATED"
    )
    ok(kernel.judge("grm_unresolved", blocks_assembly=True, invalidates_fragments=False))


@pytest.mark.requirement("GM-GML-092")
def test_t_grm_023(kernel: KernelProcess) -> None:
    refused(kernel.judge("grm_change", admitted=True, in_place=True, predecessor="i:1"), "F-GRM-ARTIFACT-MUTATED")
    ok(kernel.judge("grm_change", admitted=True, in_place=False, predecessor="i:1"))


@pytest.mark.requirement("GM-GML-093")
def test_t_grm_024(kernel: KernelProcess) -> None:
    refused(
        kernel.judge(
            "grm_contract",
            rely_on=["carriers"],
            must_not_infer=["completeness"],
            fidelity=[{"dimension": "overall", "value": "0.9"}],
        ),
        "F-GRM-FIDELITY-SCALAR",
    )
    ok(
        kernel.judge(
            "grm_contract",
            rely_on=["carriers"],
            must_not_infer=["completeness"],
            fidelity=[{"dimension": "sorts", "value": "complete"}, {"dimension": "symbols", "value": "2 of 3"}],
        )
    )


RULE = {
    "references": ["lam", "A"],
    "telescope": ["A", "x", "t"],
    "deps": [{"entry": "x", "on": ["A"]}, {"entry": "t", "on": ["A", "x"]}],
    "binder_boundaries": [["x"], ["x"]],
    "premises": ["p1", "p2"],
    "normalised_premises": ["p1", "p2"],
    "equality": "definitional",
    "input_status": ["R"],
    "status": "R",
}


@pytest.mark.requirement("GM-GML-141")
def test_t_grm_025(kernel: KernelProcess) -> None:
    declared = ["lam", "A"]
    ok(kernel.judge("grm_generated", declared=declared, rules=[RULE]))
    reordered = {**RULE, "telescope": ["x", "A", "t"]}
    r = refused(kernel.judge("grm_generated", declared=declared, rules=[reordered]), "F-GRM-STAGES-CONFLATED")
    assert "G2" in r.detail
    deleted = {**RULE, "normalised_premises": ["p1"]}
    r = refused(kernel.judge("grm_generated", declared=declared, rules=[deleted]), "F-GRM-STAGES-CONFLATED")
    assert "G4" in r.detail
    escalated = {**RULE, "status": "E"}
    r = refused(kernel.judge("grm_generated", declared=declared, rules=[escalated]), "F-GRM-STAGES-CONFLATED")
    assert "G6" in r.detail


@pytest.mark.requirement("GM-GML-078", "GM-GML-093")
def test_each_check_isolated(kernel: KernelProcess) -> None:
    dropped = {**SUBST, "source": [*SUBST["source"], {"var": "y", "sort": "A"}], "unmapped": "drop"}
    r = refused(kernel.judge("grm_substitution", substitution=dropped), "F-GRM-SUBST-UNCHECKED")
    assert r.field == "unmapped"
    fidelity = [{"dimension": "syntax", "value": "exact"}, {"dimension": "semantics", "value": "preserved"}]
    r = refused(
        kernel.judge("grm_contract", rely_on=[], must_not_infer=["x"], fidelity=fidelity), "F-GRM-FIDELITY-SCALAR"
    )
    assert r.field == "contract"
