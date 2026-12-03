"""M3-3, Chapter 48: structure motifs and the lexicon (T-MTF-001 to T-MTF-027).

The confusable check of T-MTF-027 uses the skeleton of ring R1 (`GaiMua.Language.Lexicon.skeleton`, NFC followed by
the pinned subset of Cyrillic and Greek letters confusable with Latin ones).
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


MOTIF = {
    "support_occurrence_refs": [f"occ:{i}" for i in range(11)],
    "differences": ["argument order significant in W2"],
    "uncertainty": "medium",
    "scope": "three works, one edition each",
    "biases": ["shared author"],
    "counterinstances": ["same notation, different type", "data against property"],
    "source_binding_refs": ["[W1, p. 3]"],
    "recorded_as": "research-proposal",
}


@pytest.mark.requirement("GM-GML-022")
def test_t_mtf_001(kernel: KernelProcess) -> None:
    ok(kernel.judge("mot_motif", motif=MOTIF))
    refused(kernel.judge("mot_motif", motif={**MOTIF, "recorded_as": "assertion"}), "F-MOT-TOKEN-SEQUENCE")


@pytest.mark.requirement("GM-GML-023")
def test_t_mtf_002(kernel: KernelProcess) -> None:
    refused(kernel.judge("mot_layer", target="structural-role", source="surface-form"), "F-MOT-LAYER-COLLAPSED")


@pytest.mark.requirement("GM-GML-024")
def test_t_mtf_003(kernel: KernelProcess) -> None:
    refused(
        kernel.judge("mot_motif", motif={k: v for k, v in MOTIF.items() if k != "differences"}),
        "F-MOT-DIFFERENCES-DROPPED",
    )


@pytest.mark.requirement("GM-GML-025")
def test_t_mtf_004(kernel: KernelProcess) -> None:
    refused(kernel.judge("mot_hint", **{"as": "world-binding"}), "F-MOT-HINT-AS-ASSIGNMENT")
    ok(kernel.judge("mot_hint", **{"as": "clue"}))


@pytest.mark.requirement("GM-GML-026")
def test_t_mtf_005(kernel: KernelProcess) -> None:
    for use in ("canonicity", "weighted-admissibility"):
        refused(kernel.judge("mot_statistic", use=use), "F-MOT-FREQUENCY-ADMITS")
    ok(kernel.judge("mot_statistic", use="order-inspection"))


@pytest.mark.requirement("GM-GML-027")
def test_t_mtf_006(kernel: KernelProcess) -> None:
    refused(kernel.judge("mot_edge", kind="research", **{"as": "dependency"}), "F-MOT-EDGE-AS-DEPENDENCY")


@pytest.mark.requirement("GM-GML-028")
def test_t_mtf_007(kernel: KernelProcess) -> None:
    refused(kernel.judge("mot_scope", scope="single-school corpus", claim_scope="all uses"), "F-MOT-SCOPE-EXCEEDED")
    refused(kernel.judge("mot_motif", motif={k: v for k, v in MOTIF.items() if k != "biases"}), "F-MOT-SCOPE-EXCEEDED")


@pytest.mark.requirement("GM-GML-029")
def test_t_mtf_008(kernel: KernelProcess) -> None:
    refused(kernel.judge("mot_fragment", source_path="span:1", lost=["binding"]), "F-MOT-NORMALIZATION-LOSSY")
    ok(kernel.judge("mot_fragment", source_path="span:1", lost=["binding"], repaired_or_bounded=True))
    refused(kernel.judge("mot_fragment", source_path="", lost=[]), "F-MOT-NORMALIZATION-LOSSY")


@pytest.mark.requirement("GM-GML-030")
def test_t_mtf_009(kernel: KernelProcess) -> None:
    refused(
        kernel.judge("mot_grouping", profile="aspect:notation", **{"as": "equivalence-class"}),
        "F-MOT-NEIGHBOURHOOD-AS-CLASS",
    )
    ok(kernel.judge("mot_grouping", profile="aspect:notation", **{"as": "research-neighbourhood"}))


@pytest.mark.requirement("GM-GML-031")
def test_t_mtf_010(kernel: KernelProcess) -> None:
    refused(kernel.judge("mot_motif", motif={**MOTIF, "counterinstances": []}), "F-MOT-NO-COUNTEREXAMPLES")


@pytest.mark.requirement("GM-GML-032")
def test_t_mtf_011(kernel: KernelProcess) -> None:
    refused(kernel.judge("mot_singularise", evidence_values=3, recorded=1), "F-MOT-PREMATURE-SINGULAR")
    ok(kernel.judge("mot_singularise", evidence_values=3, recorded=3))


SIG = {"params": ["B"], "explicit": ["x"], "implicit": ["b"], "deps": [{"entry": "x", "on": ["B", "b"]}]}


@pytest.mark.requirement("GM-GML-033")
def test_t_mtf_012(kernel: KernelProcess) -> None:
    ok(kernel.judge("mot_signature", signature=SIG, arity=2, depends_on_base=True))
    refused(kernel.judge("mot_signature", signature=SIG, arity=1, depends_on_base=True), "F-MOT-ARITY-SUPPRESSED")
    unary = {"params": [], "explicit": ["x"], "implicit": [], "deps": []}
    refused(kernel.judge("mot_signature", signature=unary, arity=1, depends_on_base=True), "F-MOT-ARITY-SUPPRESSED")
    backwards = {**SIG, "deps": [{"entry": "B", "on": ["x"]}]}
    refused(kernel.judge("mot_signature", signature=backwards, arity=2, depends_on_base=True), "F-MOT-ARITY-SUPPRESSED")


@pytest.mark.requirement("GM-GML-034")
def test_t_mtf_013(kernel: KernelProcess) -> None:
    refused(kernel.judge("mot_sort", opaque=True, use="eliminate"), "F-MOT-OPAQUE-USED")
    ok(kernel.judge("mot_sort", opaque=True, use="mention"))


@pytest.mark.requirement("GM-GML-035")
def test_t_mtf_014(kernel: KernelProcess) -> None:
    refused(kernel.judge("mot_relation", have="translation", required="equivalence"), "F-MOT-TRANSLATION-AS-EQUALITY")
    ok(kernel.judge("mot_relation", have="equivalence", required="equivalence"))


@pytest.mark.requirement("GM-GML-036")
def test_t_mtf_015(kernel: KernelProcess) -> None:
    refused(
        kernel.judge("mot_variance", positions=2, declared=["covariant", "covariant"], inferred_from_order=True),
        "F-MOT-VARIANCE-INFERRED",
    )
    ok(kernel.judge("mot_variance", positions=2, declared=["covariant", "unknown"]))
    refused(kernel.judge("mot_variance", positions=2, declared=["functorial", "covariant"]), "F-MOT-VARIANCE-INFERRED")


@pytest.mark.requirement("GM-GML-037")
def test_t_mtf_016(kernel: KernelProcess) -> None:
    refused(
        kernel.judge("mot_merge", left="decl:a", right="decl:b", basis="renderings-coincide"),
        "F-MOT-PRESENTATION-MERGE",
    )
    ok(kernel.judge("mot_merge", left="decl:a", right="decl:a", basis="same-declaration"))


OLD = {"glyph": "⊗", "denotation": "tensor", "binder": "none", "variance": "covariant", "world": "W", "version": 1}


@pytest.mark.requirement("GM-GML-038")
def test_t_mtf_017(kernel: KernelProcess) -> None:
    refused(kernel.judge("mot_update", old=OLD, new={**OLD, "binder": "binds-x"}), "F-MOT-SILENT-RESEMANTICISE")
    ok(kernel.judge("mot_update", old=OLD, new={**OLD, "binder": "binds-x", "version": 2}))


@pytest.mark.requirement("GM-GML-039")
def test_t_mtf_018(kernel: KernelProcess) -> None:
    v = ok(kernel.judge("mot_canonicalise", original="\U0001d400", normalised="A", distinction_lost=True))
    assert v["recorded_as"] == "partially-recovered"
    refused(
        kernel.judge(
            "mot_canonicalise", original="\U0001d400", normalised="A", distinction_lost=True, as_primitive=True
        ),
        "F-MOT-TYPOGRAPHY-ERASED",
    )


@pytest.mark.requirement("GM-GML-040")
def test_t_mtf_019(kernel: KernelProcess) -> None:
    refused(kernel.judge("mot_anchor", established=False, anchor="the universal object"), "F-MOT-PLACEHOLDER-ANCHOR")
    ok(kernel.judge("mot_anchor", established=False, anchor="unresolved"))


@pytest.mark.requirement("GM-GML-041")
def test_t_mtf_020(kernel: KernelProcess) -> None:
    refused(kernel.judge("mot_resolve", family="L", version="*", namespace="alg", world="W"), "F-MOT-KEY-INCOMPLETE")
    ok(kernel.judge("mot_resolve", family="L", version="1.2", namespace="alg", world="W"))


@pytest.mark.requirement("GM-GML-042")
def test_t_mtf_021(kernel: KernelProcess) -> None:
    refused(kernel.judge("mot_migrate", transition="merged", evidence=""), "F-MOT-MIGRATION-UNTYPED")
    refused(kernel.judge("mot_migrate", transition="split", evidence="agreement:x"), "F-MOT-MIGRATION-UNTYPED")
    refused(
        kernel.judge("mot_migrate", transition="unchanged", ambiguous_text=True, bound_to="new-version"),
        "F-MOT-MIGRATION-UNTYPED",
    )
    ok(
        kernel.judge(
            "mot_migrate",
            transition="split",
            evidence="dependency-analysis:d1",
            ambiguous_text=True,
            bound_to="old-version",
        )
    )


@pytest.mark.requirement("GM-GML-043")
def test_t_mtf_022(kernel: KernelProcess) -> None:
    refused(kernel.judge("mot_overload", declared_by_version=False, deterministic=True), "F-MOT-OVERLOAD-INFERRED")
    ok(kernel.judge("mot_overload", declared_by_version=True, deterministic=True))


@pytest.mark.requirement("GM-GML-044")
def test_t_mtf_023(kernel: KernelProcess) -> None:
    refused(
        kernel.judge("mot_successor", old=["reading:1", "reading:2"], new=["reading:1"]), "F-MOT-DENOTATION-DELETED"
    )
    ok(kernel.judge("mot_successor", old=["reading:1", "reading:2"], new=["reading:1"], resolved=["reading:2"]))


@pytest.mark.requirement("GM-GML-045")
def test_t_mtf_024(kernel: KernelProcess) -> None:
    refused(
        kernel.judge("mot_update", old=OLD, new={**OLD, "denotation": "smash product"}), "F-MOT-SILENT-RESEMANTICISE"
    )


@pytest.mark.requirement("GM-GML-046")
def test_t_mtf_025(kernel: KernelProcess) -> None:
    refused(
        kernel.judge("mot_renderings", nf_left="t1", nf_right="t1", judgment_left="ok", judgment_right="ambiguous"),
        "F-MOT-RENDERING-DIVERGENT",
    )
    ok(kernel.judge("mot_renderings", nf_left="t1", nf_right="t2", judgment_left="ok", judgment_right="ambiguous"))


@pytest.mark.requirement("GM-GML-047")
def test_t_mtf_026(kernel: KernelProcess) -> None:
    refused(kernel.judge("mot_rule", kind="formation-proposal", justification="j"), "F-MOT-RULE-SMUGGLED")
    ok(kernel.judge("mot_rule", kind="inference-rule", justification="derivation:1"))


@pytest.mark.requirement("GM-GML-142")
def test_t_mtf_027(kernel: KernelProcess) -> None:
    cyrillic_a = "а"  # CYRILLIC SMALL LETTER A
    refused(
        kernel.judge("mot_form", form=cyrillic_a, existing=["a"], collision_checked=False), "F-MOT-COLLISION-UNCHECKED"
    )
    refused(
        kernel.judge("mot_form", form=cyrillic_a, existing=["a"], collision_checked=True), "F-MOT-COLLISION-UNCHECKED"
    )
    ok(kernel.judge("mot_form", form=cyrillic_a, existing=["a"], collision_checked=True, resolution="qualification"))
    ok(kernel.judge("mot_form", form="b", existing=["a"], collision_checked=True))


@pytest.mark.requirement("GM-GML-029", "GM-GML-034", "GM-GML-039", "GM-GML-042")
def test_each_check_isolated(kernel: KernelProcess) -> None:
    r = refused(
        kernel.judge("mot_grouping", profile="", **{"as": "research-neighbourhood"}), "F-MOT-NEIGHBOURHOOD-AS-CLASS"
    )
    assert r.field == "comparison_profile"
    refused(kernel.judge("mot_relation", have="resemblance", required="resemblance"), "F-MOT-TRANSLATION-AS-EQUALITY")
    r = refused(kernel.judge("mot_canonicalise", original="", normalised=""), "F-MOT-TYPOGRAPHY-ERASED")
    assert r.field == "original"
    r = refused(kernel.judge("mot_migrate", transition="teleported", evidence=""), "F-MOT-MIGRATION-UNTYPED")
    assert r.field == "transition"
