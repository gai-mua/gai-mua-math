"""Part II conformance tests through the Lean kernel: Chapters 10 and 12 (finite categories, sites, sheaves)."""

from __future__ import annotations

import copy
from typing import Any

import pytest
from m2_fixtures import (
    BARE_COSPAN,
    F_1216,
    P_LE,
    PRETOPOLOGY_1216,
    PULLBACK_SQUARE,
    SITE_1216,
    TRIVIAL_1216,
    category,
    presheaf,
    pretopology_site,
    refl,
    sieves_site,
)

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


# ------------------------------------------------------------------------------------------------- Chapter 10
@pytest.mark.requirement("GM-MTH-010")
def test_t_cat_001(kernel: KernelProcess) -> None:
    adjacency = {"objects": [0, 1], "arrows": [{"id": 0, "source": 0, "target": 1}]}
    refused(kernel.judge("finite_category", presentation="Explicit", category=adjacency), "F-CAT-UNTYPED-GRAPH")
    assert isinstance(kernel.judge("record", shape="FiniteCategory", subject=PULLBACK_SQUARE), outcome.Success)
    v = ok(kernel.judge("finite_category", presentation="Explicit", category=PULLBACK_SQUARE))
    assert v["verified"] == ["typed", "units", "total", "unital", "associative"]
    broken = copy.deepcopy(PULLBACK_SQUARE)
    broken["composition"] = [e for e in broken["composition"] if (e["outer"], e["inner"]) != (6, 4)]
    o = refused(kernel.judge("finite_category", presentation="Explicit", category=broken), "F-CAT-UNTYPED-GRAPH")
    assert "total" in o.detail
    nonunit = copy.deepcopy(PULLBACK_SQUARE)
    for e in nonunit["composition"]:
        if (e["outer"], e["inner"]) == (1, 4):
            e["result"] = 8
    refused(kernel.judge("finite_category", presentation="Explicit", category=nonunit), "F-CAT-UNTYPED-GRAPH")


@pytest.mark.requirement("GM-MTH-012")
def test_t_cat_003(kernel: KernelProcess) -> None:
    for pres in ("GeneratorsRelations", "Oracle"):
        o = refused(
            kernel.judge("finite_category", presentation=pres, procedure="ALG-018", category=PULLBACK_SQUARE),
            "F-CAT-PRESENTATION-MISMATCH",
        )
        assert o.detail.startswith("unsupported")
        assert "Explicit finite presentation" in o.detail


@pytest.mark.requirement("GM-MTH-013")
def test_t_cat_004(kernel: KernelProcess) -> None:
    v = ok(kernel.judge("pullback", presentation="Explicit", category=BARE_COSPAN, cospan=[3, 4]))
    assert v["kind"] == "UniversalPropertyObligation"
    assert "object" not in v
    assert v["existence_obligation"]
    assert v["uniqueness_obligation"]
    assert v["naturality_obligations"]
    assert isinstance(kernel.judge("record", shape="UniversalPropertyObligation", subject=v), outcome.Success)
    v = ok(kernel.judge("pullback", presentation="Explicit", category=PULLBACK_SQUARE, cospan=[6, 7]))
    assert v["kind"] == "limit"
    assert v["object"] == 0
    assert v["equality_strength"] == "UniqueIsomorphism"
    assert [a["id"] for a in v["cone"]] == [4, 5]


@pytest.mark.requirement("GM-MTH-016")
def test_t_cat_008(kernel: KernelProcess) -> None:
    refused(kernel.judge("reindex", extra_obligations=[]), "F-CAT-CHOICE-UNDECLARED")
    refused(kernel.judge("reindex", choice_level="Chosen", extra_obligations=[]), "F-CAT-CHOICE-UNDECLARED")
    refused(
        kernel.judge("reindex", choice_level="Split", extra_obligations=["chosen-pullback-functor-functoriality"]),
        "F-CAT-CHOICE-UNDECLARED",
    )
    assert ok(kernel.judge("reindex", choice_level="Property", extra_obligations=[]))["extra_obligations"] == []
    v = ok(
        kernel.judge(
            "reindex",
            choice_level="Split",
            extra_obligations=["chosen-pullback-functor-functoriality", "reindexing-laws-hold-literally"],
        )
    )
    assert v["status"] == "O"
    assert len(v["extra_obligations"]) == 2


@pytest.mark.requirement("GM-MTH-018")
def test_t_cat_010(kernel: KernelProcess) -> None:
    square = {"id": "pf=qg", "left": [4, 6], "right": [5, 7]}
    other = {"id": "external", "left": [4], "right": [5]}
    o = refused(
        kernel.judge("commuting", presentation="Explicit", category=PULLBACK_SQUARE, obligations=[square, other]),
        "F-CAT-DIAGRAM-UNDISCHARGED",
    )
    assert "external" in o.detail
    v = ok(
        kernel.judge(
            "commuting",
            presentation="Explicit",
            category=PULLBACK_SQUARE,
            obligations=[square, {**other, "receipt": "rcpt:1"}],
        )
    )
    assert v["discharged"] == ["pf=qg", "external"]
    refused(kernel.judge("commuting", obligations=[square]), "F-CAT-DIAGRAM-UNDISCHARGED")


# ------------------------------------------------------------------------------------------------- Chapter 12
@pytest.mark.requirement("GM-ALG-038")
def test_t_scc_007(kernel: KernelProcess) -> None:
    ok(kernel.judge("poset", subject={"objects": [0, 1, 2, 3], "le": P_LE}))
    mutual = {"objects": [0, 1], "le": refl([0, 1], [(0, 1), (1, 0)])}
    o = refused(kernel.judge("poset", subject=mutual), "F-SCH-POSET-VIOLATED")
    assert "mutually comparable" in o.detail
    refused(kernel.judge("poset", subject={"objects": [0, 1], "le": [[0, 0]]}), "F-SCH-POSET-VIOLATED")
    nontrans = {"objects": [0, 1, 2], "le": refl([0, 1, 2], [(0, 1), (1, 2)])}
    refused(kernel.judge("poset", subject=nontrans), "F-SCH-POSET-VIOLATED")


@pytest.mark.requirement("GM-SIT-004")
def test_t_sit_001(kernel: KernelProcess) -> None:
    assert ok(kernel.judge("site", site=SITE_1216))["presentation"] == "CoveringSieves"
    assert ok(kernel.judge("site", site=PRETOPOLOGY_1216))["presentation"] == "Pretopology"
    no_max = sieves_site({0: [[1, 2]], 1: [[1]], 2: [[2]], 3: [[3]]})
    assert "maximality" in refused(kernel.judge("site", site=no_max), "F-SIT-AXIOM-UNVERIFIED").detail
    unstable = sieves_site({0: [[0], [1]], 1: [[1]], 2: [[2]], 3: [[3]]})
    assert "pullback stability" in refused(kernel.judge("site", site=unstable), "F-SIT-AXIOM-UNVERIFIED").detail
    nonlocal_ = sieves_site({0: [[0], [1, 2]], 1: [[1], [3]], 2: [[2], [3]], 3: [[3]]})
    assert "local character" in refused(kernel.judge("site", site=nonlocal_), "F-SIT-AXIOM-UNVERIFIED").detail
    bad_pretop = pretopology_site({0: [[0], [1, 2], [1, 2, 3]], 1: [[1]], 2: [[2], [2, 3]], 3: [[3]]})
    assert "stability" in refused(kernel.judge("site", site=bad_pretop), "F-SIT-AXIOM-UNVERIFIED").detail
    no_id = pretopology_site({0: [[1, 2], [1, 2, 3]], 1: [[1], [1, 3]], 2: [[2], [2, 3]], 3: [[3]]})
    assert "identity" in refused(kernel.judge("site", site=no_id), "F-SIT-AXIOM-UNVERIFIED").detail
    unrecorded = {k: v for k, v in SITE_1216.items() if k != "presentation"}
    refused(kernel.judge("site", site=unrecorded), "F-SIT-PRESENTATION-UNRECORDED")


@pytest.mark.requirement("GM-ALG-040")
def test_t_ssc_002(kernel: KernelProcess) -> None:
    unstable = sieves_site({0: [[0], [1]], 1: [[1]], 2: [[2]], 3: [[3]]})
    o = refused(kernel.judge("site", site=unstable), "F-SIT-AXIOM-UNVERIFIED")
    assert "the covering sieve [1] on 0 pulls back to [3] on 2" in o.detail


@pytest.mark.requirement("GM-SIT-005")
def test_t_sit_002(kernel: KernelProcess) -> None:
    for criterion in ("Equalizer", "Sieve"):
        v = ok(kernel.judge("sheaf", site=SITE_1216, presheaf=F_1216, criterion=criterion))
        # The presheaf is separated (one global section) and not a sheaf: three of the four matching families on
        # {V → U, W → U} have no amalgamation (BACKFILL BF-008: §12.16 prints `Neither`).
        assert v["verdict"] == "Separated", v
        fam = v["failing_family"]
        assert fam["object"] == 0
        assert fam["sieve"] == [1, 2]
        assert fam["amalgamations"] == 0
        assert v["scope"]["site"]
    for criterion in ("Equalizer", "Sieve"):
        v = ok(kernel.judge("sheaf", site=TRIVIAL_1216, presheaf=F_1216, criterion=criterion))
        assert v["verdict"] == "Sheaf"
        assert v["failing_family"] is None
    two_global = presheaf(
        {0: [0, 1], 1: [0, 1], 2: [0, 1], 3: [0]},
        {(0, 1): {0: 0, 1: 0}, (0, 2): {0: 0, 1: 0}, (0, 3): {0: 0, 1: 0}, (1, 3): {0: 0, 1: 0}, (2, 3): {0: 0, 1: 0}},
    )
    for criterion in ("Equalizer", "Sieve"):
        v = ok(kernel.judge("sheaf", site=SITE_1216, presheaf=two_global, criterion=criterion))
        assert v["verdict"] == "Neither"
        assert v["failing_family"]["amalgamations"] == 2
    refused(kernel.judge("sheaf", site=SITE_1216, presheaf=F_1216), "F-SIT-PRESENTATION-UNRECORDED")


@pytest.mark.requirement("GM-SIT-006")
def test_t_sit_003(kernel: KernelProcess) -> None:
    v = ok(kernel.judge("sheafify", site=SITE_1216, presheaf=F_1216, finite=True))
    assert v["kind"] == "Construction"
    assert v["verdict"] == "Sheaf"
    sizes = {e["object"]: len(e["elements"]) for e in v["sections"]}
    assert sizes == {0: 4, 1: 2, 2: 2, 3: 1}
    v = ok(kernel.judge("sheafify", site=SITE_1216, presheaf=F_1216, finite=False))
    assert v["kind"] == "UniversalPropertyObligation"
    assert "sections" not in v


@pytest.mark.requirement("GM-SIT-008")
def test_t_sit_005(kernel: KernelProcess) -> None:
    refused(kernel.judge("collapse", site=SITE_1216, object=0, sieve=[1]), "F-SIT-TRUTH-COLLAPSED")
    assert ok(kernel.judge("collapse", site=SITE_1216, object=0, sieve=[0])) is True
    assert ok(kernel.judge("collapse", site=SITE_1216, object=0, sieve=[])) is False
    # a sieve that is not closed is not a truth value: {V} and {W} covers U, so its closure contains U
    refused(kernel.judge("collapse", site=SITE_1216, object=0, sieve=[1, 2]), "F-SIT-TRUTH-COLLAPSED")


@pytest.mark.requirement("GM-ALG-039")
def test_t_ssc_001(kernel: KernelProcess) -> None:
    unstable = sieves_site({0: [[0], [1]], 1: [[1]], 2: [[2]], 3: [[3]]})
    o = refused(kernel.judge("sheaf", site=unstable, presheaf=F_1216, criterion="Equalizer"), "F-SIT-UNVALIDATED-SITE")
    assert o.detail.startswith("unsupported")
    assert "pullback stability" in o.detail


@pytest.mark.requirement("GM-ALG-042")
def test_t_ssc_004(kernel: KernelProcess) -> None:
    point = sieves_site({0: [[0], []]}, le=[[0, 0]])
    two = presheaf({0: [0, 1]}, {})
    o = refused(
        kernel.judge("sheaf", site=point, presheaf=two, criterion="Equalizer", assert_sheaf=True), "F-SIT-EMPTY-COVER"
    )
    assert "exactly one global section" in o.detail
    one = presheaf({0: [0]}, {})
    assert ok(kernel.judge("sheaf", site=point, presheaf=one, criterion="Sieve", assert_sheaf=True))["verdict"] == (
        "Sheaf"
    )


@pytest.mark.requirement("GM-ALG-143")
def test_t_ssc_010(kernel: KernelProcess) -> None:
    no_meet = sieves_site({0: [[0]], 1: [[1]], 2: [[2]]}, le=refl([0, 1, 2], [(1, 0), (2, 0)]))
    refused(kernel.judge("sheaf", site=no_meet, presheaf=F_1216, criterion="Equalizer"), "F-SIT-SITE-UNCONSTRUCTED")


@pytest.mark.requirement("GM-ALG-041")
def test_presheaf_functoriality(kernel: KernelProcess) -> None:
    bad_comp = presheaf(
        {0: [0], 1: [0, 1], 2: [0, 1], 3: [0, 1]},
        {(0, 1): {0: 0}, (0, 2): {0: 0}, (0, 3): {0: 1}, (1, 3): {0: 0, 1: 0}, (2, 3): {0: 0, 1: 0}},
    )
    o = refused(
        kernel.judge("sheaf", site=SITE_1216, presheaf=bad_comp, criterion="Equalizer"), "F-SIT-PRESHEAF-NOT-FUNCTORIAL"
    )
    assert "composition counterexample" in o.detail
    wrong_way = copy.deepcopy(F_1216)
    wrong_way["restrictions"].append({"from": 1, "to": 0, "map": [[0, 0], [1, 0]]})
    o = refused(
        kernel.judge("sheaf", site=SITE_1216, presheaf=wrong_way, criterion="Equalizer"),
        "F-SIT-PRESHEAF-NOT-FUNCTORIAL",
    )
    assert "wrong variance" in o.detail
    missing = copy.deepcopy(F_1216)
    missing["restrictions"] = [r for r in missing["restrictions"] if (r["from"], r["to"]) != (0, 3)]
    refused(kernel.judge("sheaf", site=SITE_1216, presheaf=missing, criterion="Sieve"), "F-SIT-PRESHEAF-NOT-FUNCTORIAL")


@pytest.mark.requirement("GM-MTH-010")
def test_category_laws_each_checked(kernel: KernelProcess) -> None:
    # one object, two non-identity endomorphisms a = 1, b = 2: a.a = b, a.b = b, b.a = a, b.b = a; total and unital,
    # not associative: (a.a).a = b.a = a while a.(a.a) = a.b = b
    nonassoc = category([0], [(0, 0, 0), (1, 0, 0), (2, 0, 0)], [(1, 1, 2), (1, 2, 2), (2, 1, 1), (2, 2, 1)])
    o = refused(kernel.judge("finite_category", presentation="Explicit", category=nonassoc), "F-CAT-UNTYPED-GRAPH")
    assert "associative" in o.detail
    # two parallel arrows f = 2, g = 3 : 0 -> 1, with id_1 . f = g: typed and total, the unit law fails
    nonunit = category([0, 1], [(0, 0, 0), (1, 1, 1), (2, 0, 1), (3, 0, 1)], [])
    for e in nonunit["composition"]:
        if (e["outer"], e["inner"]) == (1, 2):
            e["result"] = 3
    o = refused(kernel.judge("finite_category", presentation="Explicit", category=nonunit), "F-CAT-UNTYPED-GRAPH")
    assert "unit" in o.detail
