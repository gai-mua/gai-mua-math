"""M4-6: novelty levels are kept only with their evidence (M4-PLAN §1.12)."""

from __future__ import annotations

import pytest

from gaimua.discover import corr, forge, novelty

D = "a" * 64
OK = {"tag": "Success"}


@pytest.mark.requirement("GM-TGD-006")
def test_levels_need_their_evidence() -> None:
    a = novelty.assess(["N3", "N5"], {"language_gap": D, "acceptance": OK, "raise_kind": "categorical",
                                     "descent_compatible": True})  # fmt: skip
    assert a.kept == ["N3", "N5"]
    assert a.highest == "N5"
    assert a.nontriviality["NT-1"]
    assert a.analyzer_status == "novelty-unresolved"
    assert a.record()["published_form"] == "novelty-unresolved-pending-review"
    b = novelty.assess(["N3", "N5"], {"language_gap": "short", "acceptance": OK, "raise_kind": "categorical"})
    assert b.kept == []
    assert b.lowered == ["N3", "N5"]
    assert b.highest == "N0"
    c = novelty.assess(["N6"], {"term": "t", "removed_obstruction": D, "instances": ["one"]})
    assert c.kept == ["N1"]  # a claim of unification with one instance falls back to the combination it is
    assert c.lowered == ["N6"]
    with pytest.raises(ValueError, match="not a novelty level"):
        novelty.assess(["N9"], {})
    with pytest.raises(ValueError, match="not a novelty dimension"):
        novelty.assess(["N1"], {}, dimension="glamour")


@pytest.mark.requirement("GM-TGD-006")
def test_n2_and_n4_need_two_worlds_and_a_model() -> None:
    ev = {"template": "[(?P1 ∪ ?P2)]", "worlds": ["P2×P1", "P1×P2"], "preservation_theorem": "t", "admission": "w"}
    assert novelty.assess(["N2"], ev).kept == ["N2"]
    assert novelty.assess(["N2"], {**ev, "worlds": ["P2×P1", "P2×P1"]}).kept == []
    s = {"structure_decl": "structure Foo where", "admission": "w", "model": "⟨⟩"}
    assert novelty.assess(["N4"], s).kept == ["N4"]
    assert novelty.assess(["N4"], {**s, "structure_decl": "def foo := 1"}).kept == []


@pytest.mark.requirement("GM-TGD-005", "GM-TGD-006")
def test_the_poincare_class_restricts_to_theta() -> None:
    ext = corr.extend(corr.abelian(2), "add", 1)
    assert forge.restricts_to(corr.build(ext), ext)
    sub = corr.extend(corr.abelian(2), "sub", 1)
    assert forge.restricts_to(corr.build(sub), sub)
