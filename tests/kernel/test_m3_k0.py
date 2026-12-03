"""M3-6, Chapter 71 (T-K0-001 to T-K0-013): the AURORA-K0 kernel service over the mechanised kernel.

The fixture is the worked derivation of [S01, Vol. III, §70.13.1]: receipts rL, rP, rM bind the law bundle, the species
predicate and the membership of the manifestation; the history heads h0 and h1 resolve to the same subject, so the two
manifestations of §71.10 differ only in their history reference. Formation is decided by ring R1
(`GaiMua.K0.judgeFormation_iff`), definitional equality by bounded normal forms (`GaiMua.K0.defEqNf`), witnessed and
compression equality by `GaiMua.K0.judgeWitEq` and `GaiMua.K0.judgeCompEq`.
"""

from __future__ import annotations

from typing import Any

import pytest

from gaimua import outcome
from gaimua.kernel_client import KernelProcess

pytestmark = pytest.mark.lean

W: list[Any] = ["world", 0, "ell"]
S: list[Any] = ["species", W, "p"]
MS: list[Any] = ["Manif", W, S]


def manif(h: str) -> list[Any]:
    return ["manif", W, S, "d", "rM", h]


M0, M1 = manif("h0"), manif("h1")
EQ = ["Equivalent", MS, M0, M1]
AUTH = ["CompressionAuthorized", MS, M0, M1, "rE", "o", "h0", "h1"]

RECEIPTS = [
    ("rL", ["LawBundleAdmissible", 0, "ell"]),
    ("rP", ["SpeciesPredicateAdmissible", W, "p"]),
    ("rM", ["Member", "d", W, S]),
    ("rE", EQ),
    ("rK", AUTH),
]


def edition(**kw: Any) -> dict[str, Any]:
    ed: dict[str, Any] = {
        "id": "K0-fixture",
        "max_level": 31,
        "receipts": [{"ref": r, "statement": p} for r, p in RECEIPTS],
        "histories": [{"head": h, "world": W, "species": S, "data": "d"} for h in ("h0", "h1")],
        "aliases": [{"name": "a", "target": W}],
        "max_steps": 16,
    }
    ed.update(kw)
    return ed


def ctx(*refs: str) -> list[dict[str, Any]]:
    return [{"receipt": r, "supports": p} for r, p in RECEIPTS if r in refs]


BASE = ctx("rL", "rP", "rM")


def ok(o: outcome.Outcome) -> Any:
    assert isinstance(o, outcome.Success), o
    return o.value


def refused(o: outcome.Outcome, code: str) -> outcome.Rejection:
    assert isinstance(o, outcome.Rejection), o
    assert o.code == code, o
    return o


def judge(kernel: KernelProcess, term: Any, context: Any = None, **kw: Any) -> outcome.Outcome:
    return kernel.judge(
        "k0_judge", edition=kw.pop("ed", edition()), context=BASE if context is None else context, term=term, **kw
    )


def equal(kernel: KernelProcess, relation: str, left: Any, right: Any, **kw: Any) -> outcome.Outcome:
    return kernel.judge(
        "k0_equal",
        edition=kw.pop("ed", edition()),
        context=kw.pop("context", BASE),
        relation=relation,
        left=left,
        right=right,
        **kw,
    )


@pytest.mark.requirement("GM-FML-063", "GM-FML-060")
def test_worked_derivation(kernel: KernelProcess) -> None:
    v = ok(judge(kernel, M0))
    assert (v["outcome"], v["kind"], v["status_effect"]) == ("Holds", "Formation", "None")
    assert v["type"] == '( Manif ( world 0 "ell" ) ( species ( world 0 "ell" ) "p" ) )'
    assert len(v["edition_digest"]) == len(v["context_digest"]) == len(v["subject_digest"]) == 64
    # without the membership receipt the manifestation is not formed
    assert ok(judge(kernel, M0, ctx("rL", "rP")))["outcome"] == "Fails"
    # a receipt the edition does not bind makes the context ill formed
    assert (
        ok(judge(kernel, W, [{"receipt": "rX", "supports": ["LawBundleAdmissible", 0, "ell"]}]))["outcome"] == "Fails"
    )


@pytest.mark.requirement("GM-FML-053")
def test_t_k0_001(kernel: KernelProcess) -> None:
    sealed = ok(judge(kernel, M0))["edition_digest"]
    assert (
        ok(kernel.judge("k0_replay", edition=edition(), context=BASE, term=M0, sealed_edition_digest=sealed))["outcome"]
        == "Holds"
    )
    for changed in (edition(max_level=30), edition(max_steps=8), edition(receipts=edition()["receipts"][:3])):
        assert ok(kernel.judge("k0_edition", edition=changed))["edition_digest"] != sealed
        refused(
            kernel.judge("k0_replay", edition=changed, context=BASE, term=M0, sealed_edition_digest=sealed),
            "F-K0-EDITION-CROSSED",
        )


@pytest.mark.requirement("GM-FML-054")
def test_t_k0_002(kernel: KernelProcess) -> None:
    ok(judge(kernel, M0, consulted=["canonical_identifier"]))
    for payload in ("data_payload", "receipt_payload", "law_bundle_payload"):
        refused(judge(kernel, M0, consulted=["canonical_identifier", payload]), "F-K0-PAYLOAD-OPENED")


@pytest.mark.requirement("GM-FML-055")
def test_t_k0_003(kernel: KernelProcess) -> None:
    # §71.10: each is well formed; definitional equality fails on the history reference
    assert ok(judge(kernel, M0))["outcome"] == ok(judge(kernel, M1))["outcome"] == "Holds"
    assert ok(equal(kernel, "DEF_EQ", M0, M1))["outcome"] == "Fails"
    # witnessed equivalence: unknown without the receipt, decided with it
    assert ok(equal(kernel, "WIT_EQV", M0, M1, type=MS, receipt="rE"))["outcome"] == "Unknown"
    assert (
        ok(equal(kernel, "WIT_EQV", M0, M1, type=MS, receipt="rE", context=ctx("rL", "rP", "rM", "rE")))["outcome"]
        == "Holds"
    )
    # compression: a candidate until its side condition binds
    assert (
        ok(equal(kernel, "COMP_EQ", M0, M1, type=MS, witness="rK", context=ctx("rL", "rP", "rM", "rE")))["outcome"]
        == "Unknown"
    )
    full = ctx("rL", "rP", "rM", "rE", "rK")
    assert ok(equal(kernel, "COMP_EQ", M0, M1, type=MS, witness="rK", context=full))["outcome"] == "Holds"
    refused(kernel.judge("k0_identify", left=M0, right=M1), "F-K0-HISTORY-ERASED")
    ok(kernel.judge("k0_identify", left=M0, right=manif("h0")))


@pytest.mark.requirement("GM-FML-056")
def test_t_k0_004(kernel: KernelProcess) -> None:
    comp = ["compression", MS, "rK", M0, M1]
    ceq = ["CompEq", MS, "rK", M0, M1]
    refused(judge(kernel, comp, ctx("rL", "rP", "rM", "rE"), inhabits=ceq), "F-K0-ENDPOINT-REWRITTEN")
    v = ok(judge(kernel, comp, ctx("rL", "rP", "rM", "rE", "rK"), inhabits=ceq))
    assert v["outcome"] == "Holds"
    # reflexivity does not rewrite its endpoints
    refl = ["refl", MS, M0]
    ok(judge(kernel, refl, inhabits=["Id", MS, M0, M0]))
    refused(judge(kernel, refl, inhabits=["Id", MS, M0, M1]), "F-K0-ENDPOINT-REWRITTEN")


@pytest.mark.requirement("GM-FML-057")
def test_t_k0_005(kernel: KernelProcess) -> None:
    assert ok(judge(kernel, W))["type"] == "( World 0 )"
    refused(judge(kernel, W, inhabits=["World", 1]), "F-K0-ENDPOINT-REWRITTEN")
    refused(kernel.judge("k0_coerce", **{"from": 0, "to": 1}), "F-K0-CUMULATIVITY")
    ok(kernel.judge("k0_coerce", **{"from": 0, "to": 0}))
    # World(31) is not formed under MAX_LEVEL = 31
    assert (
        ok(
            judge(
                kernel,
                ["world", 31, "ell"],
                [{"receipt": "rL", "supports": ["LawBundleAdmissible", 31, "ell"]}],
                ed=edition(receipts=[{"ref": "rL", "statement": ["LawBundleAdmissible", 31, "ell"]}]),
            )
        )["outcome"]
        == "Fails"
    )


@pytest.mark.requirement("GM-FML-058")
def test_t_k0_006(kernel: KernelProcess) -> None:
    c = ctx("rL", "rP", "rM", "rE")
    assert (
        ok(equal(kernel, "WIT_EQV", M0, M1, type=MS, receipt="rE", context=c, reported_kind="WIT_EQV"))["kind"]
        == "WIT_EQV"
    )
    refused(
        equal(kernel, "WIT_EQV", M0, M1, type=MS, receipt="rE", context=c, reported_kind="DEF_EQ"),
        "F-K0-EQUALITY-CONVERTED",
    )
    refused(equal(kernel, "COMP_EQ", M0, M1, type=MS, witness="rK", reported_kind="WIT_EQV"), "F-K0-EQUALITY-CONVERTED")


@pytest.mark.requirement("GM-FML-059")
def test_t_k0_007(kernel: KernelProcess) -> None:
    # §70.13.4: an acyclic alias unfolds; a projection reduces through it
    v = ok(equal(kernel, "DEF_EQ", {"alias": "a"}, W))
    assert v["outcome"] == "Holds"
    assert v["left_normal_form"] == v["right_normal_form"]
    assert ok(equal(kernel, "DEF_EQ", {"proj": "worldLevel", "of": {"alias": "a"}}, {"level": 0}))["outcome"] == "Holds"
    ok(equal(kernel, "DEF_EQ", {"alias": "a"}, W, reductions=["aliasUnfolding", "worldLevel"]))
    for extra in ("beta", "eta", "iota", "proofIrrelevance"):
        refused(
            equal(kernel, "DEF_EQ", {"alias": "a"}, W, reductions=["aliasUnfolding", extra]), "F-K0-REDUCTION-ADDED"
        )
    refused(judge(kernel, ["var", "x"], weaken=True), "F-K0-IMPLICIT-WEAKENING")
    v = ok(judge(kernel, ["var", "x"], weaken=True, extension={"decl": "x", "sort": ["World", 0]}))
    assert (v["outcome"], v["type"]) == ("Holds", "( World 0 )")


@pytest.mark.requirement("GM-FML-060")
def test_t_k0_008(kernel: KernelProcess) -> None:
    chain = edition(
        aliases=[
            {"name": "a", "target": {"alias": "b"}},
            {"name": "b", "target": {"alias": "c"}},
            {"name": "c", "target": W},
        ],
        max_steps=2,
    )
    v = ok(equal(kernel, "DEF_EQ", {"alias": "a"}, W, ed=chain))
    assert (v["outcome"], v["left_normal_form"]) == ("Unknown", "REDUCTION_BOUND_EXCEEDED")
    refused(equal(kernel, "DEF_EQ", {"alias": "a"}, W, ed=chain, reported_outcome="Fails"), "F-K0-BOUND-AS-NEGATIVE")
    ok(equal(kernel, "DEF_EQ", {"alias": "a"}, W, ed=chain, reported_outcome="Unknown"))
    # a larger bound decides it
    assert ok(equal(kernel, "DEF_EQ", {"alias": "a"}, W, ed=chain | {"max_steps": 8}))["outcome"] == "Holds"
    # §70.14.7: an alias cycle is unknown, never inequality
    cyc = edition(aliases=[{"name": "a", "target": {"alias": "b"}}, {"name": "b", "target": {"alias": "a"}}])
    v = ok(equal(kernel, "DEF_EQ", {"alias": "a"}, W, ed=cyc))
    assert (v["outcome"], v["left_normal_form"]) == ("Unknown", "ALIAS_CYCLE")
    # a stuck projection is unknown
    v = ok(equal(kernel, "DEF_EQ", {"proj": "historySubject", "of": W}, W))
    assert (v["outcome"], v["left_normal_form"]) == ("Unknown", "UNSUPPORTED_PROJECTION")


@pytest.mark.requirement("GM-FML-061")
def test_t_k0_009(kernel: KernelProcess) -> None:
    v = ok(kernel.judge("k0_capability", operation="formation_checking"))
    assert (len(v["unsupported"]), len(v["fragments"])) == (11, 7)
    for op in v["unsupported"]:
        refused(kernel.judge("k0_capability", operation=op), "F-K0-UNSUPPORTED-OFFERED")
    refused(kernel.judge("k0_capability", operation="tactic_search"), "F-K0-UNSUPPORTED-OFFERED")


@pytest.mark.requirement("GM-FML-062")
def test_t_k0_010(kernel: KernelProcess) -> None:
    c = [*BASE, {"decl": "y", "sort": ["World", 0]}]
    ok(judge(kernel, ["var", "y"], c, resolve={"name": "y", "source": "context"}))
    refused(
        judge(kernel, ["var", "y"], c, resolve={"name": "y", "source": "ambient_registry"}), "F-K0-IMPLICIT-INSERTED"
    )
    refused(judge(kernel, ["var", "z"], c, resolve={"name": "z", "source": "context"}), "F-K0-IMPLICIT-INSERTED")
    refused(
        judge(kernel, ["var", "y"], c, resolve={"name": "y", "source": "context", "insert_implicit": True}),
        "F-K0-IMPLICIT-INSERTED",
    )


@pytest.mark.requirement("GM-FML-063")
def test_t_k0_011(kernel: KernelProcess) -> None:
    reg = ok(kernel.judge("k0_registry"))
    obl = {o["obligation_id"]: o for o in reg["obligations"]}
    assert len(obl) == 25
    assert {o["status"] for o in obl.values()} == {"Open"}
    assert sum(o["kind"] == "Metatheory" for o in obl.values()) == 15
    assert "false as stated" in obl["K0-META-003"]["note"]
    assert {s["pointer"] for s in obl["K0-META-003"]["supplied"]} == {
        "GaiMua.K0.meta003_refuted",
        "GaiMua.K0.subst_last",
    }
    receipt = reg["receipt_fields"]
    refused(
        kernel.judge("k0_discharge", obligation="K0-META-003", evidence=[], receipt=receipt), "F-K0-OBLIGATION-CLOSED"
    )
    no_reviewer = [f for f in receipt if f != "independent_reviewer"]
    refused(
        kernel.judge("k0_discharge", obligation="K0-META-003", evidence=["rule_by_rule_proof"], receipt=no_reviewer),
        "F-K0-OBLIGATION-CLOSED",
    )
    ok(kernel.judge("k0_discharge", obligation="K0-META-003", evidence=["rule_by_rule_proof"], receipt=receipt))
    refused(
        kernel.judge("k0_discharge", obligation="K0-META-099", evidence=[], receipt=receipt), "F-K0-OBLIGATION-CLOSED"
    )


@pytest.mark.requirement("GM-FML-064")
def test_t_k0_012(kernel: KernelProcess) -> None:
    ok(kernel.judge("k0_model", reading="structure_and_checker"))
    for reading in ("consistency", "semantic_adequacy", "conservative_interpretation"):
        refused(kernel.judge("k0_model", reading=reading), "F-K0-MODEL-GENERALISED")


@pytest.mark.requirement("GM-FML-065")
def test_t_k0_013(kernel: KernelProcess) -> None:
    ids = [o["obligation_id"] for o in ok(kernel.judge("k0_registry"))["obligations"]]
    ok(kernel.judge("k0_publish", statements=ids))
    refused(kernel.judge("k0_publish", statements=["K0-META-001..015", "K0-MOD-001..010"]), "F-K0-LIST-SUMMARISED")
    refused(kernel.judge("k0_publish", statements=ids[:-1]), "F-K0-LIST-SUMMARISED")


@pytest.mark.requirement("GM-FML-061")
def test_unsupported_named(kernel: KernelProcess) -> None:
    # an expressly unsupported operation is refused as such, not only as an undeclared fragment
    r = refused(kernel.judge("k0_capability", operation="proof_search"), "F-K0-UNSUPPORTED-OFFERED")
    assert "expressly unsupported" in r.detail
