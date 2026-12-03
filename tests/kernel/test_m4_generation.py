"""M4-3: certified obstructions determine the generation space; the B search; the invention loop.

The kernel states the generation space of every kind (`obstruction_space`); the gate starts an action only on a
certified obstruction and only inside that space. Worlds of correspondences are constructed by ring R1 from their
terms and the mirror of the search matches them; the guided search reaches `Λ` on products of curves and projective
spaces, every round driven by a certified span obstruction; a language gap is certified against every term up to its
bound; the determination judgment certifies when local data decide the signature and, when they do not, a pair.
The invention loop generalizes resolving terms by typed anti-unification, proves the obligation of the template with
the engine's own search, and admits it as a Lean-carried world.
"""

from __future__ import annotations

from collections.abc import Iterator
from pathlib import Path
from typing import Any

import pytest

from gaimua.attack.obstruction import CertifiedObstruction, Diagnostic, ObstructionLedger, certify
from gaimua.attack.search import Budget, Engine
from gaimua.discover import corr, gmls, invent
from gaimua.discover.aha import AhaLedger
from gaimua.discover.trigger import Gate, GenerationRefusal
from gaimua.kernel_client import KernelConfig, KernelProcess
from gaimua.proposers.premise import PremiseProposer
from gaimua.store.eventlog import EventLog

P, C, X = corr.proj, corr.curve, corr.prod
CONFIG = KernelConfig(call_timeout_s=600)


@pytest.fixture(scope="module")
def k() -> Iterator[KernelProcess]:
    if not CONFIG.executable.is_file():
        pytest.skip("gaimua-kernel is not built")
    with KernelProcess(CONFIG) as kp:
        yield kp


def caller(k: KernelProcess) -> corr.Call:
    def call(m: str, p: dict[str, Any]) -> dict[str, Any]:
        return k.call(m, p).result

    return call


def judge(k: KernelProcess, **p: Any) -> dict[str, Any]:
    return k.call("judge", p).result["outcome"]


@pytest.mark.lean
@pytest.mark.requirement("GM-TGD-006")
def test_the_kernel_states_the_generation_space(k: KernelProcess) -> None:
    o = judge(k, judgment="obstruction_space", kind="span")
    acts = {a["action"].removeprefix("GaiMua.Discover.Action."): a["theorem"] for a in o["value"]["space"]}
    assert acts == {
        "descendFromPieces": "GaiMua.Discover.term_algebraic",
        "newGenerator": "GaiMua.Discover.term_algebraic",
    }
    assert o["value"]["certifier"] == "GaiMua.Attack.span_sound"
    assert (
        judge(k, judgment="obstruction_space", kind="not-separated")["value"]["layer"] == "local attack (R1 checkers)"
    )
    assert judge(k, judgment="obstruction_space", kind="a hunch")["code"] == "F-TGD-GENERATION-UNCERTIFIED"


@pytest.mark.lean
@pytest.mark.requirement("GM-TGD-006")
def test_the_gate_refuses_diagnostics_and_actions_outside_the_space(k: KernelProcess) -> None:
    gate = Gate(caller(k))
    with pytest.raises(GenerationRefusal) as e:
        gate.authorize(Diagnostic("tactic-failed", (), "linarith failed"), "newGenerator")
    assert e.value.code == "F-TGD-GENERATION-UNCERTIFIED"
    w = corr.build(P(1))
    req = {
        "judgment": "corr_span",
        "world": P(1).wire(),
        "lefschetz": corr.wire(corr.lefschetz(w)),
        "target": corr.matj(w, corr.lambda_target(w)),
        "dim": 1,
        "terms": [corr.wire(corr.act(corr.DIAG))],
    }
    ob = certify(req, k.call("judge", req).result)
    assert isinstance(ob, CertifiedObstruction)
    assert gate.authorize(ob, "newGenerator").theorem == "GaiMua.Discover.term_algebraic"
    with pytest.raises(GenerationRefusal) as e:
        gate.authorize(ob, "refineCover")
    assert e.value.code == "F-TGD-ACTION-OUTSIDE-SPACE"


@pytest.mark.lean
@pytest.mark.requirement("GM-TGD-005")
@pytest.mark.parametrize("t", [X(P(2), P(1)), X(C(1), P(1)), X(C(1), C(1)), X(P(1), X(P(1), P(1)))], ids=str)
def test_the_mirror_is_the_world_ring_r1_constructs(k: KernelProcess, t: corr.WTerm) -> None:
    assert corr.mirror_matches(caller(k), corr.build(t))


@pytest.mark.lean
@pytest.mark.requirement("GM-TGD-005")
def test_a_generator_is_a_term_not_a_matrix(k: KernelProcess) -> None:
    w = corr.build(P(1))
    o = judge(
        k,
        judgment="corr_span",
        world=P(1).wire(),
        lefschetz=corr.wire(corr.lefschetz(w)),
        target=corr.matj(w, corr.lambda_target(w)),
        dim=1,
        terms=[[[1, 1], [0, 1]]],
    )
    assert o["code"] == "F-TGD-GENERATOR-SUPPLIED"
    bad = judge(
        k,
        judgment="corr_span",
        world=P(1).wire(),
        lefschetz=corr.wire(corr.lefschetz(w)),
        target=corr.matj(w, {(0, 0): corr.F(1)}),
        dim=1,
        terms=[],
    )
    assert bad["tag"] == "Rejection"  # the target is not Λ


@pytest.mark.lean
@pytest.mark.requirement("GM-TGD-005", "GM-TGD-006", "GM-TGD-011")
@pytest.mark.parametrize("t", [X(P(2), P(1)), X(C(1), P(1)), X(C(1), C(1))], ids=str)
def test_the_guided_search_reaches_lambda(k: KernelProcess, t: corr.WTerm, tmp_path: Path) -> None:
    led = ObstructionLedger(EventLog(tmp_path / "ob.jsonl"))
    aha = AhaLedger(EventLog(tmp_path / "aha.jsonl"), caller(k))  # every event judged by aha_admit
    c = corr.run_b(t, caller(k), corr.Books(led, aha, f"t-{t}"), [corr.language_source(2)])
    assert c.outcome == "B"
    assert all(r.action == "newGenerator" and r.obstruction for r in c.rounds[:-1])
    assert c.aha
    assert all(a["type"] == "generated" for a in c.aha)
    assert aha.counts()["generated"] == len(c.aha)
    replayed = aha.replay()
    assert replayed["tag"] == "Success", replayed
    assert (replayed["value"]["generated"], replayed["value"]["invented"]) == (len(c.aha), 0)
    assert len(led.log) == len(c.rounds) - 1


@pytest.mark.lean
@pytest.mark.requirement("GM-TGD-005")
def test_a_language_gap_is_certified_against_every_term(k: KernelProcess) -> None:
    w = corr.build(C(1))
    swap = corr.matj(w, {(2, 1): corr.F(1)})  # a₁ ↦ b₁: not a combination of the language's correspondences
    o = judge(k, judgment="language_gap", world=C(1).wire(), classes=2, factors=0, cups=1, compose=False, target=swap)
    assert o["value"]["class"] == "language-gap"
    assert o["value"]["terms"] == 5 + 5 * 5  # Δ, pr₁* and pr₂* of 1 and pt, and their cup products
    proj = corr.matj(w, {(1, 1): corr.F(1), (2, 2): corr.F(1)})  # the Künneth projector π₁ = Δ − π₀ − π₂
    assert (
        judge(k, judgment="language_gap", world=C(1).wire(), classes=2, factors=0, cups=1, compose=False, target=proj)[
            "value"
        ]["class"]
        == "no-gap"
    )


@pytest.mark.lean
@pytest.mark.requirement("GM-TGD-004")
def test_the_determination_judgment(k: KernelProcess) -> None:
    assert judge(k, judgment="determines", entries=[-2, -1, 1, 2], rank=2, primes=[2])["value"]["class"] == "determined"
    rep = k.call("judge", {"judgment": "determines", "entries": [-2, -1, 1, 2], "rank": 2, "primes": [3, 5, 7]}).result
    v = rep["outcome"]["value"]
    assert v["class"] == "local-invariant-obstruction"
    ob = certify({"judgment": "determines", "entries": [-2, -1, 1, 2], "rank": 2, "primes": [3, 5, 7]}, rep)
    assert isinstance(ob, CertifiedObstruction)
    assert ob.kind == "local-invariant"
    assert judge(k, judgment="determines", entries=[0, 1], rank=2, primes=[2])["code"] == "F-TGD-DETERMINES-UNCHECKED"


@pytest.mark.requirement("GM-TGD-006")
def test_typed_anti_unification() -> None:
    a = corr.act(corr.cup(corr.pull1(1), corr.pull2(3)))
    b = corr.act(corr.cup(corr.cup(corr.pull1(1), corr.pull1(2)), corr.pull2(0)))
    g = invent.lgg(a, b)
    assert g == ("act", ("cup", ("hole", "P1"), ("hole", "P2")))
    assert invent.matches(g, a)
    assert invent.matches(g, b)
    assert not invent.matches(g, corr.act(corr.cup(corr.fdiag(0), corr.pull2(1))))
    rs = [invent.Receipt("A", a), invent.Receipt("B", b), invent.Receipt("B", corr.act(corr.fdiag(0)))]
    mined = invent.mine(rs)
    assert [t.term for t in mined] == [g]
    assert invent.mine([invent.Receipt("A", a), invent.Receipt("A", b)]) == []  # one world is not a pattern


@pytest.mark.lean
@pytest.mark.requirement("GM-TGD-001", "GM-TGD-005")
def test_an_invented_operator_is_proved_and_admitted_by_the_engine(k: KernelProcess, tmp_path: Path) -> None:
    call = caller(k)

    def step_many(stmt: str, prefixes: list[list[str]]) -> list[dict[str, Any]]:
        return [
            call("tactic.step", {"statement": stmt, "tactics": p, "heartbeats": 400000})["outcome"] for p in prefixes
        ]

    def check(stmt: str, proof: str) -> dict[str, Any]:
        return call("check", {"statement": stmt, "proof": proof, "heartbeats": 800000})["outcome"]

    eng = Engine(PremiseProposer(call).propose, step_many, check)
    tpl = ("act", ("cup", ("hole", "P1"), ("hole", "P2")))
    f = invent.forge(call, tpl, "ext", eng, Budget(expansions=8, kernel_calls=80, seconds=180, width=8))
    assert f.attempt.outcome == "Success"
    assert f.admission is not None
    assert f.admission.admitted, f.admission
    assert f.sealed == {"proof_status": None, "independently_verified": False, "promotion_eligible": False}
    reg = invent.OperatorRegistry(EventLog(tmp_path / "ops.jsonl"), call)
    t = invent.Template(
        tpl,
        [
            invent.Receipt("P2×P1", corr.act(corr.cup(corr.pull1(1), corr.pull2(3)))),
            invent.Receipt("P1×P2", corr.act(corr.cup(corr.pull1(1), corr.pull2(3)))),
        ],
    )
    assert reg.promote(t, f) is not None
    assert [o.name for o in reg.operators({"ext": tpl})] == ["ext"]
    assert reg.promote(invent.Template(tpl, t.support[:1]), f) is None  # support in one world is not promoted


@pytest.mark.lean
@pytest.mark.requirement("GM-TGD-008", "GM-TGD-010")
def test_a_forged_operator_is_packaged_coupled_and_promoted(k: KernelProcess, tmp_path: Path) -> None:
    """M4-6 end to end: forge → GMLS package (notation, fidelity, bound receipt) → Chapter 55 → gate → registry."""
    call = caller(k)

    def step_many(stmt: str, prefixes: list[list[str]]) -> list[dict[str, Any]]:
        return [
            call("tactic.step", {"statement": stmt, "tactics": p, "heartbeats": 400000})["outcome"] for p in prefixes
        ]

    def check(stmt: str, proof: str) -> dict[str, Any]:
        return call("check", {"statement": stmt, "proof": proof, "heartbeats": 800000})["outcome"]

    eng = Engine(PremiseProposer(call).propose, step_many, check)
    tpl = ("act", ("cup", ("hole", "P1"), ("hole", "P2")))
    f = invent.forge(call, tpl, "extg", eng, Budget(expansions=8, kernel_calls=80, seconds=180, width=8))
    assert f.attempt.outcome == "Success"
    assert f.admission is not None
    assert f.admission.admitted
    pkg = gmls.forge_package(call, f)
    assert pkg.complete, pkg.record()
    assert pkg.notation is not None
    assert pkg.notation["symbol"] == "⊠extg"
    assert pkg.fidelity_seal == pkg.receipt_seal
    assert len(pkg.receipt_seal) == 64
    assert set(pkg.axioms) <= {"propext", "Classical.choice", "Quot.sound"}
    cyc = gmls.couple(call, pkg, "language-gap:" + "0" * 64, "gmls-test")
    assert cyc["terminal"] == "LANGUAGE_SUCCESSOR_PROPOSED"
    assert cyc["status"] == "R"
    assert [e["judgment"] for e in cyc["trace"] if e["tag"] != "Success"] == ["cyc_probe", "cyc_fragment"]
    reg = invent.OperatorRegistry(EventLog(tmp_path / "ops.jsonl"), call)
    t = invent.Template(tpl, [invent.Receipt("P2×P1", corr.act(corr.cup(corr.pull1(1), corr.pull2(3)))),
                              invent.Receipt("P1×P2", corr.act(corr.cup(corr.pull1(1), corr.pull2(3))))])  # fmt: skip
    assert reg.promote(t, f) is not None
    assert reg.decisions[-1].novelty == ["N2"]
    # the same entry again: equal on every coordinate, so not dominated; refused because the entry is not new
    assert reg.promote(t, f) is None
    refusal = reg.decisions[-1].refusal
    assert refusal is not None
    assert refusal["code"] == "F-TGD-LINEAGE-CYCLE"
    assert [o.name for o in reg.operators({"extg": tpl})] == ["extg"]
