"""M4-4: the method calculus in the loop — the positivity route on `curve-over-F5`, and the portfolio.

The literature stand-in (Castelnuovo–Severi) is set aside for an unconditional target, the role gap is certified by
`method.gap`, substitute search carries the Gram stand-in of `real-finite-sums` to the curve through the L8 gate, and
the kernel accepts Weil's bound for `y² = x³ + x` over 𝔽₅. The local attack is replayed with the proof of the
transport condition the engine found in the recorded run (out/m4/skeletons/M4-4.json); everything else runs.
"""

from __future__ import annotations

import json
from collections.abc import Iterator
from fractions import Fraction
from pathlib import Path
from typing import Any

import pytest

from gaimua.attack.obstruction import ObstructionLedger
from gaimua.attack.search import Attempt
from gaimua.attack.tasks import LocalTask
from gaimua.discover import promote, skeletons
from gaimua.discover.aha import AhaLedger
from gaimua.discover.tower import Tools
from gaimua.kernel_client import KernelConfig, KernelProcess
from gaimua.store.eventlog import EventLog

REG = Path(__file__).parents[1] / "src" / "gaimua" / "method" / "registry.json"
CONDITION_PROOF = (
    "by\n  intro r s\n  simp only [GaiMua.Method.Positivity.form, GaiMua.Method.Conditional.weilInst, "
    "GaiMua.Method.Instances.csInst]\n  simp [GaiMua.Method.Conditional.pointCount]\n"
    "  congr <;> norm_cast <;> norm_num"
)


@pytest.fixture(scope="module")
def km() -> Iterator[KernelProcess]:
    cfg = KernelConfig(imports=("GaiMua", "Mathlib"), start_timeout_s=900, call_timeout_s=300)
    if not cfg.executable.is_file():
        pytest.skip("gaimua-kernel is not built")
    with KernelProcess(cfg) as kp:
        yield kp


@pytest.mark.requirement("GM-TGD-006")
def test_gram_vectors_complete_the_square() -> None:
    f, g = skeletons.gram_vectors(5, 2, 1) or ([], [])
    assert sum(x * x for x in f) == 5
    assert 2 * sum(x * y for x, y in zip(f, g, strict=True)) == 2
    assert sum(y * y for y in g) == 1
    assert skeletons.gram_vectors(3, 2, 1) is None  # 3 − 1 = 2 is not a rational square: no rational vectors
    assert skeletons.count_points(5, 1, 0) == 4
    assert skeletons.weil_curve_F5().coefficients == (5, 2, 1)
    assert skeletons.gram_vectors(5, 2, 1) == ([Fraction(1), Fraction(2)], [Fraction(1), Fraction(0)])


@pytest.mark.lean
@pytest.mark.requirement("GM-TGD-003", "GM-TGD-006")
def test_the_positivity_route_on_the_curve(km: KernelProcess, tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    def call(m: str, p: dict[str, Any]) -> dict[str, Any]:
        return km.call(m, p).result

    def replay(task: LocalTask, _tools: Tools) -> tuple[Attempt, str]:
        assert task.statement.startswith("∀ r s : ℤ")
        return Attempt(task.statement, outcome="Success", proof=CONDITION_PROOF), "recorded"

    monkeypatch.setattr(skeletons, "routed", replay)
    led = ObstructionLedger(EventLog(tmp_path / "o.jsonl"))
    tools = Tools(call, lambda _t: None, lambda _s, _p: {}, led)  # pyright: ignore[reportArgumentType]
    st = skeletons.SkelTools(
        tools, json.loads(REG.read_text("utf-8")), led, AhaLedger(EventLog(tmp_path / "a.jsonl")), "t"
    )
    run = skeletons.run_skeleton(skeletons.weil_curve_F5(), st)
    assert run.outcome == "Success", run.steps
    steps = {s["step"]: s for s in run.steps}
    assert steps["literature-set-aside"]["roles"] == ["positive-form"]
    assert steps["plan"]["gaps"] == ["positive-form"]
    assert steps["transport-condition"]["from"] == "real-finite-sums"
    assert steps["L8-transport"]["geometric"] is False
    assert steps["glue"]["axioms"] == ["propext", "Classical.choice", "Quot.sound"]
    assert run.aha == [{"type": "generated", "role": "positive-form", "source": "real-finite-sums"}]
    assert len(led.log) == 1


@pytest.mark.lean
@pytest.mark.requirement("GM-MCL-017")
def test_the_portfolio_keeps_three_paradigms(km: KernelProcess) -> None:
    out = skeletons.portfolio(
        lambda m, p: km.call(m, p).result,
        "Weil bound, curve over F5",
        "curve-over-F5",
        ["positivity.binary-form", "aux-function.linear", "amplify.tensor-power"],
    )
    assert out["verdict"]["tag"] == "Success"
    assert [r["skeleton"] for r in out["routes"]] == [
        "positivity.binary-form",
        "aux-function.linear",
        "amplify.tensor-power",
    ]
    assert all(r["share"] for r in out["routes"])


@pytest.mark.lean
@pytest.mark.requirement("GM-TGD-008")
def test_a_removed_role_gap_is_promoted_and_reused(
    km: KernelProcess, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """The stand-in that removed the gap and its remedy pass the gate; the next run takes the stand-in from the
    registry (no new Aha event), and the kernel's check of the target still decides."""

    def call(m: str, p: dict[str, Any]) -> dict[str, Any]:
        return km.call(m, p).result

    def replay(task: LocalTask, _tools: Tools) -> tuple[Attempt, str]:
        return Attempt(task.statement, outcome="Success", proof=CONDITION_PROOF), "recorded"

    monkeypatch.setattr(skeletons, "routed", replay)
    led = ObstructionLedger(EventLog(tmp_path / "o.jsonl"))
    tools = Tools(call, lambda _t: None, lambda _s, _p: {}, led)  # pyright: ignore[reportArgumentType]
    reg = promote.Registry(EventLog(tmp_path / "registry.jsonl"), call)
    st = skeletons.SkelTools(
        tools,
        json.loads(REG.read_text("utf-8")),
        led,
        AhaLedger(EventLog(tmp_path / "a.jsonl")),
        "t",
        promoted=reg,
    )
    first = skeletons.run_skeleton(skeletons.weil_curve_F5(), st)
    assert first.outcome == "Success", first.steps
    steps = {s["step"]: s for s in first.steps}
    assert steps["promote-stand-in"]["admitted"], steps["promote-stand-in"]
    assert steps["promote-remedy"]["admitted"], steps["promote-remedy"]
    assert steps["promote-lemma"]["admitted"], steps["promote-lemma"]
    assert [r["kind"] for r in reg.active()] == ["stand-in", "remedy", "lemma"]
    ((stmt, proof),) = promote.lemmas_of(reg)()
    assert stmt.startswith("∀ r s : ℤ")
    assert proof == CONDITION_PROOF
    assert reg.dag()["acyclic"]
    second = skeletons.run_skeleton(skeletons.weil_curve_F5(), st)
    assert second.outcome == "Success", second.steps
    again = {s["step"]: s for s in second.steps}
    assert again["remedy"]["stand_in"] == steps["promote-stand-in"]["id"]
    assert "transport-condition" not in again
    assert second.aha == []
