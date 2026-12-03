"""M4-2: L3 (refine the cover, change the topology), L8 (transport by logical form), LogicSpec, Topos-MoE.

On the site of places, refining finds the primes that separate certified pairs; when no prime up to the bound
separates a pair, the certified refinement-useless obstruction changes the topology by adding the real place. A
non-geometric conclusion is transported only with a proved extra condition. A world's logic is admitted as a Lean
object, so a classical logic needs the excluded middle in its truth values. Local tasks are routed to the experts in
order, and the receipt names its expert.
"""

from __future__ import annotations

from collections.abc import Iterator
from pathlib import Path
from typing import Any, cast

import pytest

from gaimua.attack.obstruction import ObstructionLedger
from gaimua.attack.search import Attempt, Budget
from gaimua.attack.tasks import LocalTask
from gaimua.discover import logic, tower
from gaimua.discover.aha import AhaLedger
from gaimua.discover.corr import Books
from gaimua.discover.places import REAL, FormSpace, run_places
from gaimua.discover.worlds import Decl, Witness, WorldSpec, admit
from gaimua.kernel_client import KernelConfig, KernelProcess
from gaimua.store.eventlog import EventLog

E = (-3, -2, -1, 1, 2, 3)


@pytest.fixture(scope="module")
def k() -> Iterator[KernelProcess]:
    cfg = KernelConfig()
    if not cfg.executable.is_file():
        pytest.skip("gaimua-kernel is not built")
    with KernelProcess(cfg) as kp:
        yield kp


@pytest.fixture(scope="module")
def km() -> Iterator[KernelProcess]:
    cfg = KernelConfig(imports=("GaiMua", "Mathlib"), start_timeout_s=900, call_timeout_s=300)
    if not cfg.executable.is_file():
        pytest.skip("gaimua-kernel is not built")
    with KernelProcess(cfg) as kp:
        yield kp


def books(tmp: Path) -> Books:
    return Books(ObstructionLedger(EventLog(tmp / "o.jsonl")), AhaLedger(EventLog(tmp / "a.jsonl")), "t")


def caller(k: KernelProcess) -> logic.Call:
    return lambda m, p: k.call(m, p).result


@pytest.mark.lean
@pytest.mark.requirement("GM-TGD-004", "GM-TGD-006")
@pytest.mark.parametrize("rank", [2, 3])
def test_refining_finds_the_places_that_decide(k: KernelProcess, rank: int, tmp_path: Path) -> None:
    b = books(tmp_path)
    r = run_places(FormSpace(E, rank), caller(k), b, [5, 7])
    assert r.outcome == "determined by the finite places"
    assert set(r.finite) == {2, 3, 5, 7}
    assert all(x["action"] == "refineCover" for x in r.rounds[:-1])
    assert b.aha.counts()["generated"] == len(r.rounds) - 1


@pytest.mark.lean
@pytest.mark.requirement("GM-TGD-004", "GM-TGD-006")
def test_useless_refinement_changes_the_topology(k: KernelProcess, tmp_path: Path) -> None:
    r = run_places(FormSpace((-1, 1, 2), 4), caller(k), books(tmp_path), [3])
    assert r.places[-1] == REAL
    assert r.rounds[-1]["action"] == "changeTopology"
    assert r.rounds[-1]["refinement"] == "useless"
    o = k.call(
        "judge", {"judgment": "refinement_useless", "form": [1, 1], "other": [-1, -1], "primes": [3], "bound": 13}
    )
    assert o.result["outcome"]["value"]["separating_primes"] == [2]


@pytest.mark.lean
@pytest.mark.requirement("GM-TGD-003")
def test_transport_by_logical_form(k: KernelProcess) -> None:
    call = caller(k)
    exists_like = logic.disj(logic.atom(0), logic.conj(logic.atom(1), logic.atom(2)))
    assert logic.transport(call, exists_like).geometric
    hodge_like = logic.implies(logic.atom(0), logic.atom(1))
    with pytest.raises(logic.TransportRefusal) as e:
        logic.transport(call, hodge_like)
    assert e.value.code == "F-TGD-TRANSPORT-NONGEOMETRIC"
    with pytest.raises(logic.TransportRefusal):
        logic.transport(call, hodge_like, ("(1 : Nat) = 2", "by decide"))
    t = logic.transport(call, hodge_like, ("(2 : Nat) + 2 = 4", "by decide"))
    assert not t.geometric
    assert t.condition


@pytest.mark.lean
@pytest.mark.requirement("GM-TGD-001", "GM-TGD-003")
def test_a_world_logic_is_a_lean_object(km: KernelProcess) -> None:
    call = caller(km)
    base = (Decl("GaiMua.Discover.sound", "reference"),)
    wit = (Witness("ℕ", "0"),)
    intu = WorldSpec("chain", base, wit, logic="GaiMua.Discover.LogicSpec.intuitionistic (Fin 3)")
    assert admit(call, intu).admitted
    boolean = WorldSpec("bool", base, wit, logic="GaiMua.Discover.LogicSpec.classicalIn Bool")
    assert admit(call, boolean).admitted
    fake = WorldSpec("fake", base, wit, logic="⟨Fin 3, true, false, fun _ _ => by decide⟩")
    assert not admit(call, fake).admitted  # the excluded middle fails in the three-element chain


@pytest.mark.requirement("GM-TGD-006")
def test_moe_routes_in_order_and_names_the_expert(monkeypatch: pytest.MonkeyPatch) -> None:
    calls: list[str] = []

    def fake_attack(task: LocalTask, ef: Any) -> Attempt:
        calls.append(ef)
        return Attempt(task.statement, outcome="Success" if ef == "premise" else "Timeout")

    monkeypatch.setattr(tower, "attack", fake_attack)
    b = Budget(expansions=2)
    experts = cast(Any, (("symbolic", "symbolic", b), ("premise", "premise", b), ("model", "model", b)))
    tools = tower.Tools(
        cast(Any, None), cast(Any, None), cast(Any, None), ObstructionLedger(EventLog(Path("unused.jsonl"))), experts
    )
    att, expert = tower.routed(LocalTask("Z", "c", "True"), tools)
    assert expert == "premise"
    assert att.outcome == "Success"
    assert calls == ["symbolic", "premise"]
