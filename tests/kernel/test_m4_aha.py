"""M4-7 through the kernel: the Aha ledger as an R1 record and the emergence layer (T-TGD-011, T-TGD-012).

`aha_admit`, `aha_ledger`, `aha_trigger`, `aha_proposal` (`GaiMua.Discover.Aha`), the judged ledger of
`gaimua.discover.aha`, and the session-model tool `tools/m4_session.py`.
"""

from __future__ import annotations

import importlib.util
import json
from collections.abc import Iterator
from pathlib import Path
from typing import Any

import pytest

from gaimua.discover.aha import Aha, AhaLedger, AhaRefusal
from gaimua.kernel_client import KernelConfig, KernelProcess
from gaimua.store.eventlog import EventLog

pytestmark = pytest.mark.lean

D = "0" * 64
G = "1" * 64
OK = {"tag": "Success"}
TOOL = Path(__file__).resolve().parents[2] / "tools" / "m4_session.py"


@pytest.fixture(scope="module")
def k() -> Iterator[KernelProcess]:
    cfg = KernelConfig()
    if not cfg.executable.is_file():
        pytest.skip("gaimua-kernel is not built")
    with KernelProcess(cfg) as kp:
        yield kp


def caller(k: KernelProcess) -> Any:
    def call(m: str, p: dict[str, Any]) -> dict[str, Any]:
        return k.call(m, p).result

    return call


def generated(run: str, obstruction: str = D) -> Aha:
    return Aha(
        "generated",
        run,
        0,
        obstruction,
        "span",
        "newGenerator",
        "x",
        "GaiMua.Discover.b_sound",
        OK,
        attribution="GMUS",
        claimed=("N1",),
        evidence={"term": "x", "removed_obstruction": obstruction},
    )


@pytest.mark.requirement("GM-TGD-011")
def test_t_tgd_011_the_ledger_is_judged(k: KernelProcess, tmp_path: Path) -> None:
    led = AhaLedger(EventLog(tmp_path / "aha.jsonl"), caller(k))
    first = generated("r")
    led.admit(first)
    leap = Aha(
        "invented",
        "r",
        1,
        G,
        "language-gap",
        "forgeDefinition",
        "op x y",
        "GaiMua.Discover.language_gap_sound",
        OK,
        "op",
        parent=first.id,
        attribution="invention-loop",
        layer=1,
        gap_certificate=G,
        claimed=("N3", "N7"),
        evidence={"language_gap": G, "acceptance": True},
    )
    led.admit(leap)
    stored = [e["payload"] for e in led.log.events()]
    assert stored[1]["levels"] == ["N3"]  # N7 was claimed without its evidence: lowered
    session = Aha("session", "s", 0, D, "span", "newGenerator", "y", "t", OK, "session", attribution="session-model")
    led.admit(session)
    replayed = led.replay()
    assert replayed["tag"] == "Success", replayed
    v = replayed["value"]
    assert (v["generated"], v["invented"], v["session"]) == (1, 1, 1)
    with pytest.raises(AhaRefusal) as e1:
        led.admit(Aha("session", "t", 0, D, "span", "newGenerator", "z", "t", OK, attribution="GMUS"))
    assert e1.value.code == "F-TGD-ATTRIBUTION"
    with pytest.raises(AhaRefusal) as e2:
        led.admit(Aha("invented", "u", 0, D, "span", "forgeDefinition", "z", "t", OK, "op", attribution="GMLS"))
    assert e2.value.code == "F-TGD-AHA-MIXED"
    with pytest.raises(AhaRefusal) as e3:
        led.admit(
            Aha("generated", "v", 0, D, "span", "newGenerator", "z", "t", OK, parent="nowhere", attribution="GMUS")
        )
    assert e3.value.code == "F-TGD-LINEAGE-CYCLE"
    assert len(led.log.events()) == 3  # refused events are not appended


def rounds(*rs: tuple[bool, bool, bool, bool]) -> list[dict[str, bool]]:
    keys = ("generation_exhausted", "stand_ins_exhausted", "certified_obstruction", "reward_improved")
    return [dict(zip(keys, r, strict=True)) for r in rs]


STUCK = (True, True, True, True)
MOVING = (False, False, True, True)


@pytest.mark.requirement("GM-TGD-012")
def test_t_tgd_012_trigger_and_proposal(k: KernelProcess) -> None:
    ok = k.call("judge", {"judgment": "aha_trigger", "k": 2, "rounds": rounds(MOVING, STUCK, STUCK)}).result
    assert ok["outcome"]["value"]["trigger"] == "exhausted"
    early = k.call("judge", {"judgment": "aha_trigger", "k": 2, "rounds": rounds(STUCK, MOVING)}).result
    assert early["outcome"]["code"] == "F-TGD-EMERGENCE-UNTRIGGERED"
    record = {"kind": "operator", "model": "m", "prompt_digest": D, "reply_digest": D}
    flags = {"recorded_before_judgment": False, "judged_by_kernel": True}
    unrecorded = k.call("judge", {"judgment": "aha_proposal", **record, **flags}).result
    assert unrecorded["outcome"]["code"] == "F-PRP-PROPOSAL-UNRECORDED"


@pytest.mark.requirement("GM-TGD-012")
def test_the_session_tool_triggers_records_and_judges(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    spec = importlib.util.spec_from_file_location("m4_session", TOOL)
    assert spec is not None
    assert spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    monkeypatch.setattr(mod, "OUT", tmp_path / "session")
    (tmp_path / "rounds.json").write_text(json.dumps(rounds(STUCK, STUCK)), encoding="utf-8")
    (tmp_path / "request.txt").write_text("propose a generator", encoding="utf-8")
    reply = {"declarations": [{"name": "two", "kind": "definition", "source": "def two : Nat := 2"}],
             "witnesses": [{"carrier": "Nat", "term": "two"}], "obligations": []}  # fmt: skip
    (tmp_path / "reply.json").write_text(json.dumps(reply), encoding="utf-8")
    argv = ["--rounds", str(tmp_path / "rounds.json"), "--k", "2", "--kind", "world", "--model", "session-model",
            "--request", str(tmp_path / "request.txt"), "--reply", str(tmp_path / "reply.json")]  # fmt: skip
    assert mod.main(argv) == 0
    events = EventLog(tmp_path / "session" / "proposals.jsonl").events()
    assert [e["kind"] for e in events] == ["discover.session-proposal", "discover.session-proposal.verdict"]
    assert events[0]["payload"]["layer"] == "session"
    assert events[1]["payload"]["verdict"]["tag"] == "Success"
    (tmp_path / "rounds.json").write_text(json.dumps(rounds(MOVING, MOVING)), encoding="utf-8")
    assert mod.main(argv) == 1  # not triggered: nothing more is recorded
    assert len(EventLog(tmp_path / "session" / "proposals.jsonl").events()) == 2
