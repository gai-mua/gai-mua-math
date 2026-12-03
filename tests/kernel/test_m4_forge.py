"""M4-6: the forge answers a certified language gap with a new construction (R-6, the invented Aha).

On a simple abelian surface (declared classes 1, θ, θ²), Λ is not reached by the diagonal, the pullbacks of the
declared classes and cup products: the kernel certifies the language gap. The forge, guided by the dual certificate,
pulls θ back along the group law; the extended world is admitted; Λ is reached through the new class (the Poincaré
class of Lieberman's proof), and the event is recorded as invented, with levels N3 and N5. A world without a group law
has no extension, and the kernel refuses one.
"""

from __future__ import annotations

from collections.abc import Iterator
from pathlib import Path
from typing import Any

import pytest

from gaimua.attack.obstruction import ObstructionLedger
from gaimua.discover import corr, forge
from gaimua.discover.aha import AhaLedger
from gaimua.discover.corr import Books
from gaimua.kernel_client import KernelConfig, KernelProcess
from gaimua.store.eventlog import EventLog


@pytest.fixture(scope="module")
def k() -> Iterator[KernelProcess]:
    cfg = KernelConfig(call_timeout_s=1800)
    if not cfg.executable.is_file():
        pytest.skip("gaimua-kernel is not built")
    with KernelProcess(cfg) as kp:
        yield kp


def caller(k: KernelProcess) -> Any:
    return lambda m, p: k.call(m, p).result


@pytest.mark.lean
@pytest.mark.requirement("GM-TGD-005")
@pytest.mark.parametrize("t", [corr.abelian(1), corr.abelian(2), corr.extend(corr.abelian(2), "add", 1)], ids=str)
def test_the_abelian_mirror_is_the_kernels_world(k: KernelProcess, t: corr.WTerm) -> None:
    assert corr.mirror_matches(caller(k), corr.build(t))


@pytest.mark.lean
@pytest.mark.requirement("GM-TGD-005", "GM-TGD-006")
def test_the_forge_invents_the_poincare_class(k: KernelProcess, tmp_path: Path) -> None:
    aha = AhaLedger(EventLog(tmp_path / "a.jsonl"))
    books = Books(ObstructionLedger(EventLog(tmp_path / "o.jsonl")), aha, "R-6/test")
    fr = forge.run_b_forged(corr.abelian(2), caller(k), books, cups=2)
    assert fr.base.outcome == "language-gap"
    assert fr.base.rounds[-1].action == "forgeDefinition"
    assert fr.chosen in {"A2+add*c1", "A2+sub*c1"}
    assert {s for s, v in fr.scores.items() if v} == {"A2+add*c1", "A2+sub*c1"}
    assert fr.admitted
    assert fr.extended is not None
    assert fr.extended.outcome == "B"
    assert fr.invented["levels"] == ["N3", "N5"]
    assert aha.counts()["invented"] == 1
    ev = next(e for e in aha.log.events() if e["payload"]["type"] == "invented")
    assert ev["payload"]["obstruction"] == fr.base.gap
    assert ev["payload"]["obstruction_kind"] == "language-gap"


@pytest.mark.lean
@pytest.mark.requirement("GM-TGD-005")
def test_no_group_law_no_extension(k: KernelProcess) -> None:
    assert forge.candidates(corr.prod(corr.proj(1), corr.proj(1))) == []
    v = k.call("judge", {"judgment": "corr_world", "world": corr.extend(corr.proj(1), "add", 1).wire()}).result
    assert v["outcome"]["value"]["admitted"] is False
