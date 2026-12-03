"""M4-5: from certified not-separated obstructions to a scoped conjecture, its falsifier, value and recursion (C-2).

The engine mines certified pairs on spaces of diagonal forms, reads the gcd of their `s₋` differences, proposes
"equal local data force `s₋ ≡ s₋' (mod q)`" with its boundary, falsifies it on wider spaces, values it by the Lean
implication `mod_determines`, and recurses to the product formula. A wrong modulus is refuted by a certified
counterexample.
"""

from __future__ import annotations

from collections.abc import Iterator
from pathlib import Path

import pytest

from gaimua.attack.obstruction import ObstructionLedger
from gaimua.discover import conjecture as cj
from gaimua.kernel_client import KernelConfig, KernelProcess
from gaimua.store.eventlog import EventLog

pytestmark = pytest.mark.lean


@pytest.fixture(scope="module")
def k() -> Iterator[KernelProcess]:
    cfg = KernelConfig(call_timeout_s=1800)
    if not cfg.executable.is_file():
        pytest.skip("gaimua-kernel is not built")
    with KernelProcess(cfg) as kp:
        yield kp


@pytest.mark.requirement("GM-TGD-004", "GM-TGD-006", "GM-TGD-009", "GM-RMD-040", "GM-RMD-043")
def test_the_engine_proposes_and_tests_the_mod_4_conjecture(k: KernelProcess, tmp_path: Path) -> None:
    def call(m: str, p: dict[str, object]) -> dict[str, object]:
        return k.call(m, p).result  # type: ignore[arg-type]

    frozen = cj.freeze_campaign(call, "C-2-test")
    assert len(set(frozen["epochs"])) == 6
    pat = cj.mine(call, [((-1, 1, 2), r) for r in (2, 3, 4, 5)], ObstructionLedger(EventLog(tmp_path / "o.jsonl")))
    assert pat.modulus == 4
    assert min(pat.ranks) == 4
    main, boundary = cj.propose(call, pat)
    cj.falsify(call, main, [((-1, 1, 2), 6), ((-5, -1, 1, 5), 4)])
    # absences of refutation leave a research candidate; the finite spaces the kernel decided are lemmas
    assert (main.status, main.standing) == ("research-candidate", "live")
    assert main.outcomes == ["no-refutation-within-bound"] * 2
    assert len(main.lemmas) == 2
    cj.check_boundary(call, boundary, [((-1, 1, 2), 3), ((-1, 1, 2), 4)])
    assert (boundary.status, boundary.standing) == ("research-candidate", "live")
    v = cj.value(main, pat)
    assert v["survived"]
    assert v["conditional_efficacy"]["obstructions_explained"] == len(pat.differences)
    sub = cj.recurse(call, main, bound=6)
    assert (sub.status, sub.standing) == ("research-candidate", "live")
    assert sub.id in main.children
    order = cj.rank(call, [boundary, sub, main])
    assert order[0] == main.id  # the most kernel-decided implications among the survivors
    assert sorted(order) == sorted([main.id, boundary.id, sub.id])
    package = cj.seal(call, [main, boundary, sub])
    assert package["status"] == "research-candidate"
    assert package["proof_receipt_ref"] is None
    assert package["promotion_eligible"] is False
    assert package["novelty"] == "open"
    assert package["analyzer_status"] == "novelty-unresolved"
    assert package["published"]["form"] == "novelty-unresolved-pending-review"
    assert main.evidence[-1]["bounded"] == {"coverage": "every form of rank 4 with entries [-5, -1, 1, 5]",
                                            "result": "bounded-unknown"}  # fmt: skip
    book = cj.ConjectureLedger(EventLog(tmp_path / "c.jsonl"))
    for c in (main, boundary, sub):
        book.record(c)
    assert book.counts() == {"live": 3}
    closed = cj.close_campaign(call, [main, boundary, sub])
    assert closed == {"disposition": "CLOSED_PARTIAL", "counts": {"live": 3, "removed": 0, "screened-out": 0}}


@pytest.mark.requirement("GM-TGD-004", "GM-RMD-040")
def test_a_wrong_modulus_is_refuted(k: KernelProcess) -> None:
    def call(m: str, p: dict[str, object]) -> dict[str, object]:
        return k.call(m, p).result  # type: ignore[arg-type]

    c = cj.Conjecture("C-det-mod-8", "determination", "mod 8", {"modulus": 8}, "judge determines_mod", [])
    cj.falsify(call, c, [((-1, 1, 2), 4)])
    assert c.standing == "removed"  # removed by the replayed refutation, not ranked lower
    assert c.outcomes == ["replayed-refutation"]
    assert c.evidence[-1]["form"] == [2, 2, 2, 2]
    assert c.evidence[-1]["certificate"]["result"] == "certified"


@pytest.mark.requirement("GM-TGD-004")
def test_places_and_triviality(k: KernelProcess) -> None:
    assert cj.places((-15, 7, 1)) == [2, 3, 5, 7]
    assert cj.propose(lambda m, p: k.call(m, p).result, cj.Pattern())[0].standing == "screened-out"
