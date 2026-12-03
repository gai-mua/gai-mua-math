"""M3-7 acceptance B7: the end-to-end campaigns C1 (world extension) and C2 (language gap).

Each campaign is run twice; the records agree byte for byte (the replay address of each is the digest of its whole
record), every judgment of the ledger is the kernel's with its consistency hash, every kernel step of C1 carries its
layer, and each terminal is the typed one its scope allows.
"""

from __future__ import annotations

from typing import Any

import pytest

from gaimua.campaigns import c1, c2
from gaimua.kernel_client import KernelProcess

pytestmark = pytest.mark.lean


@pytest.fixture(scope="module")
def runs(kernel: KernelProcess) -> dict[str, tuple[dict[str, Any], dict[str, Any]]]:
    return {"c1": (c1.run(kernel), c1.run(kernel)), "c2": (c2.run(kernel), c2.run(kernel))}


@pytest.mark.requirement("GM-GML-139", "GM-TRE-009")
@pytest.mark.parametrize("name", ["c1", "c2"])
def test_replay(kernel: KernelProcess, runs: dict[str, Any], name: str) -> None:
    a, b = runs[name]
    assert a["replay_address"] == b["replay_address"]
    assert a == b
    kh = kernel.call("info").consistency_hash
    assert {e["consistency_hash"] for e in a["ledger"]} == {kh}
    assert all(len(e["request_digest"]) == 64 for e in a["ledger"])


@pytest.mark.requirement("GM-TRE-051", "GM-TRE-048")
def test_c1(runs: dict[str, Any]) -> None:
    r, _ = runs["c1"]
    assert r["gap"]["role"] == "positive-form"
    assert r["gap"]["world"] == "number-field-Q"
    assert r["minimal_extension"]["missing_roles"] == ["positive-form"]
    assert [b for b, _ in r["minimal_extension"]["extension"]] == [
        [],
        ["comparison real-finite-sums -> number-field-Q"],
    ]
    assert {s["layer"] for s in r["kernel_steps"]} == {"L0", "L4", "L7"}
    stages = [e["stage"] for e in r["ledger"]]
    assert stages == sorted(
        stages, key=["gap", "intake", "minimal", "candidate", "execute", "transport", "ledger", "exit"].index
    )
    assert r["terminal"]["kind"] == "CONDITIONAL"
    assert r["terminal"]["status"] == "O"
    assert r["fold"]["obstructions"] == ["gap:positive-form@number-field-Q"]


@pytest.mark.requirement("GM-GML-134", "GM-GML-125")
def test_c2(runs: dict[str, Any]) -> None:
    r, _ = runs["c2"]
    assert r["gap"]["reading"].startswith("rejected")
    t = {o["op"]: o for o in r["notation"]["table"]}
    assert t["*"]["precedence"] > t["+"]["precedence"]
    assert r["grammar"]["status"].startswith("ungrounded")
    assert r["fidelity"]["pair"] == "1.faithful"
    refusals = {e["judgment"]: e.get("code") for e in r["ledger"] if e["tag"] == "Rejection"}
    assert refusals == {"cyc_probe": "F-CYC-PROBE-UNTHREADED", "cyc_fragment": "F-CYC-ACCEPTANCE-AS-ACTIVATION"}
    assert r["terminal"]["kind"] == "LANGUAGE_SUCCESSOR_PROPOSED"
    assert r["terminal"]["status"] == "R"
