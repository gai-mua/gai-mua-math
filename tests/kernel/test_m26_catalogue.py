"""M2.6-4, the method calculus (E4, E5, E6): positivity converters, invariant bridges, tower and averaging templates.

Every catalogue entry of status `proof` records the Lean statement its theorem proves; the kernel checks the theorem
against that statement, so an entry cannot claim more than its theorem. Entries of status `literature` name no
theorem and enter an argument only as hypotheses (E10).
"""

from __future__ import annotations

from typing import Any

import pytest

from gaimua import outcome
from gaimua.kernel_client import KernelProcess
from gaimua.method import MethodClient, load

pytestmark = pytest.mark.lean

REG = load()
CAT: list[dict[str, Any]] = REG.raw["catalogue"]
PROVED = [e for e in CAT if e["status"] == "proof"]
REQ = {"E4": "GM-MCL-013", "E5": "GM-MCL-014", "E6": "GM-MCL-015"}


def test_catalogue_shape() -> None:
    assert {e["capability"] for e in CAT} == {"E4", "E5", "E6"}
    assert len({e["id"] for e in CAT}) == len(CAT)
    for e in CAT:
        assert e["source"]
        if e["status"] == "literature":
            assert e["theorem"] == ""
        else:
            assert e["theorem"]
            assert e["statement"]


@pytest.mark.requirement("GM-MCL-013", "GM-MCL-014", "GM-MCL-015")
@pytest.mark.parametrize("entry", PROVED, ids=[e["id"] for e in PROVED])
def test_proved_entry_kernel_checked(kernel: KernelProcess, entry: dict[str, Any]) -> None:
    r = kernel.call("check", {"statement": entry["statement"], "proof": entry["theorem"], "heartbeats": 400000})
    assert isinstance(r.outcome, outcome.Success), (entry["id"], r.outcome)
    assert set(r.outcome.value["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"}


@pytest.mark.requirement("GM-MCL-013")
def test_literature_converters_listed() -> None:
    lit = {e["id"] for e in CAT if e["status"] == "literature" and e["capability"] == "E4"}
    assert lit == {"pringsheim", "landau", "rankin-selberg", "rallis-petersson", "weil-explicit-positivity"}


@pytest.mark.requirement("GM-MCL-014")
def test_bridge_in_the_search_space(method_client: MethodClient) -> None:
    g = method_client.gap("positivity.binary-form", "number-field-Q").outcome
    assert isinstance(g, outcome.Success), g
    (m,) = [p for p in g.value["plan"] if p["role"] == "measured-quantity"]
    assert m["entry"]["stand_in"].startswith("via explicit-formula:")
    assert m["entry"]["kind"] == "literature"


@pytest.mark.requirement("GM-MCL-015")
def test_remedies_resolve(kernel: KernelProcess) -> None:
    c = "GaiMua.Method.Catalogue"
    stmt = f"{c}.ledgerRemedies.all (fun r => {c}.templates.any (·.remedies.contains r)) = true"
    r = kernel.call("check", {"statement": stmt, "proof": f"{c}.remedies_resolve", "heartbeats": 400000})
    assert isinstance(r.outcome, outcome.Success), r.outcome


@pytest.fixture(scope="module")
def method_client(kernel: KernelProcess) -> MethodClient:
    return MethodClient(kernel)
