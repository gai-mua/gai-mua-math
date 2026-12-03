"""M3-2, Problem 4 (acceptance B2): the minimal extension procedure run on published obstructions.

The procedure is proved correct on finite Horn worlds in ring R1 (`GaiMua.Universe.MinimalExtension`). Here it is run,
through the kernel, on the obstruction of campaign K2 and on the role gaps of the M2.6 method registry in the number
field. The K2 answer is the extension the event took; the role-gap answers name what a successor world would have to
supply, recorded at status O.
"""

from __future__ import annotations

from typing import Any

import pytest

from gaimua.campaigns import p4
from gaimua.kernel_client import KernelProcess

pytestmark = pytest.mark.lean


@pytest.fixture(scope="module")
def ledger(kernel: KernelProcess) -> dict[str, Any]:
    return p4.run(kernel)


@pytest.mark.requirement("GM-TRE-012", "GM-TRE-057")
def test_p4_k2(ledger: dict[str, Any]) -> None:
    assert ledger["k2"]["extension"] == [(["F7"], "t with t^2=3"), (["t with t^2=3"], "roots of 3")]


@pytest.mark.requirement("GM-TRE-012", "GM-TRE-057")
def test_p4_role_gaps(ledger: dict[str, Any]) -> None:
    gaps = {g["skeleton"]: g for g in ledger["role_gaps"]}
    pos = gaps["positivity.binary-form"]
    assert pos["missing_roles"] == ["positive-form"]
    # one comparison and the transfer of the positive form along it: the missing object of the positivity route
    bridge, transfer = pos["extension"]
    assert bridge[0] == []
    assert bridge[1].startswith("comparison ")
    assert transfer == ([bridge[1]], "positive-form@number-field-Q")
    aux = gaps["aux-function.linear"]
    assert aux["missing_roles"] == ["auxiliary", "vanishing", "size-bound"]
    assert len(aux["extension"]) == 4
    assert all(g["status"].startswith("O") for g in ledger["role_gaps"])


def test_p4_minimality_is_the_kernels(kernel: KernelProcess) -> None:
    # dropping the bridge from the pool leaves no valid delta: the transfer alone does not fire
    w, q, _ = p4.role_gap("positivity.binary-form", "number-field-Q")
    w.pool = [r for r in w.pool if r[0]]
    assert p4.ask(kernel, w, q) is None
