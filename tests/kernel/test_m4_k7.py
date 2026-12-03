"""Campaign K7 through the kernel (`eta_coefficients` against `curve_count`; BUILD-SOFTWARE §10)."""

from __future__ import annotations

from collections.abc import Iterator

import pytest

from gaimua.discover import round3
from gaimua.kernel_client import KernelConfig, KernelProcess

pytestmark = pytest.mark.lean


@pytest.fixture(scope="module")
def k() -> Iterator[KernelProcess]:
    cfg = KernelConfig(call_timeout_s=900)
    if not cfg.executable.is_file():
        pytest.skip("gaimua-kernel is not built")
    with KernelProcess(cfg) as kp:
        yield kp


@pytest.mark.requirement("GM-TGD-006")
def test_the_coefficients_are_the_traces_of_frobenius(k: KernelProcess) -> None:
    eta = k.call("judge", {"judgment": "eta_coefficients", "order": 40}).result["outcome"]["value"]["coefficients"]
    assert eta[:8] == [0, 1, -2, -1, 2, 1, 2, -2]
    for p in (13, 17, 19, 23, 29, 31, 37):
        alg = round3.poly_algebra(p, [0])
        out = k.call("judge", {"judgment": "curve_count", "algebra": alg, "a": [-13392 % p], "b": [-1080432 % p]})
        points = out.result["outcome"]["value"]["points"]
        assert p + 1 - points == eta[p]
    bad = k.call("judge", {"judgment": "eta_coefficients", "order": 0}).result["outcome"]
    assert bad["code"] == "F-GAT-EVIDENCE-ABSENT"
