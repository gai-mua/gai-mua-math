"""The preregistered tests of Problems 16, 17 and 21 through the Lean kernel."""

from __future__ import annotations

import pytest

from gaimua.campaigns import prereg
from gaimua.kernel_client import KernelProcess

pytestmark = pytest.mark.lean


def test_manifest_frozen(kernel: KernelProcess) -> None:
    frozen = prereg.freeze(dict(prereg.P17_MANIFEST))
    changed = {**frozen, "instances": 10}
    with pytest.raises(prereg.PreregError):
        prereg.run_p17(kernel, changed)


def test_p17(kernel: KernelProcess) -> None:
    r = prereg.run_p17(kernel, prereg.freeze(dict(prereg.P17_MANIFEST)))
    assert r["typed"]["false_no_solution"] == 0
    assert r["typed_false_found"] == 0
    assert r["boolean"]["false_no_solution"] > 0
    assert r["supported"] is True


def test_p16(kernel: KernelProcess) -> None:
    r = prereg.run_p16(kernel, prereg.freeze(dict(prereg.P16_MANIFEST)))
    assert r["typed"]["false_glues"] == 0
    assert r["typed_missed_glues"] == 0
    assert r["untyped"]["false_glues"] > 0
    assert "remains open" in r["standing"]


@pytest.mark.requirement("GM-TOP-073")
def test_p21(kernel: KernelProcess) -> None:
    r = prereg.run_p21(kernel, prereg.freeze(dict(prereg.P21_MANIFEST)))
    assert r["non_zero"]["class"] == "non-zero"
    assert r["zero_control"]["class"] == "zero"
    assert "not attempted" in r["declared_target"]
