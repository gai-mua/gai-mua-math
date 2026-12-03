"""M4-1: Lean-carried worlds, admitted by the kernel (`world.admit`, `GaiMua.Discover.admit_sound`).

A world is a list of declarations elaborated in a process that has loaded Mathlib, every added constant replayed
through the kernel; it is admitted only when every declaration is within the three admitted axioms, its carriers have
kernel-checked witnesses, its predecessor is the one it names, and the obligations it was made to reopen are proved.
"""

from __future__ import annotations

import hashlib
import json
from collections.abc import Iterator
from pathlib import Path
from typing import Any

import pytest

from gaimua.discover.worlds import admit as admit_world
from gaimua.discover.worlds import method_worlds
from gaimua.kernel_client import KernelConfig, KernelProcess

pytestmark = pytest.mark.lean

CONFIG = KernelConfig(imports=("GaiMua", "Mathlib"), start_timeout_s=900, call_timeout_s=300)

QUAD = [
    {"name": "DiagForm", "kind": "structure", "source": "structure DiagForm where\n  weights : List ℚ"},
    {
        "name": "DiagForm.eval",
        "kind": "definition",
        "source": "def DiagForm.eval (f : DiagForm) (x : List ℚ) : ℚ :=\n"
        "  (List.zipWith (fun w v => w * v * v) f.weights x).sum",
    },
    {
        "name": "DiagForm.positive",
        "kind": "definition",
        "source": "def DiagForm.positive (f : DiagForm) : Prop := ∀ w ∈ f.weights, 0 < w",
    },
]
WITNESS = [{"carrier": "DiagForm", "term": "⟨[1, 1]⟩"}]


@pytest.fixture(scope="module")
def mk() -> Iterator[KernelProcess]:
    if not CONFIG.executable.is_file():
        pytest.skip("gaimua-kernel is not built")
    with KernelProcess(CONFIG) as k:
        yield k


def admit(k: KernelProcess, **p: Any) -> dict[str, Any]:
    return k.call("world.admit", p).result["outcome"]


@pytest.mark.requirement("GM-TGD-001")
def test_a_world_with_witness_and_obligation_is_admitted(mk: KernelProcess) -> None:
    o = admit(
        mk,
        declarations=QUAD,
        witnesses=WITNESS,
        reopens=["sum_of_squares"],
        obligations=[
            {
                "name": "sum_of_squares",
                "statement": "∀ x y : ℚ, 0 ≤ (DiagForm.mk [1, 1]).eval [x, y]",
                "proof": "by\n  intro x y\n  simp [DiagForm.eval]\n  nlinarith [mul_self_nonneg x, mul_self_nonneg y]",
            }
        ],
    )
    assert o["tag"] == "Success", o
    v = o["value"]
    assert all(d["replayed"] for d in v["declarations"])
    assert all(set(d["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"} for d in v["declarations"])
    (obl,) = v["obligations"]
    assert {k: obl[k] for k in ("name", "status", "diagnostic")} == {
        "name": "sum_of_squares",
        "status": "proved",
        "diagnostic": [],
    }
    stmt = "∀ x y : ℚ, 0 ≤ (DiagForm.mk [1, 1]).eval [x, y]"
    assert obl["statement_sha256"] == hashlib.sha256(stmt.encode("utf-8")).hexdigest()  # the checked statement
    assert set(obl["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"}
    assert len(v["world"]) == 64


@pytest.mark.requirement("GM-TGD-001")
def test_the_world_digest_is_content_addressed(mk: KernelProcess) -> None:
    a = admit(mk, declarations=QUAD, witnesses=WITNESS)["value"]["world"]
    b = admit(mk, declarations=QUAD, witnesses=WITNESS)["value"]["world"]
    c = admit(mk, declarations=QUAD[:2], witnesses=WITNESS)["value"]["world"]
    assert a == b
    assert a != c


@pytest.mark.requirement("GM-TGD-001")
@pytest.mark.parametrize(
    "bad",
    [
        {"name": "Bad", "kind": "definition", "source": "axiom Bad : False"},
        {"name": "Bad", "kind": "definition", "source": "unsafe def Bad : Nat := 0"},
        {"name": "Bad", "kind": "definition", "source": "#eval 1"},
    ],
)
def test_axioms_unsafe_and_commands_are_screened(mk: KernelProcess, bad: dict[str, str]) -> None:
    o = admit(mk, declarations=[*QUAD, bad], witnesses=WITNESS)
    assert o["tag"] == "Rejection"
    assert o["code"] == "F-TGD-WORLD-DECLARATION"


@pytest.mark.requirement("GM-TGD-001")
def test_sorry_is_outside_the_trusted_base(mk: KernelProcess) -> None:
    o = admit(
        mk,
        declarations=[*QUAD, {"name": "Gap", "kind": "theorem", "source": "theorem Gap : (1 : ℚ) = 2 := sorry"}],
        witnesses=WITNESS,
    )
    assert o["tag"] == "Rejection"
    assert o["code"] == "F-TGD-WORLD-AXIOM"


@pytest.mark.requirement("GM-TGD-001")
def test_a_world_without_witness_is_refused(mk: KernelProcess) -> None:
    o = admit(mk, declarations=QUAD, witnesses=[])
    assert o["code"] == "F-TGD-WORLD-EMPTY"


@pytest.mark.requirement("GM-TGD-001")
def test_an_obligation_not_reopened_refuses_the_extension(mk: KernelProcess) -> None:
    o = admit(
        mk,
        declarations=QUAD,
        witnesses=WITNESS,
        reopens=["false_claim"],
        obligations=[
            {
                "name": "false_claim",
                "statement": "∀ x : ℚ, 0 < (DiagForm.mk [1]).eval [x]",
                "proof": "by\n  intro x\n  simp [DiagForm.eval]\n  positivity",
            }
        ],
    )
    assert o["code"] == "F-TGD-WORLD-NOT-REOPENED"
    (obl,) = o["evidence"]["obligations"]
    assert obl["status"] == "open"
    assert obl["diagnostic"]


@pytest.mark.requirement("GM-TGD-001")
def test_the_predecessor_must_be_the_named_one(mk: KernelProcess) -> None:
    o = admit(mk, declarations=QUAD, witnesses=WITNESS, predecessor="a" * 64, expected_predecessor="b" * 64)
    assert o["code"] == "F-TGD-WORLD-PREDECESSOR"


@pytest.mark.requirement("GM-TGD-001")
def test_a_method_calculus_world_by_reference(mk: KernelProcess) -> None:
    o = admit(
        mk,
        declarations=[
            {"name": "GaiMua.Method.Converters.castelnuovo_toy", "kind": "reference"},
            {"name": "GaiMua.Method.Positivity.core", "kind": "reference"},
        ],
        witnesses=[{"carrier": "ℤ", "term": "5"}],
    )
    assert o["tag"] == "Success", o
    missing = admit(
        mk,
        declarations=[{"name": "GaiMua.Method.NoSuchTheorem", "kind": "reference"}],
        witnesses=[{"carrier": "ℤ", "term": "5"}],
    )
    assert missing["code"] == "F-TGD-WORLD-NOT-REPLAYED"


@pytest.mark.requirement("GM-TGD-001")
def test_the_method_calculus_worlds_migrate(mk: KernelProcess) -> None:

    reg = json.loads((Path(__file__).parents[1] / "src" / "gaimua" / "method" / "registry.json").read_text("utf-8"))
    specs, bare = method_worlds(reg)

    def call(method: str, params: dict[str, Any]) -> dict[str, Any]:
        return mk.call(method, params).result

    results = [admit_world(call, s) for s in specs]
    assert [r.name for r in results if not r.admitted] == [], [(r.name, r.code, r.evidence) for r in results]
    assert {r.name for r in results} == {
        "finite-field-plane-F3",
        "real-finite-sums",
        "real-finite-sums-next",
        "real-matrices",
        "real-line",
        "curve-over-F5",
        "frobenius-module-weight-2",
        "polynomials-over-Q",
    }
    # route M certificates are projections of a nonvacuity theorem, so their worlds carry no head declaration
    assert sorted(bare) == ["integer-diagonal-forms", "number-field-Q", "weil-structures-Q2"]
