"""M3-1, Chapter 39: MUE, a structured, non-vectorial latent space (T-MUE-001 to T-MUE-011).

The judgments run in ring R1 (`GaiMua.Universe.Substrate`). The worked example of §39.10 (proxies A and B over one
world of curves over F_4) is the fixture of T-MUE-003 and is also decided by the kernel
(`GaiMua.Universe.Substrate.Example`).
"""

from __future__ import annotations

from typing import Any

import pytest

from gaimua import outcome
from gaimua.kernel_client import KernelProcess

pytestmark = pytest.mark.lean

KINDS = ["object", "map", "realisation", "operation", "assumption", "bound", "identity", "obligation"]
TEN = [
    "world-typed-sorts",
    "partial-world-indexed-operations",
    "disjoint-relations",
    "higher-identity",
    "typed-transport",
    "local-records-without-amalgamation",
    "structural-uncertainty",
    "no-global-linear-structure",
    "vectors-lossy-auxiliary",
    "proximity-at-most-candidate-comparison",
]
SEALED = ["UNKNOWN", "TIMEOUT", "EXHAUSTED", "UNSUPPORTED", "PARTIAL", "STALE", "FORK_QUARANTINE"]


def ok(o: outcome.Outcome) -> Any:
    assert isinstance(o, outcome.Success), o
    return o.value


def refused(o: outcome.Outcome, code: str) -> outcome.Rejection:
    assert isinstance(o, outcome.Rejection), o
    assert o.code == code, o
    return o


@pytest.mark.requirement("GM-MUE-010")
def test_t_mue_001(kernel: KernelProcess) -> None:
    for k in KINDS:
        ok(kernel.judge("mue_value", kind=k))
    for k in ("embedding", "score", "vector", "similarity"):
        refused(kernel.judge("mue_value", kind=k), "F-MUE-VECTOR-PAYLOAD")


@pytest.mark.requirement("GM-MUE-011")
def test_t_mue_002(kernel: KernelProcess) -> None:
    for b in ("embedding-proximity", "label-agreement", "retrieval-frequency", "model-confidence"):
        refused(kernel.judge("mue_identity", basis=b), "F-MUE-IDENTITY-FROM-PROXIMITY")
    refused(kernel.judge("mue_identity", basis="exact-theorem", receipt=""), "F-MUE-IDENTITY-FROM-PROXIMITY")
    ok(kernel.judge("mue_identity", basis="exact-theorem", receipt="lean::GaiMua.Motive.idempotent_sound"))


WORLD = "curves/F4"
A = {
    "ambient_world_ref": WORLD,
    "selected_vertices": ["C", "Jac(C)"],
    "selected_arrows": ["canonical"],
    "selection_policy": "degree<=2",
    "realisation_target": "Mod(Q_l)",
    "proxy_designation": "Proxy",
    "general_object_claim": "None",
}
B = {**A, "selected_arrows": ["canonical", "correspondence:1"], "selection_policy": "degree<=3"}


@pytest.mark.requirement("GM-MUE-012")
def test_t_mue_003(kernel: KernelProcess) -> None:
    ok(kernel.judge("mue_proxy", proxy=A))
    ok(kernel.judge("mue_proxy", proxy=B))
    for missing in ("ambient_world_ref", "selection_policy"):
        refused(kernel.judge("mue_proxy", proxy={**A, missing: ""}), "F-MUE-PROXY-IDENTITY-INCOMPLETE")
    cache = [{"proxy": A, "result": {"endomorphism_algebra": "End(A)"}}]
    assert ok(kernel.judge("mue_lookup", cache=cache, query=A)) == {"endomorphism_algebra": "End(A)"}
    # the degree <= 3 query is not answered from the degree <= 2 cache, and the curve's identity resolves to neither
    refused(kernel.judge("mue_lookup", cache=cache, query=B), "F-MUE-PROXY-IDENTITY-INCOMPLETE")
    refused(
        kernel.judge("mue_lookup", cache=cache, query={"ambient_world_ref": WORLD, "object_id": "C"}),
        "F-MUE-PROXY-IDENTITY-INCOMPLETE",
    )
    # each element of the identity separates: same world, vertices and arrows, another policy
    refused(
        kernel.judge("mue_lookup", cache=cache, query={**A, "selection_policy": "degree<=3"}),
        "F-MUE-PROXY-IDENTITY-INCOMPLETE",
    )


@pytest.mark.requirement("GM-MUE-013")
def test_t_mue_004(kernel: KernelProcess) -> None:
    r = refused(kernel.judge("mue_name", name="general motive"), "F-MUE-PROXY-AS-GENERAL")
    assert "authority effect none" in r.detail
    refused(kernel.judge("mue_proxy", proxy={**A, "proxy_designation": "Motive"}), "F-MUE-PROXY-AS-GENERAL")
    refused(kernel.judge("mue_proxy", proxy={**A, "general_object_claim": "h(C)"}), "F-MUE-PROXY-AS-GENERAL")
    ok(kernel.judge("mue_name", name="finite Nori proxy A"))


TRANSPORT = {
    "capabilities": ["carry-dimension"],
    "direction": "Forward",
    "preserved": ["dimension"],
    "lost": ["weight"],
    "unknown": ["filtration"],
    "forbidden_operations": ["infer-inverse"],
    "inverse": "NotDeclared",
}


@pytest.mark.requirement("GM-MUE-014")
def test_t_mue_005(kernel: KernelProcess) -> None:
    ok(kernel.judge("mue_transport", transport=TRANSPORT))
    for k in ("capabilities", "direction", "preserved", "lost", "unknown", "forbidden_operations"):
        t = {x: v for x, v in TRANSPORT.items() if x != k}
        refused(kernel.judge("mue_transport", transport=t), "F-MUE-TRANSPORT-UNDECLARED")
    refused(kernel.judge("mue_inverse", transport=TRANSPORT), "F-MUE-INVERSE-INFERRED")
    ok(kernel.judge("mue_inverse", transport={**TRANSPORT, "inverse": "Declared"}))


# the algebra Δ² = Δ, Δz = zΔ = z, z² = 0 by its regular representation in the basis (Δ, z)
ALGEBRA = {"n": 2, "delta": [[1, 0], [0, 1]], "zed": [[0, 0], [1, 0]]}


@pytest.mark.requirement("GM-MUE-015")
def test_t_mue_006(kernel: KernelProcess) -> None:
    refused(
        kernel.judge("mue_idempotent", **ALGEBRA, a=1, b=0, producer="MUE", certifier="MUE"),
        "F-MUE-IDEMPOTENT-SELF-CERTIFIED",
    )
    refused(
        kernel.judge("mue_idempotent", **ALGEBRA, a=1, b=0, producer="search:7", certifier="MUE"),
        "F-MUE-IDEMPOTENT-SELF-CERTIFIED",
    )
    v = ok(kernel.judge("mue_idempotent", **ALGEBRA, a=1, b=0, producer="MUE", certifier="lean-kernel"))
    assert v["idempotent"] == "Δ"
    v = ok(kernel.judge("mue_idempotent", **ALGEBRA, a=0, b=0, producer="MUE", certifier="lean-kernel"))
    assert v["idempotent"] == "0"
    # CANON-022: a² = a with b ≠ 0 is not idempotent, nor is a = 1/2
    for a, b in ((1, 1), (0, [1, 3]), ([1, 2], 0), ([1, 2], 5)):
        refused(
            kernel.judge("mue_idempotent", **ALGEBRA, a=a, b=b, producer="MUE", certifier="lean-kernel"),
            "F-MOT-APPROX-PROJECTOR",
        )
    # the algebra identity is verified on the matrices presented, not assumed: z² ≠ 0 here
    bogus = {**ALGEBRA, "zed": [[0, 0], [1, 1]]}
    r = refused(
        kernel.judge("mue_idempotent", **bogus, a=1, b=0, producer="MUE", certifier="lean-kernel"),
        "F-MOT-APPROX-PROJECTOR",
    )
    assert r.field == "algebra_identity"
    refused(
        kernel.judge("mue_idempotent", **{**ALGEBRA, "n": 3}, a=1, b=0, producer="MUE", certifier="lean-kernel"),
        "F-MOT-APPROX-PROJECTOR",
    )


@pytest.mark.requirement("GM-MUE-016")
def test_t_mue_007(kernel: KernelProcess) -> None:
    ok(kernel.judge("mue_sealed", report=[{"failure": f, "value": f} for f in SEALED]))
    refused(
        kernel.judge("mue_sealed", report=[{"failure": f, "value": "FAILED"} for f in SEALED]),
        "F-MUE-FAILURE-TRANSLATED",
    )
    refused(
        kernel.judge("mue_sealed", report=[{"failure": f, "value": f} for f in SEALED[:6]]), "F-MUE-FAILURE-TRANSLATED"
    )
    for a in SEALED:
        for b in SEALED:
            o = kernel.judge("mue_translate", **{"from": a, "to": b})
            if a == b:
                ok(o)
            else:
                refused(o, "F-MUE-FAILURE-TRANSLATED")


@pytest.mark.requirement("GM-MUE-032")
def test_t_mue_008(kernel: KernelProcess) -> None:
    refused(kernel.judge("mue_operation", operation="centroid"), "F-MUE-FLATTENED")
    for op in ("add", "scale", "norm"):
        refused(kernel.judge("mue_operation", operation=op), "F-MUE-FLATTENED")
    ok(kernel.judge("mue_operation", operation="restrict-to-world"))
    for r in ("equality", "isomorphism", "equivalence", "homotopy"):
        refused(kernel.judge("mue_proximity", relation=r), "F-MUE-FLATTENED")
    ok(kernel.judge("mue_proximity", relation="candidate-comparison"))
    ok(kernel.judge("mue_declaration", conditions=TEN))
    for c in TEN:
        refused(kernel.judge("mue_declaration", conditions=[x for x in TEN if x != c]), "F-MUE-FLATTENED")


def sig(axis: str, quantity: str, **kw: Any) -> dict[str, Any]:
    return {
        "axis": axis,
        "quantity": quantity,
        "intrinsic": True,
        "source": "realisation:l-adic",
        "method": "trace",
        **kw,
    }


@pytest.mark.requirement("GM-MUE-033")
def test_t_mue_009(kernel: KernelProcess) -> None:
    refused(
        kernel.judge("mue_signature", signature=sig("geometric", "realisation-dimension")),
        "F-MUE-SIGNATURE-AXES-MERGED",
    )
    ok(kernel.judge("mue_signature", signature=sig("cohomological", "realisation-dimension")))
    ok(kernel.judge("mue_signature", signature=sig("geometric", "dimension")))
    ok(kernel.judge("mue_signature", signature=sig("representation", "character")))
    refused(
        kernel.judge("mue_signature", signature=sig("cohomological", "weight", source="")),
        "F-MUE-SIGNATURE-AXES-MERGED",
    )
    refused(
        kernel.judge("mue_signature", signature=sig("cohomological", "weight", method="")),
        "F-MUE-SIGNATURE-AXES-MERGED",
    )
    refused(kernel.judge("mue_conclude", **{"from": "observations"}, count=3), "F-MUE-SIGNATURE-AXES-MERGED")


@pytest.mark.requirement("GM-MUE-034")
def test_t_mue_010(kernel: KernelProcess) -> None:
    refused(kernel.judge("mue_query", aspect="find similar objects"), "F-MUE-SIMILARITY-AS-IDENTITY")
    refused(kernel.judge("mue_query", aspect=""), "F-MUE-SIMILARITY-AS-IDENTITY")
    ok(kernel.judge("mue_query", aspect="cohomological-dimensions"))
    refused(
        kernel.judge("mue_conclude", **{"from": "equal-values"}, values="ranks and character values"),
        "F-MUE-SIMILARITY-AS-IDENTITY",
    )
    refused(kernel.judge("mue_conclude", **{"from": "similar-signatures"}), "F-MUE-SIMILARITY-AS-IDENTITY")
    ok(kernel.judge("mue_conclude", **{"from": "theorem"}, receipt="receipt:1"))
    refused(
        kernel.judge("mue_complete", required=["dimension", "weight"], covered=["dimension"]),
        "F-MUE-SIMILARITY-AS-IDENTITY",
    )
    ok(kernel.judge("mue_complete", required=["dimension", "weight"], covered=["dimension", "weight"]))
    refused(kernel.judge("mue_invariant"), "F-MUE-SIMILARITY-AS-IDENTITY")
    ok(kernel.judge("mue_invariant", validation_receipt="validation:1"))


@pytest.mark.requirement("GM-MUE-035")
def test_t_mue_011(kernel: KernelProcess) -> None:
    refused(kernel.judge("mue_nonequivalence", component="h1-dimension"), "F-MUE-DIFFERENCE-AS-NONEQUIVALENCE")
    imp = {
        "component": "h1-dimension",
        "exact": True,
        "scope": "smooth projective curves over F_4",
        "receipt": "theorem:dimension-preserved",
    }
    ok(kernel.judge("mue_nonequivalence", component="h1-dimension", implication=imp))
    for bad in ({"exact": False}, {"scope": ""}, {"component": "weight"}, {"receipt": ""}):
        refused(
            kernel.judge("mue_nonequivalence", component="h1-dimension", implication={**imp, **bad}),
            "F-MUE-DIFFERENCE-AS-NONEQUIVALENCE",
        )
    refused(kernel.judge("mue_comparison"), "F-MUE-NON-COLLAPSE-ABSENT")
    refused(kernel.judge("mue_comparison", non_collapse=["probably-equal"]), "F-MUE-NON-COLLAPSE-ABSENT")
    ok(kernel.judge("mue_comparison", non_collapse=["not-known-equivalent", "inverse-unavailable"]))
