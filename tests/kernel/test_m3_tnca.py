"""M3-2, Chapter 44: TNCA, authorship of worlds (T-TNC-001 to T-TNC-013), and Problem 4 on the K2 obstruction.

Problem 4 is proved in ring R1 (`GaiMua.Universe.MinimalExtension`): on finite Horn worlds, ordered by inclusion of
sub-lists of a declared pool, the procedure returns a valid, minimal extension from a checked obstruction, or proves
that the pool has none. The K2 fixture encodes the published obstruction of campaign K2 (x^2 = 3 has no solution in
F_7) as a Horn world; the pool holds the operators of the event and the two shortcuts its manifest forbids.
"""

from __future__ import annotations

from typing import Any

import pytest

from gaimua import outcome
from gaimua.kernel_client import KernelProcess

pytestmark = pytest.mark.lean


def ok(o: outcome.Outcome) -> Any:
    assert isinstance(o, outcome.Success), o
    return o.value


def refused(o: outcome.Outcome, code: str) -> outcome.Rejection:
    assert isinstance(o, outcome.Rejection), o
    assert o.code == code, o
    return o


REQUEST = {
    "predecessors": ["world:W/F4"],
    "pressures": ["obstruction:43.8-A"],
    "bounds": 4,
    "prohibited_conclusions": ["general behaviour of the family"],
}


@pytest.mark.requirement("GM-TRE-012")
def test_t_tnc_001(kernel: KernelProcess) -> None:
    ok(kernel.judge("tnc_request", request=REQUEST))
    for k in ("predecessors", "pressures", "bounds", "prohibited_conclusions"):
        refused(
            kernel.judge("tnc_request", request={x: v for x, v in REQUEST.items() if x != k}), "F-TNC-REQUEST-UNBOUND"
        )
    refused(kernel.judge("tnc_revise", old=REQUEST, new={**REQUEST, "bounds": 8}), "F-TNC-REQUEST-BROADENED")
    refused(
        kernel.judge("tnc_revise", old=REQUEST, new={**REQUEST, "pressures": ["obstruction:43.8-A", "new"]}),
        "F-TNC-REQUEST-BROADENED",
    )
    refused(
        kernel.judge("tnc_revise", old=REQUEST, new={**REQUEST, "prohibited_conclusions": []}),
        "F-TNC-REQUEST-BROADENED",
    )
    ok(kernel.judge("tnc_revise", old=REQUEST, new={**REQUEST, "bounds": 2}))


@pytest.mark.requirement("GM-TRE-013")
def test_t_tnc_002(kernel: KernelProcess) -> None:
    refused(kernel.judge("tnc_change", subject="base", witness_ref="w:1"), "F-TNC-CHANGE-UNTYPED")
    refused(kernel.judge("tnc_change", kind="improvement", subject="base", witness_ref="w:1"), "F-TNC-CHANGE-UNTYPED")
    assert (
        ok(kernel.judge("tnc_change", kind="unknown-effect", subject="base", witness_ref="o:1"))["kind"]
        == "unknown-effect"
    )
    ok(kernel.judge("tnc_change", kind="extension", subject="base", witness_ref="w:1"))
    refused(kernel.judge("tnc_change", kind="extension", subject="base", witness_ref=""), "F-TNC-CHANGE-UNTYPED")


@pytest.mark.requirement("GM-TRE-014")
def test_t_tnc_003(kernel: KernelProcess) -> None:
    refused(kernel.judge("tnc_logic", declared="intuitionistic", used="classical-SAT"), "F-TNC-SOLVER-LOGIC")
    refused(kernel.judge("tnc_size", claimed="enlargement", evidenced="finite-materialisation"), "F-TNC-SIZE-CONFLATED")
    refused(kernel.judge("tnc_locality", claimed="effectivity", evidenced="descent"), "F-TNC-LOCALITY-MERGED")
    refused(kernel.judge("tnc_coherence", exhibited=2), "F-TNC-COHERENCE-UNBOUNDED")
    refused(kernel.judge("tnc_coherence", exhibited=2, claimed=3), "F-TNC-COHERENCE-UNBOUNDED")
    ok(kernel.judge("tnc_coherence", exhibited=2, claimed=2))
    ok(kernel.judge("tnc_locality", claimed="descent", evidenced="descent"))


@pytest.mark.requirement("GM-TRE-015")
def test_t_tnc_004(kernel: KernelProcess) -> None:
    for claim in ("source-object-equality", "reflection", "recovery"):
        refused(kernel.judge("tnc_agreement", claim=claim), "F-TNC-AGREEMENT-AS-EQUALITY")
    ok(kernel.judge("tnc_agreement", claim="comparison-over-range"))


@pytest.mark.requirement("GM-TRE-016")
def test_t_tnc_005(kernel: KernelProcess) -> None:
    r = refused(kernel.judge("tnc_equivalence", forward="f", backward="g", witnesses=[]), "F-TNC-MAPS-AS-EQUIVALENCE")
    assert "round-trip-identity" in r.detail
    ws = [{"kind": k, "ref": f"w:{k}"} for k in ("inverse", "adjunction", "unit", "counit", "round-trip-identity")]
    ok(kernel.judge("tnc_equivalence", forward="f", backward="g", witnesses=ws))
    refused(kernel.judge("tnc_equivalence", forward="f", backward="g", witnesses=ws[:4]), "F-TNC-MAPS-AS-EQUIVALENCE")


@pytest.mark.requirement("GM-TRE-017")
def test_t_tnc_006(kernel: KernelProcess) -> None:
    for ns in ("established-world", "proof", "promotion", "publication"):
        refused(kernel.judge("tnc_sandbox", namespace=ns), "F-TNC-SANDBOX-LEAK")
    ok(kernel.judge("tnc_sandbox", namespace="sandbox:candidate-W'"))


DOSSIER = {
    "checks": [
        {"check": "class vanishes", "scope": "cover U, k <= 4"},
        {"check": "invariant agrees", "scope": "k <= 4"},
        {"check": "two maps", "scope": "W, W'"},
    ],
    "failures": [],
    "namespace_isolation": True,
    "serialisable_as": "DossierOnly",
}


@pytest.mark.requirement("GM-TRE-018")
def test_t_tnc_007(kernel: KernelProcess) -> None:
    ok(kernel.judge("tnc_dossier", dossier=DOSSIER))
    for s in ("proof", "consistency-claim"):
        refused(kernel.judge("tnc_dossier", dossier={**DOSSIER, "serialisable_as": s}), "F-TNC-DOSSIER-OVERREAD")
    refused(
        kernel.judge("tnc_dossier", dossier={**DOSSIER, "checks": [{"check": "x", "scope": ""}]}),
        "F-TNC-DOSSIER-OVERREAD",
    )


@pytest.mark.requirement("GM-TRE-019")
def test_t_tnc_008(kernel: KernelProcess) -> None:
    refused(kernel.judge("tnc_obligations", claim="consistency"), "F-TNC-OBLIGATIONS-AS-CLAIM")
    refused(kernel.judge("tnc_obligations", claim="conservativity"), "F-TNC-OBLIGATIONS-AS-CLAIM")


@pytest.mark.requirement("GM-TRE-020")
def test_t_tnc_009(kernel: KernelProcess) -> None:
    refused(kernel.judge("tnc_adjudicate", adjudicated_by="TNCA"), "F-TNC-SELF-ADJUDICATED")
    refused(kernel.judge("tnc_adjudicate", adjudicated_by="TNRA"), "F-TNC-SELF-ADJUDICATED")
    ok(kernel.judge("tnc_adjudicate", adjudicated_by="admission-authority"))


@pytest.mark.requirement("GM-TRE-057")
def test_t_tnc_010(kernel: KernelProcess) -> None:
    refused(
        kernel.judge(
            "tnc_intake", pressure={"kind": "operational-failure", "target": "world", "triaged": True, "cause": "crash"}
        ),
        "F-TNC-PRESSURE-UNTYPED",
    )
    v = ok(
        kernel.judge(
            "tnc_intake",
            pressure={
                "kind": "expressivity-pressure",
                "target": "language",
                "triaged": True,
                "cause": "language-deficit",
            },
        )
    )
    assert v["routed_to"] == "GMLS"
    v = ok(
        kernel.judge(
            "tnc_intake",
            pressure={"kind": "obstruction", "target": "world", "triaged": True, "cause": "checked-obstruction"},
        )
    )
    assert v["routed_to"] == "TNCA"
    refused(
        kernel.judge(
            "tnc_intake",
            pressure={"kind": "obstruction", "target": "world", "triaged": False, "cause": "checked-obstruction"},
        ),
        "F-TNC-PRESSURE-UNTYPED",
    )
    refused(
        kernel.judge(
            "tnc_intake", pressure={"kind": "counterexample", "target": "world", "triaged": True, "cause": "x"}
        ),
        "F-TNC-PRESSURE-UNTYPED",
    )


def audit(**override: str) -> list[dict[str, str]]:
    ids = [f"V1-FC-{i:03d}" for i in range(1, 17)] + [f"V2-MT-{i:03d}" for i in range(1, 13)]
    out = []
    for i in ids:
        j = override.get(i, "NOT_APPLICABLE_WITH_REASON")
        out.append({"entry": i, "judgement": j, "reason": "not the role required" if j.startswith("NOT") else ""})
    return out


SELECTION = {
    "source_world": "world:W@1",
    "target_world": "worldspec:W'@1",
    "registry_epoch": "GAI-MUA-2026-08-07",
    "audit": audit(**{"V1-FC-004": "APPLICABLE", "V2-MT-004": "APPLICABLE"}),
    "properties": ["dimension", "weight", "filtration", "frobenius"],
    "preserved": ["dimension"],
    "lost": ["weight"],
    "unknown": ["filtration"],
    "forbidden": ["frobenius"],
    "basis": "registry-audit",
}


@pytest.mark.requirement("GM-TRE-058")
def test_t_tnc_011(kernel: KernelProcess) -> None:
    assert ok(kernel.judge("tnc_select", selection=SELECTION))["terminal"] == "SELECTED_FOR_SANDBOX"
    refused(
        kernel.judge("tnc_select", selection={**SELECTION, "audit": SELECTION["audit"][1:]}),
        "F-TNC-OPERATOR-BY-VOCABULARY",
    )
    refused(
        kernel.judge("tnc_select", selection={**SELECTION, "basis": "embedding-proximity"}),
        "F-TNC-OPERATOR-BY-VOCABULARY",
    )
    refused(
        kernel.judge("tnc_select", selection={**SELECTION, "audit": audit(**{"V1-FC-007": "UNRESOLVED"})}),
        "F-TNC-OPERATOR-BY-VOCABULARY",
    )
    refused(
        kernel.judge("tnc_select", selection={**SELECTION, "unknown": ["filtration", "dimension"]}),
        "F-TNC-OPERATOR-BY-VOCABULARY",
    )
    refused(kernel.judge("tnc_select", selection={**SELECTION, "forbidden": []}), "F-TNC-OPERATOR-BY-VOCABULARY")
    assert ok(kernel.judge("tnc_select", selection={**SELECTION, "audit": audit()}))["terminal"] == "UNSUPPORTED"


@pytest.mark.requirement("GM-TRE-059")
def test_t_tnc_012(kernel: KernelProcess) -> None:
    for reading in ("endorsed", "unbounded-model", "consistent", "conservative", "validated"):
        refused(
            kernel.judge("tnc_read", disposition="no-bounded-conservativity-violation-found", reading=reading),
            "F-TNC-SHORTCUT",
        )
    refused(kernel.judge("tnc_read", disposition="no-countermodel-found", reading="proved"), "F-TNC-SHORTCUT")
    ok(kernel.judge("tnc_read", disposition="satisfiable-within-bound", reading="satisfiable-within-bound"))
    refused(
        kernel.judge(
            "tnc_countermodel", target="T", scope="domain<=5", claimed_target="T", claimed_scope="unrestricted"
        ),
        "F-TNC-SHORTCUT",
    )
    ok(kernel.judge("tnc_countermodel", target="T", scope="domain<=5", claimed_target="T", claimed_scope="domain<=5"))


ADMISSION = {
    "candidate": "candidate:W'@digest-1",
    "operations": ["sandbox-run"],
    "decision": "accepted-for-exploration",
}


@pytest.mark.requirement("GM-TRE-060")
def test_t_tnc_013(kernel: KernelProcess) -> None:
    ok(kernel.judge("tnc_admission", admission=ADMISSION, candidate="candidate:W'@digest-1", operation="sandbox-run"))
    refused(
        kernel.judge("tnc_admission", admission=ADMISSION, candidate="candidate:W'@digest-2", operation="sandbox-run"),
        "F-TNC-ADMISSION-OVERREAD",
    )
    refused(
        kernel.judge(
            "tnc_admission",
            admission=ADMISSION,
            candidate="candidate:W'@digest-1",
            operation="sandbox-run",
            as_status=True,
        ),
        "F-TNC-ADMISSION-OVERREAD",
    )
    refused(
        kernel.judge("tnc_admission", admission=ADMISSION, candidate="candidate:W'@digest-1", operation="publish"),
        "F-TNC-ADMISSION-OVERREAD",
    )


# Problem 4 on the obstruction of campaign K2. Atoms: 0 the field F_7, 1 F_7-arithmetic (protected), 2 the equation
# x^2 = 3 is expressible (protected), 3 the obligation "the square roots of 3 exist", 4 the adjoined t with t^2 = 3
# (new), 5 Frobenius descent checked (new), 6 "3 is a square in F_7", 7 "the target is changed".
K2_WORLD = {
    "rules": [{"body": [], "head": 0}, {"body": [0], "head": 1}, {"body": [0], "head": 2}],
    "constraints": [[6], [7]],
    "vocabulary": [0, 1, 2, 3, 6, 7],
}
K2_POOL = [
    {"body": [], "head": 6},  # the shortcut: assert that 3 is a square mod 7
    {"body": [6], "head": 3},  # roots from squareness
    {"body": [0], "head": 4},  # world extension: adjoin t with t^2 = 3
    {"body": [4], "head": 3},  # t and -t are the roots
    {"body": [4], "head": 5},  # the Frobenius descent check
    {"body": [], "head": 7},  # the shortcut: change the target
    {"body": [7], "head": 3},
]


@pytest.mark.requirement("GM-TRE-012", "GM-TRE-057")
def test_problem4_k2(kernel: KernelProcess) -> None:
    v = ok(kernel.judge("tnc_minimal", world=K2_WORLD, obligation=3, pool=K2_POOL))
    assert v["extension"] == [{"body": [0], "head": 4}, {"body": [4], "head": 3}]
    # without the extension operator, the pool has no valid delta: both shortcuts are inconsistent
    v = ok(kernel.judge("tnc_minimal", world=K2_WORLD, obligation=3, pool=[K2_POOL[i] for i in (0, 1, 4, 5, 6)]))
    assert v["extension"] is None
    # a forged obstruction (a model containing the obligation, or not closed) is refused before any search
    refused(
        kernel.judge("tnc_minimal", world=K2_WORLD, obligation=3, model=[0, 1, 2, 3], pool=K2_POOL),
        "F-TNC-PRESSURE-UNTYPED",
    )
    refused(
        kernel.judge("tnc_minimal", world=K2_WORLD, obligation=3, model=[0], pool=K2_POOL), "F-TNC-PRESSURE-UNTYPED"
    )
    # an obligation already derivable has no obstruction
    refused(kernel.judge("tnc_minimal", world=K2_WORLD, obligation=1, pool=K2_POOL), "F-TNC-PRESSURE-UNTYPED")
