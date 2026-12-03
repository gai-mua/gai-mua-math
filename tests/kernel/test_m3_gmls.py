"""M3-3, Chapter 47: the GMLS constitution (T-GML-001 to T-GML-020).

The invocation context of `V3-ARC-CTR-306` is signed here with the test session's authority key (pinned in the test
kernel) over the canonical digest of its thirteen signed fields, computed in Python independently of Lean; ring R1
verifies it (`GaiMua.Language.Ceiling.checkContext`). The digest is the payload identity of Part III.
"""

from __future__ import annotations

from typing import Any

import pytest
from session_keys import AUTHORITY

from gaimua import outcome
from gaimua.identity import payload_id
from gaimua.kernel_client import KernelProcess
from gaimua.receipts import public_hex

pytestmark = pytest.mark.lean

FIELDS = [
    "payload_id",
    "record_id",
    "trace_header",
    "principal_identity",
    "operation",
    "request_digest",
    "boundary_id",
    "capability_epoch",
    "registry_epoch",
    "policy_epoch",
    "nonce",
    "expires_at",
    "replay_position",
]


def ok(o: outcome.Outcome) -> Any:
    assert isinstance(o, outcome.Success), o
    return o.value


def refused(o: outcome.Outcome, code: str) -> outcome.Rejection:
    assert isinstance(o, outcome.Rejection), o
    assert o.code == code, o
    return o


def signed(**override: Any) -> dict[str, Any]:
    ctx: dict[str, Any] = {
        "payload_id": "p:1",
        "record_id": "r:1",
        "trace_header": {"trace": "t:1"},
        "principal_identity": public_hex(AUTHORITY),
        "operation": "forge.open",
        "request_digest": "d:1",
        "boundary_id": "gmls",
        "capability_epoch": "cap:1",
        "registry_epoch": "reg:1",
        "policy_epoch": "pol:1",
        "nonce": "n:1",
        "expires_at": 2000,
        "replay_position": 0,
        **override,
    }
    digest = payload_id("invocation-context-signed", "1", {k: ctx[k] for k in FIELDS})
    ctx["signature"] = AUTHORITY.sign(f"GAI-MUA/INVOCATION-CONTEXT/v1|{digest}".encode()).hex()
    return ctx


@pytest.mark.requirement("GM-GML-002")
def test_t_gml_001(kernel: KernelProcess) -> None:
    for a in ("activate", "mutate-world", "prove", "change-status", "publish"):
        r = refused(kernel.judge("gml_act", act=a), "F-GML-CEILING-EXCEEDED")
        assert "quarantined" in r.detail
    ok(kernel.judge("gml_act", act="propose"))


BINDINGS = [
    {"authority": a, "principal": f"principal:{a}"}
    for a in (
        "syntax",
        "formation",
        "semantic-review",
        "proof-kernel",
        "receipt-issuer",
        "status",
        "activation",
        "publication",
    )
]


@pytest.mark.requirement("GM-GML-003")
def test_t_gml_002(kernel: KernelProcess) -> None:
    refused(kernel.judge("gml_agreement", components=5), "F-GML-COMPOSED-AUTHORITY")
    ok(kernel.judge("gml_bindings", authority_bindings=BINDINGS))
    same = [*BINDINGS[:7], {"authority": "publication", "principal": "principal:status"}]
    refused(kernel.judge("gml_bindings", authority_bindings=same), "F-GML-COMPOSED-AUTHORITY")
    refused(kernel.judge("gml_bindings", authority_bindings=BINDINGS[:7]), "F-GML-COMPOSED-AUTHORITY")
    forge = [*BINDINGS[:7], {"authority": "publication", "principal": "forge"}]
    refused(kernel.judge("gml_bindings", authority_bindings=forge), "F-GML-COMPOSED-AUTHORITY")


@pytest.mark.requirement("GM-GML-004")
def test_t_gml_003(kernel: KernelProcess) -> None:
    ctx = signed()
    ok(kernel.judge("gml_context", context=ctx, now=1000))
    missing = {k: v for k, v in ctx.items() if k != "replay_position"}
    refused(kernel.judge("gml_context", context=missing, now=1000), "F-GML-AMBIENT-AUTHORITY")
    altered = {**ctx, "operation": "forge.release"}
    refused(kernel.judge("gml_context", context=altered, now=1000), "F-GML-AMBIENT-AUTHORITY")
    # the altered field, signed again, is a new request: a valid context under a new identity
    ok(kernel.judge("gml_context", context=signed(operation="forge.release"), now=1000))
    refused(kernel.judge("gml_context", context=ctx, now=3000), "F-GML-AMBIENT-AUTHORITY")
    refused(kernel.judge("gml_context", context=ctx, now=1000, seen_nonces=["n:1"]), "F-GML-AMBIENT-AUTHORITY")
    refused(
        kernel.judge("gml_context", context={**ctx, "principal_identity": "00" * 32}, now=1000),
        "F-GML-AMBIENT-AUTHORITY",
    )


@pytest.mark.requirement("GM-GML-005")
def test_t_gml_004(kernel: KernelProcess) -> None:
    # retry, branch of the same request, duplicate delivery, and an interleaving with another request
    deliveries = [
        {"request_digest": "r1", "cost": 3},
        {"request_digest": "r1", "cost": 3},
        {"request_digest": "r2", "cost": 2},
        {"request_digest": "r1", "cost": 3},
        {"request_digest": "r2", "cost": 2},
    ]
    v = ok(kernel.judge("gml_consume", allowance=10, deliveries=deliveries))
    assert v == {"remaining": 5, "charged": 2}
    refused(
        kernel.judge(
            "gml_consume",
            allowance=4,
            deliveries=[{"request_digest": "r1", "cost": 3}, {"request_digest": "r2", "cost": 2}],
        ),
        "F-GML-ALLOWANCE-REFILLED",
    )


@pytest.mark.requirement("GM-GML-006")
def test_t_gml_005(kernel: KernelProcess) -> None:
    refused(kernel.judge("gml_entrance", kind="research-contribution"), "F-GML-DIRECT-CONTRIBUTION")
    ok(kernel.judge("gml_entrance", kind="routed-handoff", handoff_ref="V3-ARC-CTR-303:h1"))
    ok(kernel.judge("gml_entrance", kind="work-order"))


EPOCHS = [
    "grammar_epoch",
    "lexicon_epoch",
    "semantics_epoch",
    "policy_epoch",
    "verifier_epoch",
    "toolchain_epoch",
    "world_epoch",
    "language_epoch",
    "registry_epoch",
    "capability_epoch",
    "source_epoch",
    "parser_epoch",
    "ocr_epoch",
    "tokenizer_epoch",
    "normalization_epoch",
    "canonicalization_epoch",
    "semantic_anchor_epoch",
    "proof_kernel_epoch",
    "model_checker_epoch",
    "dependency_lock_epoch",
]


@pytest.mark.requirement("GM-GML-007")
def test_t_gml_006(kernel: KernelProcess) -> None:
    manifest = {e: f"{e}:1" for e in EPOCHS}
    ok(kernel.judge("gml_manifest", manifest=manifest))
    r = refused(
        kernel.judge("gml_manifest", manifest={k: v for k, v in manifest.items() if k != "ocr_epoch"}),
        "F-GML-EPOCH-UNPINNED",
    )
    assert r.field == "ocr_epoch"
    refused(kernel.judge("gml_manifest", manifest={**manifest, "grammar_epoch": "latest"}), "F-GML-EPOCH-UNPINNED")


@pytest.mark.requirement("GM-GML-008")
def test_t_gml_007(kernel: KernelProcess) -> None:
    ok(kernel.judge("gml_invoke", stage="notate", interface=205, input="lexicon", output="notation"))
    refused(
        kernel.judge("gml_invoke", stage="notate", interface=300, input="lexicon", output="notation"),
        "F-GML-STAGE-UNREGISTERED",
    )
    refused(
        kernel.judge("gml_invoke", stage="notate", interface=205, input="motif", output="notation"),
        "F-GML-STAGE-UNREGISTERED",
    )
    ok(kernel.judge("gml_compose", first="name", second="notate"))
    refused(kernel.judge("gml_compose", first="mine", second="notate"), "F-GML-STAGE-UNREGISTERED")


@pytest.mark.requirement("GM-GML-009")
def test_t_gml_008(kernel: KernelProcess) -> None:
    refs = [{"from": "language-package", "to": "release-manifest"}, {"from": "release-manifest", "to": "language-core"}]
    ok(kernel.judge("gml_references", references=refs))
    r = refused(
        kernel.judge("gml_references", references=[*refs, {"from": "release-manifest", "to": "language-package"}]),
        "F-GML-CYCLE-CREATED",
    )
    assert "cycle" in r.detail


@pytest.mark.requirement("GM-GML-010")
def test_t_gml_009(kernel: KernelProcess) -> None:
    refused(kernel.judge("gml_clear", producer="forge", clearer="forge"), "F-GML-PRODUCER-CLEARS")
    refused(
        kernel.judge("gml_clear", producer="forge", clearer="review-authority", in_place=True), "F-GML-PRODUCER-CLEARS"
    )
    ok(kernel.judge("gml_clear", producer="forge", clearer="review-authority"))


PKG = {
    "language_name": "L",
    "language_version": "1.0",
    "grammar": ["e ::= e + e | x"],
    "binders": [],
    "precedence": [["+", 1]],
}


@pytest.mark.requirement("GM-GML-011")
def test_t_gml_010(kernel: KernelProcess) -> None:
    other = {**PKG, "grammar": ["e ::= e * e | x"]}
    v = ok(kernel.judge("gml_same", basis="package-digest", left=PKG, right=other))
    assert v["same"] is False
    assert v["left_id"] != v["right_id"]
    refused(kernel.judge("gml_same", basis="display-name", left=PKG, right=other), "F-GML-NAME-AS-IDENTITY")
    renamed = {**PKG, "language_name": "L-prime", "language_version": "2.0"}
    assert ok(kernel.judge("gml_same", basis="package-digest", left=PKG, right=renamed))["same"] is True


@pytest.mark.requirement("GM-GML-012")
def test_t_gml_011(kernel: KernelProcess) -> None:
    pid = ok(kernel.judge("gml_same", basis="package-digest", left=PKG, right=PKG))["left_id"]
    ok(kernel.judge("gml_payload", payload_id=pid, package=PKG))
    refused(
        kernel.judge("gml_payload", payload_id=pid, package={**PKG, "precedence": [["+", 2]]}),
        "F-GML-SEALED-OVERWRITTEN",
    )


@pytest.mark.requirement("GM-GML-013")
def test_t_gml_012(kernel: KernelProcess) -> None:
    refused(kernel.judge("gml_role", kind="ExperimentalCalculus", role="proof-adapter"), "F-GML-KIND-SUBSTITUTED")
    ok(kernel.judge("gml_role", kind="ProofAdapter", role="proof-adapter"))


@pytest.mark.requirement("GM-GML-014")
def test_t_gml_013(kernel: KernelProcess) -> None:
    ev = [{"link": "parse", "ref": "receipt:parse"}]
    refused(kernel.judge("gml_link", link="grounding", evidence=ev), "F-GML-LINK-SKIPPED")
    ok(kernel.judge("gml_link", link="parse", evidence=ev))


@pytest.mark.requirement("GM-GML-015")
def test_t_gml_014(kernel: KernelProcess) -> None:
    for a in ("semantic-equivalence", "semantic-completeness", "world-effectivity"):
        refused(kernel.judge("gml_roundtrip", **{"as": a}), "F-GML-ROUNDTRIP-AS-MEANING")
    ok(kernel.judge("gml_roundtrip", **{"as": "syntax-invariant"}))


@pytest.mark.requirement("GM-GML-016")
def test_t_gml_015(kernel: KernelProcess) -> None:
    refused(kernel.judge("gml_successor", axiom_status="theorem", old=["o1"], new=["o1"]), "F-GML-AXIOM-INHERITS")
    refused(
        kernel.judge("gml_successor", axiom_status="candidate", old=["o1", "o2"], new=["o1"]),
        "F-GML-OBLIGATION-DROPPED",
    )
    ok(kernel.judge("gml_successor", axiom_status="candidate", old=["o1", "o2"], new=["o1"], discharged=["o2"]))


@pytest.mark.requirement("GM-GML-017")
def test_t_gml_016(kernel: KernelProcess) -> None:
    refused(kernel.judge("gml_emit", kind="status-decision", basis="validator-consensus"), "F-GML-STATUS-LAUNDERED")
    refused(kernel.judge("gml_emit", kind="status-request", basis="replay-success"), "F-GML-STATUS-LAUNDERED")
    ok(kernel.judge("gml_emit", kind="evidence", basis="validator-consensus"))
    ok(kernel.judge("gml_emit", kind="status-request", basis="receipts"))


@pytest.mark.requirement("GM-GML-018")
def test_t_gml_017(kernel: KernelProcess) -> None:
    refused(kernel.judge("gml_signature", **{"as": "establishes-claim"}), "F-GML-SIGNATURE-AS-TRUTH")
    ok(kernel.judge("gml_signature", **{"as": "authenticates-bytes"}))


@pytest.mark.requirement("GM-GML-019")
def test_t_gml_018(kernel: KernelProcess) -> None:
    refused(
        kernel.judge("gml_candidate_act", actor="candidate:L", candidate="candidate:L", act="activate"),
        "F-GML-SELF-PROMOTION",
    )
    refused(
        kernel.judge("gml_candidate_act", actor="candidate:L", candidate="candidate:L", act="promote"),
        "F-GML-SELF-PROMOTION",
    )
    refused(
        kernel.judge("gml_candidate_act", actor="forge", candidate="candidate:L", act="promote"), "F-GML-SELF-PROMOTION"
    )
    ok(kernel.judge("gml_candidate_act", actor="promotion-authority", candidate="candidate:L", act="promote"))


@pytest.mark.requirement("GM-GML-020")
def test_t_gml_019(kernel: KernelProcess) -> None:
    refused(
        kernel.judge(
            "gml_outcome", kind="CandidateLanguageBundle", obstruction="None", claims=["logical-completeness"]
        ),
        "F-GML-COMPLETENESS-CLAIMED",
    )
    ok(kernel.judge("gml_outcome", kind="CandidateLanguageBundle", obstruction="None"))
    ok(
        kernel.judge(
            "gml_outcome", kind="LanguageFailure", failure="GrammarAmbiguity", obstruction="AmbiguousPrecedence"
        )
    )
    refused(
        kernel.judge("gml_outcome", kind="LanguageFailure", failure="Crash", obstruction="None"),
        "F-GML-COMPLETENESS-CLAIMED",
    )


@pytest.mark.requirement("GM-GML-021")
def test_t_gml_020(kernel: KernelProcess) -> None:
    args = {"predicate": "parses", "scope": "corpus:c1", "issuer": "validator:1", "producer": "forge"}
    ok(kernel.judge("gml_receipt", **args, read_predicate="parses", read_scope="corpus:c1"))
    refused(
        kernel.judge("gml_receipt", **args, read_predicate="sound", read_scope="corpus:c1"), "F-GML-RECEIPT-OVERREAD"
    )
    refused(
        kernel.judge("gml_receipt", **{**args, "issuer": "forge"}, read_predicate="parses", read_scope="corpus:c1"),
        "F-GML-RECEIPT-OVERREAD",
    )


@pytest.mark.requirement("GM-GML-007", "GM-GML-008", "GM-GML-011", "GM-GML-013")
def test_each_check_isolated(kernel: KernelProcess) -> None:
    # each request fails exactly one check of its judgment
    r = refused(kernel.judge("gml_emit", kind="status-decision", basis="kernel-receipt"), "F-GML-STATUS-LAUNDERED")
    assert r.field == "kind"
    r = refused(
        kernel.judge("gml_candidate_act", actor="promotion-authority", candidate="promotion-authority", act="promote"),
        "F-GML-SELF-PROMOTION",
    )
    assert r.field == "actor"
    r = refused(kernel.judge("gml_role", kind="NoSuchKind", role=""), "F-GML-KIND-SUBSTITUTED")
    assert r.field == "proposal_kind"
    r = refused(
        kernel.judge("gml_outcome", kind="CandidateLanguageBundle", obstruction="UndeclaredObstruction"),
        "F-GML-COMPLETENESS-CLAIMED",
    )
    assert r.field == "obstruction"
