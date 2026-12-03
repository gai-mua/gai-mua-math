"""Part I conformance tests through the Lean kernel (`judge`): Chapters 1-8. Each case names its test of the frozen
edition and the requirement it checks; the expected value is `Success` or the failure identifier."""

from __future__ import annotations

from typing import Any

import pytest
from builders import POLICY, deep, evidence, full_evidence, h, request

from gaimua import outcome
from gaimua.kernel_client import KernelProcess

pytestmark = pytest.mark.lean


def case(test: str, reqs: tuple[str, ...], expect: str, **params: Any) -> Any:
    return pytest.param(params, expect, id=test, marks=pytest.mark.requirement(*reqs))


def run(kernel: KernelProcess, params: dict[str, Any]) -> outcome.Outcome:
    return kernel.judge(params.pop("judgment"), **params)


def assert_expect(o: outcome.Outcome, expect: str) -> None:
    if expect == "Success":
        assert isinstance(o, outcome.Success), o
    else:
        assert isinstance(o, outcome.Rejection), o
        assert o.code == expect, o


ADMISSION: dict[str, Any] = {
    "dependent_ref": "a",
    "dependency_ref": "b",
    "world_map": "Identity",
    "scope_embedding": {},
    "relation_profile": "iso",
    "hypotheses": [],
    "freshness": "e",
}

TASK = {
    "task_id": "task:1",
    "world_ref": "W-FF4-CURVE",
    "target": "#X(F16) = n",
    "assumption_closure": [],
    "supported_fragment": "fragment:k<=4",
    "resource_envelope": {"ops": 1000000},
    "permitted_operations": ["enumerate_points", "normalise_algebra", "field_arithmetic"],
    "constitutional_binding_ref": "binding:e",
}
TASK_FIELDS = [
    "world_ref",
    "target",
    "assumption_closure",
    "supported_fragment",
    "resource_envelope",
    "permitted_operations",
]

CASES = [
    # Chapter 1
    *[
        case(
            f"T-KER-001-omit-{f}",
            ("GM-KER-001",),
            "F-KER-TASK-UNBOUND",
            judgment="task",
            subject={k: v for k, v in TASK.items() if k != f},
            admitted_worlds=["W-FF4-CURVE"],
            requested_operations=[],
        )
        for f in TASK_FIELDS
    ],
    case(
        "T-KER-001-complete",
        ("GM-KER-001",),
        "Success",
        judgment="task",
        subject=TASK,
        admitted_worlds=["W-FF4-CURVE"],
        requested_operations=["enumerate_points"],
    ),
    case(
        "T-KER-001-op",
        ("GM-KER-001",),
        "F-KER-OP-NOT-PERMITTED",
        judgment="task",
        subject=TASK,
        admitted_worlds=["W-FF4-CURVE"],
        requested_operations=["call_external"],
    ),
    case(
        "T-WLD-001-unadmitted",
        ("GM-WLD-001", "GM-KER-006"),
        "F-KER-TASK-WORLD-UNADMITTED",
        judgment="task",
        subject=TASK,
        admitted_worlds=[],
        requested_operations=[],
    ),
    case(
        "T-KER-002",
        ("GM-KER-002",),
        "Success",
        judgment="obstruction",
        subject={
            "obstruction_id": "o:1",
            "task_ref": "task:1",
            "kind": "MissingConstruction",
            "missing": "point enumeration over F_16",
            "locus": "supported fragment of W-FF4-CURVE-RESTRICTED",
            "world_ref": "W-FF4-CURVE-RESTRICTED",
            "does_not_establish": "that no such count exists",
        },
    ),
    case(
        "T-THE-009",
        ("GM-ART-001",),
        "F-ENV-FIELD-ABSENT",
        judgment="obstruction",
        subject={
            "obstruction_id": "o:1",
            "task_ref": "task:1",
            "kind": "MissingConstruction",
            "missing": "x",
            "locus": "y",
            "world_ref": "w",
            "does_not_establish": "",
        },
    ),
    case("T-KER-003", ("GM-KER-003",), "F-KER-STATISTICAL-AS-EVIDENCE", judgment="heuristic", status="E"),
    case("T-KER-003-candidate", ("GM-KER-003",), "Success", judgment="heuristic", status="C"),
    case(
        "T-KER-005-sign",
        ("GM-KER-005", "GM-KER-004"),
        "F-KER-SIGN-CAP-ABSENT",
        judgment="role_act",
        role="proposal",
        act="sign",
    ),
    case(
        "T-KER-005-status",
        ("GM-KER-005",),
        "F-KER-RING-VIOLATION",
        judgment="role_act",
        role="proposal",
        act="change_status",
    ),
    case(
        "T-ROL-001-two-roles",
        ("GM-CAP-002",),
        "F-KER-ROLES-MERGED",
        judgment="register_roles",
        roles=["proposal", "external_authority"],
    ),
    case("T-ROL-001-one-role", ("GM-CAP-002",), "Success", judgment="register_roles", roles=["proposal"]),
    case(
        "T-ROL-002-rewrite",
        ("GM-CAP-003",),
        "F-KER-RING-VIOLATION",
        judgment="role_act",
        role="evidence_governance",
        act="rewrite_output",
    ),
    case(
        "T-ROL-002-infer",
        ("GM-CAP-003",),
        "F-KER-RING-VIOLATION",
        judgment="role_act",
        role="evidence_governance",
        act="infer_judgment",
    ),
    case(
        "T-ROL-003-erase",
        ("GM-CAP-004",),
        "F-KER-RING-VIOLATION",
        judgment="role_act",
        role="external_authority",
        act="erase_history",
    ),
    case(
        "T-ROL-003-settle",
        ("GM-CAP-004",),
        "F-KER-RING-VIOLATION",
        judgment="role_act",
        role="external_authority",
        act="settle_unknown",
    ),
    *[
        case(
            f"T-ROL-004-{a}",
            ("GM-CAP-005", "GM-KER-027", "GM-KER-039"),
            "F-KER-RING-VIOLATION",
            judgment="role_act",
            role="evolution_contract",
            act=a,
        )
        for a in ("evaluate", "reward", "train", "mutate", "canary", "promote", "roll_back")
    ],
    case(
        "T-ROL-004-read",
        ("GM-CAP-005",),
        "Success",
        judgment="role_act",
        role="evolution_contract",
        act="read_approved_telemetry",
    ),
    *[
        case(
            f"T-INV-002-{a}",
            ("GM-KER-022",),
            "F-SLF-PRODUCER-AS-AUTHORITY",
            judgment="self_act",
            material="produced",
            act=a,
        )
        for a in ("certify", "promote", "sign")
    ],
    case(
        "T-INV-005-certify",
        ("GM-KER-025",),
        "F-KER-RING-VIOLATION",
        judgment="role_act",
        role="scoped_computation",
        act="certify",
    ),
    # Chapter 2
    case(
        "T-THE-002-E",
        ("GM-STS-003",),
        "Success",
        judgment="gate",
        policy=POLICY,
        request=request(),
        evidence=full_evidence(),
    ),
    # Chapter 3
    case(
        "T-PLN-002",
        ("GM-KER-008",),
        "F-PLN-B-TO-D",
        judgment="crossing",
        src="B",
        dst="D",
        certified=False,
        fidelity=False,
        broadens=False,
    ),
    case(
        "T-PLN-006-C-without-A",
        ("GM-KER-010",),
        "F-PLN-C-WITHOUT-A",
        judgment="crossing",
        src="C",
        dst="D",
        certified=True,
        fidelity=False,
        broadens=False,
    ),
    case(
        "T-PLN-005",
        ("GM-RUN-001",),
        "F-PLN-E-BROADENING",
        judgment="crossing",
        src="E",
        dst="E",
        certified=True,
        fidelity=True,
        broadens=True,
    ),
    case(
        "T-PLN-004-permitted",
        ("GM-PRM-003",),
        "Success",
        judgment="crossing",
        src="C",
        dst="D",
        certified=True,
        fidelity=True,
        broadens=False,
    ),
    *[
        case(f"T-PLN-009-{s}", ("GM-KER-040",), "F-PLN-SIGNAL-AS-AUTHORITY", judgment="signal", signal=s)
        for s in ("consensus", "confidence", "novelty", "utility", "observability")
    ],
    case(
        "T-PLN-010",
        ("GM-PRM-019",),
        "F-PLN-CAP-UNASSIGNED",
        judgment="shape",
        shape="AuthorityIdentity",
        subject={
            "principal": "p",
            "principal_kind": "human",
            "authority_roles": ["external_authority"],
            "authority_epoch": "e",
            "allowed_inputs": [],
        },
    ),
    case(
        "T-PLN-012",
        ("GM-KER-041",),
        "F-STS-E-WITHOUT-SOURCE",
        judgment="shape",
        shape="TranslationWitness",
        subject={"source_ref": "a", "target_ref": "b"},
    ),
    case(
        "T-PLN-013-binders",
        ("GM-KER-042",),
        "F-STS-E-WITHOUT-SOURCE",
        judgment="shape",
        shape="TheoremCard",
        subject={
            "normalised_statement": "s",
            "hypotheses": [],
            "ambient_world": "w",
            "quantifiers": [],
            "conclusion": "c",
            "source_locator": "l",
        },
    ),
    case(
        "T-PLN-013-quantifiers",
        ("GM-KER-042",),
        "F-STS-E-WITHOUT-SOURCE",
        judgment="shape",
        shape="FormalTask",
        subject={"binders": [], "hypotheses": [], "source_claim_ref": "c"},
    ),
    case(
        "T-PLN-014-keyless",
        ("GM-RUN-002",),
        "F-KER-OP-NOT-PERMITTED",
        judgment="shape",
        shape="EventEnvelope",
        subject={"event_id": "e", "idempotency_scope": "s", "payload": {}},
    ),
    # Chapter 4
    case("T-STS-005", ("GM-STS-005", "GM-STS-013"), "F-STS-COMPOSITE", judgment="status", code="D/O"),
    case("T-STS-017-constructor", ("GM-STS-013",), "F-STS-INVALID-CONSTRUCTOR", judgment="status", code="X"),
    *[
        case(f"T-STS-006-{g}", ("GM-STS-006",), "F-STS-E-WITHOUT-SOURCE", judgment="e_grounds", ground=g)
        for g in ("citation-frequency", "successful-validation", "completed-computation", "familiarity")
    ],
    case("T-STS-006-proof", ("GM-STS-006",), "Success", judgment="e_grounds", ground="independently-accepted-proof"),
    *[
        case(
            f"T-STS-008-omit-{f}",
            ("GM-STS-008",),
            "F-STS-ADMISSION-INCOMPLETE",
            judgment="shape",
            shape="DependencyAdmission",
            subject={k: v for k, v in ADMISSION.items() if k != f},
        )
        for f in (
            "dependent_ref",
            "dependency_ref",
            "world_map",
            "scope_embedding",
            "relation_profile",
            "hypotheses",
            "freshness",
        )
    ],
    case(
        "T-STS-018",
        ("GM-ART-058",),
        "F-STS-COLLAPSED-REPORT",
        judgment="architecture_failure",
        subject={
            "error_code": "F-X",
            "error_family": "X",
            "stage": "1",
            "retryability": "Retryable",
            "causal_refs": [],
            "diagnostic": "d",
        },
    ),
    # Chapter 5
    case(
        "T-PRM-002-complete",
        ("GM-PRM-005", "GM-PRM-001"),
        "Success",
        judgment="gate",
        policy=POLICY,
        request=request(),
        evidence=full_evidence(),
    ),
    *[
        case(
            f"T-PRM-002-without-{k}",
            ("GM-PRM-005", "GM-PRM-001", "GM-PRM-004"),
            "F-GAT-EVIDENCE-ABSENT",
            judgment="gate",
            policy=POLICY,
            request=request(),
            evidence=[e for e in full_evidence() if e["kind"] != k],
        )
        for k in ("KernelReceipt", "FidelityJudgment", "IndependentEvaluation")
    ],
    case(
        "T-PRM-002-without-authorisation",
        ("GM-PRM-005", "GM-PRM-002"),
        "F-GAT-AUTHORISATION-ABSENT",
        judgment="gate",
        policy=POLICY,
        request=request(authorisation=None),
        evidence=full_evidence(),
        _authorise=False,
    ),
    case(
        "T-PRM-004-stale",
        ("GM-PRM-007",),
        "F-GAT-EVIDENCE-STALE",
        judgment="gate",
        policy=POLICY,
        request=request(),
        evidence=[*full_evidence()[:2], evidence("IndependentEvaluation", "validator", epoch=0)],
    ),
    case(
        "T-PRM-003-dependent",
        ("GM-PRM-006", "GM-PRM-007"),
        "F-GAT-EVIDENCE-DEPENDENT",
        judgment="gate",
        policy=POLICY,
        request=request(),
        evidence=[*full_evidence()[:2], evidence("IndependentEvaluation", "producer")],
    ),
    case(
        "T-PRM-005-narrower",
        ("GM-PRM-008", "GM-PRM-007"),
        "F-GAT-SCOPE-NARROWER",
        judgment="gate",
        policy=POLICY,
        request=request(use_scope=["finite", "unrestricted"]),
        evidence=full_evidence(),
    ),
    case(
        "T-PRM-007",
        ("GM-PRM-027",),
        "F-GAT-EVIDENCE-ABSENT",
        judgment="gate",
        policy=POLICY,
        request=request(),
        evidence=[evidence("KernelReceipt")],
    ),
    case(
        "T-PRM-010",
        ("GM-PRM-030",),
        "F-PRM-INPUT-ABSENT",
        judgment="shape",
        shape="RollbackBundle",
        subject={"bundle_id": "b", "predecessor_bundle_ref": "p", "dependency_lock_ref": "l"},
    ),
    case(
        "T-PRM-009-retraction",
        ("GM-PRM-029",),
        "F-PRM-INPUT-ABSENT",
        judgment="shape",
        shape="RetractionRecord",
        subject={"subject_ref": "a", "affected_roles": ["r"], "affected_scope": {}, "reason_code": "revoked"},
    ),
    case(
        "T-PRM-006-producer-validates",
        ("GM-PRM-026",),
        "F-SLF-PRODUCER-AS-AUTHORITY",
        judgment="self_act",
        material="produced",
        act="certify",
    ),
    case(
        "T-PRM-006-producer-rollback",
        ("GM-PRM-026",),
        "F-SLF-PRODUCER-AS-AUTHORITY",
        judgment="self_act",
        material="produced",
        act="roll_back",
    ),
    # Chapter 6
    case(
        "T-ROT-002-eighth",
        ("GM-KER-012",),
        "F-ROT-ROOT-UNKNOWN",
        judgment="register_root",
        existing=[],
        principal="p8",
        ordinal=8,
    ),
    case(
        "T-ROT-002-merge",
        ("GM-KER-012",),
        "F-ROT-ROOTS-MERGED",
        judgment="register_root",
        existing=[{"principal": "p", "ordinal": 5}],
        principal="p",
        ordinal=6,
    ),
    case(
        "T-ROT-003",
        ("GM-KER-013",),
        "F-ROT-MUTATION-IN-EPOCH",
        judgment="root_judgment",
        ordinal=5,
        requested="Judgment.applyTransition",
    ),
    case(
        "T-ROT-005-omit-review",
        ("GM-KER-015", "GM-PRM-009"),
        "F-ROT-SUCCESSION-INCOMPLETE",
        judgment="shape",
        shape="SuccessorRoot",
        subject={
            "human_authorisation_ref": "a",
            "migration_evidence_ref": "m",
            "replay_ref": "r",
            "predecessor_image_ref": "i",
        },
    ),
    # Chapter 7
    *[
        case(f"T-SLF-001-{m}-{a}", ("GM-KER-016",), code, judgment="self_act", material=m, act=a)
        for m, code in (
            ("produced", "F-SLF-PRODUCER-AS-AUTHORITY"),
            ("selected", "F-SLF-SELECTOR-AS-AUTHORITY"),
            ("activated", "F-SLF-ACTIVATOR-AS-ATTESTOR"),
        )
        for a in ("prove", "certify", "sign", "promote", "roll_back")
    ],
    case(
        "T-SLF-006-fail-absolve",
        ("GM-KER-020",),
        "F-SLF-FAILURE-SELF-ABSOLVED",
        judgment="self_act",
        material="failed",
        act="absolve",
    ),
    *[
        case(
            f"T-SLF-002-shared-{d}",
            ("GM-KER-017", "GM-KER-047"),
            "F-SLF-INDEPENDENCE-BY-PROCESS",
            judgment="independence",
            producer="p",
            checker="c",
            attested_by="a",
            dimensions={
                **dict.fromkeys(
                    (
                        "executable_version",
                        "mutable_state",
                        "evaluation_data",
                        "credentials",
                        "execution_domain",
                        "institutional_responsibility",
                    ),
                    "Separated",
                ),
                d: "Shared",
            },
        )
        for d in (
            "executable_version",
            "mutable_state",
            "evaluation_data",
            "credentials",
            "execution_domain",
            "institutional_responsibility",
        )
    ],
    case(
        "T-SLF-003-self-attested",
        ("GM-KER-018",),
        "F-SLF-INDEPENDENCE-SELF-ATTESTED",
        judgment="independence",
        producer="p",
        checker="c",
        attested_by="c",
        dimensions={},
    ),
    case(
        "T-SLF-002-process-only",
        ("GM-KER-017",),
        "F-SLF-INDEPENDENCE-BY-PROCESS",
        judgment="independence",
        producer="p",
        checker="c",
        attested_by="a",
        dimensions={},
    ),
    *[
        case(f"T-SLF-004-{s}", ("GM-KER-019",), "F-SLF-AGGREGATE-AUTHORITY", judgment="signal", signal=s)
        for s in ("vote", "score", "debate")
    ],
    case(
        "T-SLF-005-omit-evaluation",
        ("GM-PRM-011",),
        "F-SLF-FLOW-SHORTCUT",
        judgment="flow",
        steps=[
            {"kind": "CandidateRecord", "actor": "a"},
            {"kind": "IndependentEvaluationRequest", "actor": "b"},
            {"kind": "UnsignedPromotionRequest", "actor": "c"},
            {"kind": "SignedDecision", "actor": "d"},
        ],
    ),
    case(
        "T-SLF-005-consecutive",
        ("GM-PRM-011",),
        "F-SLF-CONSECUTIVE-ACTOR",
        judgment="flow",
        steps=[
            {"kind": k, "actor": a}
            for k, a in (
                ("CandidateRecord", "a"),
                ("IndependentEvaluationRequest", "b"),
                ("EvaluationReport", "b"),
                ("UnsignedPromotionRequest", "c"),
                ("SignedDecision", "d"),
            )
        ],
    ),
    case(
        "T-SLF-005-flow",
        ("GM-PRM-011",),
        "Success",
        judgment="flow",
        steps=[
            {"kind": k, "actor": a}
            for k, a in (
                ("CandidateRecord", "a"),
                ("IndependentEvaluationRequest", "b"),
                ("EvaluationReport", "c"),
                ("UnsignedPromotionRequest", "d"),
                ("SignedDecision", "e"),
            )
        ],
    ),
    case(
        "T-SLF-009-state",
        ("GM-KER-044",),
        "F-SLF-FLOW-SHORTCUT",
        judgment="shape",
        shape="StateRecord",
        subject={"state_id": "s", "parent_states": []},
    ),
    case(
        "T-SLF-009-observation",
        ("GM-KER-044",),
        "F-SLF-FLOW-SHORTCUT",
        judgment="shape",
        shape="Observation",
        subject={"observed_state": "s"},
    ),
    case(
        "T-SLF-011",
        ("GM-KER-046",),
        "F-SLF-INDEPENDENCE-BY-PROCESS",
        judgment="shape",
        shape="EvaluationReport",
        subject={"evaluator": "v", "evaluator_version": "1", "subject_ref": "a"},
    ),
    case(
        "T-SLF-012",
        ("GM-KER-047",),
        "F-SLF-INDEPENDENCE-BY-PROCESS",
        judgment="shape",
        shape="IndependenceFailure",
        subject={"subject_ref": "a", "judgment_requested": "promote"},
    ),
    # Chapter 8
    case(
        "T-ABS-002-timeout",
        ("GM-ART-004",),
        "F-ABS-TIMEOUT-AS-ABSENCE",
        judgment="record_as",
        outcome="Timeout",
        reading="absence",
    ),
    case(
        "T-ABS-002-failure",
        ("GM-ART-004",),
        "F-ABS-FAILURE-AS-NO-REGRESSION",
        judgment="record_as",
        outcome="InternalFailure",
        reading="no-regression",
    ),
    case(
        "T-ABS-002-unsupported",
        ("GM-ART-004",),
        "F-ABS-UNSUPPORTED-AS-GENERALITY",
        judgment="record_as",
        outcome="Rejection",
        reading="generality",
    ),
    case(
        "T-ABS-004",
        ("GM-ART-006", "GM-ART-060", "GM-ART-061"),
        "F-ABS-ABSTENTION-INCOMPLETE",
        judgment="abstention",
        subject={"abstention_id": "a", "decision": "d", "attempted_action": "x"},
    ),
    *[
        case(
            f"T-ABS-006-{a}",
            ("GM-ART-008",),
            "F-ABS-ARTIFACT-AUTHORITY",
            judgment="act_on_artifact",
            kind="failure",
            act=a,
        )
        for a in (
            "sign",
            "promote",
            "activate",
            "publish",
            "mutate-root",
            "select-rollback-predecessor",
            "execute-rollback",
            "declare-recovery-complete",
        )
    ],
    case(
        "T-ABS-007-status",
        ("GM-ART-009",),
        "F-ABS-UNCERTAINTY-AS-CONFIDENCE",
        judgment="uncertainty",
        subject={
            "claim_ref": "c",
            "uncertainty_kind": "aleatoric",
            "method": "m",
            "population": "p",
            "monitoring_coverage": "c",
            "support_region": "r",
            "interval_basis": "b",
            "attached_to_status": "E",
        },
        in_support=True,
    ),
    case(
        "T-ABS-013",
        ("GM-ART-063",),
        "F-ABS-UNCERTAINTY-AS-CONFIDENCE",
        judgment="uncertainty",
        subject={
            "claim_ref": "c",
            "uncertainty_kind": "aleatoric",
            "method": "m",
            "population": "p",
            "monitoring_coverage": "c",
            "support_region": "r",
            "interval_basis": "b",
        },
        in_support=False,
    ),
    case(
        "T-ABS-014",
        ("GM-ART-064",),
        "F-ABS-SILENT-TERMINAL",
        judgment="typed_failure",
        subject={"failure_family": "F-RCP", "detected_by": "p", "subject_producer": "p"},
    ),
    case(
        "T-ABS-015",
        ("GM-ART-065",),
        "F-ABS-SILENT-TERMINAL",
        judgment="failure_bundle",
        subject={"state": {}, "request": {}, "result": {}, "failure": {}, "checker_receipt": {}},
    ),
    case(
        "T-ABS-016",
        ("GM-ART-066",),
        "F-ABS-ZERO-OMITTED",
        judgment="selective_evaluation",
        subject={"coverage_characterisation": "c"},
    ),
]


@pytest.mark.parametrize(("params", "expect"), CASES)
def test_part1(kernel: KernelProcess, params: dict[str, Any], expect: str) -> None:
    p = deep(params)
    p.pop("_authorise", None)
    if p.get("judgment") == "gate" and expect == "Success":
        p["request"]["authorisation"] = {
            "principal_kind": "human",
            "digest": p["request"]["subject_digest"],
            "signature_verified": True,
        }
    assert_expect(run(kernel, p), expect)


@pytest.mark.requirement("GM-ART-007", "GM-CNF-004")
def test_ledger_lists_zero_classes(kernel: KernelProcess) -> None:
    o = kernel.judge(
        "ledger",
        classes=["Success", "Counterexample", "Rejection", "Unknown", "Timeout", "InternalFailure"],
        outcomes=["Success", "Success", "Timeout"],
    )
    assert isinstance(o, outcome.Success)
    assert o.value == {
        "Success": 2,
        "Counterexample": 0,
        "Rejection": 0,
        "Unknown": 0,
        "Timeout": 1,
        "InternalFailure": 0,
    }


@pytest.mark.requirement("GM-STS-004")
def test_claim_key_distinguishes_same_text(kernel: KernelProcess) -> None:
    base: dict[str, Any] = {
        "assertion_id": "a",
        "subject_ref": "s",
        "aspect": "truth",
        "world_ref": "w",
        "scope": {"k": 1},
        "version": "1",
        "authority": "x",
        "status": "E",
        "evidence_refs": [],
        "text": "the same text",
    }
    o = kernel.judge("claim_key", subject=base)
    assert isinstance(o, outcome.Success)
    keys: set[Any] = {o.value}
    for k, v in (
        ("aspect", "decidability"),
        ("world_ref", "w2"),
        ("scope", {"k": 2}),
        ("version", "2"),
        ("authority", "y"),
    ):
        o = kernel.judge("claim_key", subject={**base, k: v})
        assert isinstance(o, outcome.Success)
        keys.add(o.value)
    assert len(keys) == 6


@pytest.mark.requirement("GM-PRM-016", "GM-STS-003")
def test_t_gat_006_composition_bound(kernel: KernelProcess) -> None:
    r = request(closure=[{"ref": "dep:1", "status": "C", "quarantined": False}])
    r["authorisation"] = {"principal_kind": "human", "digest": r["subject_digest"], "signature_verified": True}
    o = kernel.judge("gate", policy=POLICY, request=r, evidence=full_evidence())
    assert isinstance(o, outcome.Rejection)
    assert o.code == "F-GAT-COMPOSITION-STRENGTHENED"


@pytest.mark.requirement("GM-PRM-014")
def test_t_gat_004_unnamed_transition(kernel: KernelProcess) -> None:
    o = kernel.judge("gate", policy=POLICY, request=request(**{"from": "C", "to": "E"}), evidence=full_evidence())
    assert isinstance(o, outcome.Rejection)
    assert o.code == "F-GAT-TRANSITION-UNNAMED"


@pytest.mark.requirement("GM-PRM-015")
def test_t_gat_005_attempts(kernel: KernelProcess) -> None:
    # attempt 1: kernel receipt, no fidelity judgment -> step 4a
    o = kernel.judge("gate", policy=POLICY, request=request(), evidence=[full_evidence()[0], full_evidence()[2]])
    assert isinstance(o, outcome.Rejection)
    assert o.code == "F-GAT-EVIDENCE-ABSENT"
    assert "FidelityJudgment" in o.detail
    # attempt 2: the fidelity judgment issued by the producer -> step 4c
    ev = [full_evidence()[0], evidence("FidelityJudgment", "producer"), full_evidence()[2]]
    o = kernel.judge("gate", policy=POLICY, request=request(), evidence=ev)
    assert isinstance(o, outcome.Rejection)
    assert o.code == "F-GAT-EVIDENCE-DEPENDENT"
    # attempt 3: everything, signed -> granted
    r = request()
    r["authorisation"] = {"principal_kind": "human", "digest": h("lemma-1"), "signature_verified": True}
    o = kernel.judge("gate", policy=POLICY, request=r, evidence=full_evidence())
    assert isinstance(o, outcome.Success), o
    assert o.value["decision"] == "Granted"


@pytest.mark.requirement("GM-PRM-015")
def test_gate_binding_is_step_one(kernel: KernelProcess) -> None:
    o = kernel.judge("gate", policy=None, request=request(binding_failure="F-BIND-SUBSTITUTED"), evidence=[])
    assert isinstance(o, outcome.Rejection)
    assert o.code == "F-BIND-SUBSTITUTED"


ARCH_FAILURE: dict[str, Any] = {
    "error_code": "F-GAT-NOT-ATOMIC",
    "error_family": "GAT",
    "stage": "apply",
    "offending_ref_or_field": "expected_predecessor",
    "retryability": "Retryable",
    "causal_refs": [],
    "diagnostic": "the expected predecessor is not current",
}


@pytest.mark.requirement("GM-ART-058")
def test_t_sts_018_every_field(kernel: KernelProcess) -> None:
    o = kernel.judge("architecture_failure", subject=ARCH_FAILURE)
    assert isinstance(o, outcome.Success), o
    for f in ARCH_FAILURE:
        o = kernel.judge("architecture_failure", subject={k: v for k, v in ARCH_FAILURE.items() if k != f})
        assert isinstance(o, outcome.Rejection), f
        assert o.code == "F-STS-COLLAPSED-REPORT"
