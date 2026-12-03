"""Builders of well-formed records for the M1 tests; each test then breaks one thing."""

from __future__ import annotations

import copy
import hashlib
from typing import Any

from gaimua.identity import ROOTS, make_binding, seal_ids

EPOCH = "GAI-MUA-2026-08-07"


def h(s: str) -> str:
    return hashlib.sha256(s.encode()).hexdigest()


def trace_header(**over: Any) -> dict[str, Any]:
    th: dict[str, Any] = {
        "architecture_id": "gaimua.test/architecture",
        "foundation_refs": ["foundation:finite-sets"],
        "transformation_ref_disposition": None,
        "source_lineage": ["[S01, Vol. III, §61.18, p. 9270]"],
        "formal_meaning": {"statement": "the triangular law fails on face (1,2,3)"},
        "scope_and_bound": {"scope_kind": "Instance"},
        "preservation_profile": {"preserved": [], "lost": [], "unknown": []},
        "epistemic_status": "R",
        "proof_or_failure_refs": [],
    }
    th.update(over)
    return th


def envelope(payload: Any = None, **over: Any) -> dict[str, Any]:
    env: dict[str, Any] = {
        "artifact_type": "gaimua.test/result",
        "schema_version": "1",
        "payload": {"n": 1} if payload is None else payload,
        "trace_header": trace_header(),
        "lifecycle_state": "DRAFTED",
        "provenance_edges": [],
    }
    env.update(over)
    return seal_ids(env)


def value_ref(i: int, epoch: str = EPOCH) -> dict[str, Any]:
    return {
        "artifact_ref": f"artifact:root-value-{i}",
        "canonical_hash": h(f"value-{i}"),
        "schema_ref": f"schema:root-{i}",
        "executable_or_service_identity_ref": f"exe:{i}",
        "semantic_closure_ref": f"closure:{i}",
        "dependency_lock_ref": f"lock:{i}",
        "root_epoch_id": epoch,
    }


def values(epoch: str = EPOCH) -> list[dict[str, Any]]:
    return [value_ref(i, epoch) for i in range(1, 8)]


def binding(cls: str = "envelope", epoch: str = EPOCH) -> dict[str, Any]:
    return make_binding(cls, epoch, values(epoch))


def registration(epoch: str = EPOCH) -> dict[str, Any]:
    return {"epoch": epoch, "values": values(epoch)}


def separated() -> dict[str, bool]:
    return dict.fromkeys(
        (
            "executable_version",
            "mutable_state",
            "evaluation_data",
            "credentials",
            "execution_domain",
            "institutional_responsibility",
        ),
        True,
    )


def evidence(kind: str, producer: str = "checker", epoch: int = 1, scope: list[str] | None = None) -> dict[str, Any]:
    return {
        "kind": kind,
        "producer": producer,
        "epoch": epoch,
        "separated": separated(),
        "attested_by": "auditor",
        "covered_scope": ["finite"] if scope is None else scope,
    }


POLICY: dict[str, Any] = {
    "policy_id": "policy:promotion/1",
    "epoch": 1,
    "rules": [
        {"from": "R", "to": "E", "requires": ["KernelReceipt", "FidelityJudgment", "IndependentEvaluation"]},
        {"from": "E", "to": "Q", "requires": ["RevocationNotice"]},
        {"from": "R", "to": "C", "requires": []},
    ],
}


def request(**over: Any) -> dict[str, Any]:
    r: dict[str, Any] = {
        "subject": "artifact:lemma-1",
        "subject_digest": h("lemma-1"),
        "subject_producer": "producer",
        "from": "R",
        "to": "E",
        "epoch": 1,
        "binding_failure": None,
        "use_scope": ["finite"],
        "closure_complete": True,
        "closure": [{"ref": "dep:1", "status": "E", "quarantined": False}],
        "authorisation": None,
    }
    r.update(over)
    return r


def full_evidence() -> list[dict[str, Any]]:
    return [
        evidence("KernelReceipt"),
        evidence("FidelityJudgment", "fidelity-root"),
        evidence("IndependentEvaluation", "validator"),
    ]


def world(**over: Any) -> dict[str, Any]:
    w: dict[str, Any] = {
        "world_id": "W-FF4-CURVE",
        "world_version": "1",
        "categorical_height": "ordinary",
        "ambient_setting": "finite sets",
        "locality": "explicit-none",
        "structured_objects": ["curve"],
        "admissible_relations": [],
        "invariant_families": ["point-count"],
        "logic_profile": "classical",
        "universe_discipline": "small",
        "assumptions": [],
        "supported_fragment": {"k": "<= 4"},
        "trace_header": trace_header(),
    }
    w.update(over)
    return w


def deep(x: Any) -> Any:
    return copy.deepcopy(x)


__all__ = [
    "EPOCH",
    "POLICY",
    "ROOTS",
    "binding",
    "deep",
    "envelope",
    "evidence",
    "full_evidence",
    "h",
    "registration",
    "request",
    "separated",
    "trace_header",
    "value_ref",
    "values",
    "world",
]
