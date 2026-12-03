"""Artifact identities computed in Python (Problem 12, deterministic identity; `[GM-ART-020]`, `[GM-ART-032]`).

The same functions exist in Lean (`GaiMua.Identity.payloadId`, `recordId`, `bindingDigest`). Two conforming
implementations given the same artifact type, version, canonicalisation profile and payload must emit the same
canonical bytes and hence the same identifiers ([S01, Vol. V, Proposition 2.2, p. 11920]); the conformance tests
compare these with the kernel's answers byte for byte.
"""

from __future__ import annotations

from typing import Any, Final

from gaimua.canon import frame, jcs, ncb1
from gaimua.trace import implements

PAYLOAD_DOMAIN: Final = "GAI-MUA/JCS/ARTIFACT-PAYLOAD/v1"
RECORD_DOMAIN: Final = "GAI-MUA/JCS/ARTIFACT-RECORD/v1"
VALUE_REF_FIELDS: Final = (
    "artifact_ref",
    "canonical_hash",
    "schema_ref",
    "executable_or_service_identity_ref",
    "semantic_closure_ref",
    "dependency_lock_ref",
    "public_trust_material_ref",
    "root_epoch_id",
)
ROOTS: Final = (
    (1, "V5-ROOT-PROOF-KERNEL-AXIOMS", "proof-kernel root"),
    (2, "V5-ROOT-TARGET-FIDELITY", "target-fidelity root"),
    (3, "V5-ROOT-PROVENANCE", "provenance root"),
    (4, "V5-ROOT-SAFETY-POLICY", "capability-and-policy root"),
    (5, "V5-ROOT-SIGNING", "signing root"),
    (6, "V5-ROOT-PROMOTION-AUTHORITY", "promotion authority"),
    (7, "V5-ROOT-ROLLBACK-CONTROLLER", "rollback controller"),
)


@implements("GM-ART-020")
def payload_id(artifact_type: str, schema_version: str, payload: jcs.Json) -> str:
    """The payload identity."""
    return frame.digest(
        PAYLOAD_DOMAIN, f"{artifact_type}@{schema_version}", b"", frame.JCS, jcs.canonical_bytes(payload)
    ).hex


@implements("GM-ART-020")
def record_id(envelope: dict[str, Any]) -> str:
    """The record identity: the envelope without `record_id` and `lifecycle_state`."""
    header = {k: v for k, v in envelope.items() if k not in ("record_id", "lifecycle_state")}
    return frame.digest(RECORD_DOMAIN, "gaimua.artifact-envelope/v1", b"", frame.JCS, jcs.canonical_bytes(header)).hex


def seal_ids(envelope: dict[str, Any]) -> dict[str, Any]:
    """Return the envelope with both identities filled in."""
    e = dict(envelope)
    e["payload_id"] = payload_id(str(e["artifact_type"]), str(e["schema_version"]), e["payload"])
    e["record_id"] = record_id(e)
    return e


def _text(s: str) -> ncb1.Value:
    return ncb1.Text(s, "NFC")


def _value_ref(v: dict[str, Any]) -> ncb1.Value:
    return ncb1.Record(tuple((i, _text(v[f])) for i, f in enumerate(VALUE_REF_FIELDS) if isinstance(v.get(f), str)))


def _entry(e: dict[str, Any]) -> ncb1.Value:
    return ncb1.Record(
        (
            (0, ncb1.Int(int(e.get("ordinal", 0)))),
            (1, _text(str(e.get("stable_id", "")))),
            (2, _text(str(e.get("canonical_role", "")))),
            (3, _value_ref(e.get("root_value_ref") or {})),
        )
    )


@implements("GM-ART-032")
def binding_digest(binding_class: str, epoch: str, entries: list[dict[str, Any]]) -> str:
    """The constitutional binding digest.

    The literal domain of the class, over the NCB-1 encoding of the epoch and the seven ordered triples with every
    field of each value reference.
    """
    domain = frame.EVOLUTION_DOMAIN if binding_class == "evolution" else frame.ENVELOPE_DOMAIN
    value = ncb1.Record(((0, _text(epoch)), (1, ncb1.Seq(tuple(_entry(e) for e in entries)))))
    return frame.digest(domain, "gaimua.constitutional-binding/v1", b"", frame.NCB1, ncb1.encode(value)).hex


def make_binding(binding_class: str, epoch: str, values: list[dict[str, Any]]) -> dict[str, Any]:
    """A complete constitutional binding over seven value references, digest included."""
    entries = [
        {"ordinal": o, "stable_id": s, "canonical_role": r, "root_value_ref": v}
        for (o, s, r), v in zip(ROOTS, values, strict=True)
    ]
    domain = frame.EVOLUTION_DOMAIN if binding_class == "evolution" else frame.ENVELOPE_DOMAIN
    return {
        "contract_epoch": epoch,
        "ordered_stable_root_role_value_refs": entries,
        "digest_domain": domain,
        "constitutional_binding_digest": binding_digest(binding_class, epoch, entries),
    }
