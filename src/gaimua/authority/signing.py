"""Signing execution (Ed25519) and human authorisation (`[GM-PRM-002]`, `[GM-PRM-020]`, `[GM-PRM-024]`, Prop. 5.1).

The signing root authenticates exact, purpose-separated canonical statements and decides nothing: it signs a
statement only when (i) the caller holds the signing capability, (ii) the purpose is one of the registered purposes,
(iii) the statement names the digest of the artifact it is about, and (iv) a decision of the Lean gate granted the
transition for exactly that digest. The signed bytes are the RFC 8785 canonical statement framed under its own
digest domain, so a signature is never detached from the artifact hash.

A human authorisation is a signature by a key a human principal holds. This package contains no function that
creates, loads or uses a human key on its own initiative: `HumanAuthoriser` is constructed only from key bytes the
caller supplies, and nothing in the orchestration constructs one. The orchestration receives an authorisation and
verifies it.
"""

from __future__ import annotations

import base64
from dataclasses import dataclass
from typing import Any, Final, cast

from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey, Ed25519PublicKey

from gaimua import outcome
from gaimua.authority.capability import Capability, CapabilityAuthority, CapabilityRefusal
from gaimua.canon import frame, jcs
from gaimua.trace import implements

STATEMENT_DOMAIN: Final = "GAI-MUA/JCS/EVIDENCE-PACKAGE/v1"
STATEMENT_SCHEMA: Final = "gaimua.signed-statement/v1"
PURPOSES: Final = frozenset(
    {"promotion-decision", "publication-authorisation", "epoch-authorisation", "retraction-authorisation"}
)


def statement_bytes(statement: dict[str, Any]) -> bytes:
    """The framed bytes a signature is over."""
    return frame.frame(STATEMENT_DOMAIN, STATEMENT_SCHEMA, b"", frame.JCS, jcs.canonical_bytes(statement))


@dataclass(frozen=True, slots=True)
class Signed:
    """A signed statement: the statement, the signer's public key and the signature, both base64."""

    statement: dict[str, Any]
    public_key: str
    signature: str
    principal_kind: str

    def verify(self) -> bool:
        """Verify the signature over the framed statement."""
        try:
            pk = Ed25519PublicKey.from_public_bytes(base64.b64decode(self.public_key))
            pk.verify(base64.b64decode(self.signature), statement_bytes(self.statement))
        except (InvalidSignature, ValueError):
            return False
        return True

    def to_json(self) -> dict[str, Any]:
        """The wire form."""
        return {
            "statement": self.statement,
            "public_key": self.public_key,
            "signature": self.signature,
            "principal_kind": self.principal_kind,
        }


def _pub(key: Ed25519PrivateKey) -> str:
    return base64.b64encode(key.public_key().public_bytes_raw()).decode()


def _sign(key: Ed25519PrivateKey, statement: dict[str, Any], kind: str) -> Signed:
    sig = key.sign(statement_bytes(statement))
    return Signed(statement, _pub(key), base64.b64encode(sig).decode(), kind)


class SigningRoot:
    """The signing root: authenticates statements the gate has granted; holds the machine signing key."""

    def __init__(self, authority: CapabilityAuthority, name: str, key: Ed25519PrivateKey) -> None:
        self.authority = authority
        self.name = name
        self._key = key

    @property
    def public_key(self) -> str:
        """The base64 public key."""
        return _pub(self._key)

    @implements("GM-PRM-002", "GM-CAP-001", "GM-KER-005", "GM-PRM-020")
    def sign_decision(self, cap: Capability | None, purpose: str, decision: outcome.Outcome) -> Signed:
        """Sign the decision of the gate.

        Refused without the capability, for an unknown purpose, or without a granted decision naming the digest.
        """
        self.authority.require(cap, "sign", self.name)
        if purpose not in PURPOSES:
            raise CapabilityRefusal("F-PRM-DOSSIER-SIGNED", f"{purpose} is not a registered signing purpose")
        if not isinstance(decision, outcome.Success):
            raise CapabilityRefusal("F-GAT-AUTHORISATION-ABSENT", "only a granted decision is signed")
        raw: object = decision.value
        value: dict[str, Any] = cast(dict[str, Any], raw) if isinstance(raw, dict) else {}
        digest = value.get("subject_digest")
        if value.get("decision") != "Granted" or not isinstance(digest, str) or len(digest) != 64:
            raise CapabilityRefusal("F-GAT-AUTHORISATION-ABSENT", "the decision does not name the artifact digest")
        statement = {"purpose": purpose, "subject_digest": digest, "decision": value, "epoch": self.authority.epoch}
        return _sign(self._key, statement, "machine")


class HumanAuthoriser:
    """A human principal's key, supplied by that principal. Never constructed by the orchestration."""

    def __init__(self, private_key_bytes: bytes, principal: str) -> None:
        self._key = Ed25519PrivateKey.from_private_bytes(private_key_bytes)
        self.principal = principal

    @property
    def public_key(self) -> str:
        """The base64 public key."""
        return _pub(self._key)

    @implements("GM-PRM-002", "GM-PRM-024")
    def authorise(self, purpose: str, subject_digest: str, manifest_digest: str | None = None) -> Signed:
        """Sign an authorisation over the artifact digest (and the sealed manifest digest, for publication)."""
        if purpose not in PURPOSES:
            raise CapabilityRefusal("F-PRM-DOSSIER-SIGNED", f"{purpose} is not a registered purpose")
        st: dict[str, Any] = {"purpose": purpose, "subject_digest": subject_digest, "principal": self.principal}
        if manifest_digest is not None:
            st["manifest_digest"] = manifest_digest
        return _sign(self._key, st, "human")


@implements("GM-PRM-002", "GM-PRM-020", "GM-PRM-024")
def check_authorisation(
    auth: Signed | None, subject_digest: str, trusted_humans: set[str], manifest_digest: str | None = None
) -> dict[str, Any] | None:
    """The authorisation record the gate decides on.

    It is verified only for a valid signature by a registered human key over exactly this digest (and this sealed
    manifest digest, where one is required).
    """
    if auth is None:
        return None
    ok = (
        auth.principal_kind == "human"
        and auth.public_key in trusted_humans
        and auth.verify()
        and auth.statement.get("subject_digest") == subject_digest
        and (manifest_digest is None or auth.statement.get("manifest_digest") == manifest_digest)
    )
    return {
        "principal_kind": auth.principal_kind,
        "digest": str(auth.statement.get("subject_digest", "")),
        "signature_verified": ok,
    }
