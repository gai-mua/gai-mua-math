"""Discharge receipts (D31): content-addressed records that a hypothesis of a licence rule is discharged.

The Lean kernel checks every receipt (`GaiMua.Licence.Receipt`); this module only builds them, with the same
identity the kernel recomputes: the SHA-256 frame under `GAI-MUA/JCS/EVIDENCE-PACKAGE/v1`, schema
`gaimua.discharge-receipt/v1`, over the receipt without its `receipt_id`. Signatures are Ed25519 over the messages
the kernel verifies; signing is an act of the authority holding the key, never of the producer of the claim.
"""

from __future__ import annotations

import hashlib
from typing import Any, Final, NamedTuple

from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
from cryptography.hazmat.primitives.serialization import Encoding, PublicFormat

from gaimua.canon import frame, jcs
from gaimua.trace import implements

DOMAIN: Final = "GAI-MUA/JCS/EVIDENCE-PACKAGE/v1"
SCHEMA: Final = "gaimua.discharge-receipt/v1"
CARD_SCHEMA: Final = "gaimua.theorem-card/v1"
KINDS: Final = ("record", "certificate", "proof", "citation", "authority")


class Use(NamedTuple):
    """What a receipt is bound to: the rule (subject), the claim (target) and the registry epoch."""

    subject: str
    target: str
    epoch: str


def public_hex(key: Ed25519PrivateKey) -> str:
    """The raw public key, as lowercase hexadecimal."""
    return key.public_key().public_bytes(Encoding.Raw, PublicFormat.Raw).hex()


def _digest(schema: str, value: Any) -> str:
    return frame.digest(DOMAIN, schema, b"", frame.JCS, jcs.canonical_bytes(value)).hex


def receipt_id(receipt: dict[str, Any]) -> str:
    """The identity of a receipt: the digest of everything but its identity."""
    return _digest(SCHEMA, {k: v for k, v in receipt.items() if k != "receipt_id"})


def card_digest(card: dict[str, Any]) -> str:
    """The digest a theorem-registry signature covers."""
    return _digest(CARD_SCHEMA, card)


def sha256_text(s: str) -> str:
    """The SHA-256 of a statement, as the kernel computes it."""
    return hashlib.sha256(s.encode("utf-8")).hexdigest()


def decision_message(subject: str, obligation: str, target: str, epoch: str) -> bytes:
    """The bytes an authority signs to discharge `obligation` of `subject` for `target` in `epoch`."""
    return f"GAI-MUA/AUTHORITY-DECISION/v1|{subject}|{obligation}|{target}|{epoch}".encode()


def fidelity_message(obligation: str, statement: str, target: str, epoch: str) -> bytes:
    """The bytes an authority signs to attest that `statement` is the obligation (target fidelity)."""
    return f"GAI-MUA/TARGET-FIDELITY/v1|{obligation}|{sha256_text(statement)}|{target}|{epoch}".encode()


def card_message(card: dict[str, Any]) -> bytes:
    """The bytes the theorem registry signs to admit a card."""
    return f"GAI-MUA/THEOREM-REGISTRY/v1|{card_digest(card)}".encode()


def signature(key: Ed25519PrivateKey, message: bytes) -> dict[str, str]:
    """A signature record `{key, signature}` as the kernel reads it."""
    return {"key": public_hex(key), "signature": key.sign(message).hex()}


@implements("GM-ART-037")
def make(kind: str, obligation: str, use: Use, payload: dict[str, Any]) -> dict[str, Any]:
    """A receipt with its content-addressed identity."""
    if kind not in KINDS:
        raise ValueError(f"not a receipt kind: {kind!r}")
    r: dict[str, Any] = {
        "kind": kind,
        "obligation": obligation,
        "subject": use.subject,
        "target": use.target,
        "epoch": use.epoch,
        "payload": payload,
    }
    return {**r, "receipt_id": receipt_id(r)}
