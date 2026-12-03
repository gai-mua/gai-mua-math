"""Digest frames and digest domains (§19.2, `[GM-ART-012]`, `[GM-ART-014]`, `[GM-ART-016]`; §21.4, `[GM-ART-033]`).

A digest is SHA-256 over the frame

    NCB1(domain_tag, schema_id, schema_digest, canonical_profile_id, canonical_value_bytes)

with every element length-prefixed by minimal unsigned LEB128 [S01, Vol. III, §87.6, p. 9680]. The domain is the
first element, so that a digest computed for one purpose is never a digest for another; the algorithm is recorded
with every digest. Each registered domain admits exactly one profile: NCB-1 for engine values and bindings, RFC 8785
JCS for JSON evidence packages, edge records, manifests and kernel messages. The two binding domains are the
literals of the sources; the legacy root-set form is refused. The registry is mirrored by `GaiMua.Core.Bytes.Frame`.
"""

from __future__ import annotations

import hashlib
from dataclasses import dataclass
from typing import Final

from gaimua.canon import CanonError
from gaimua.canon.ncb1 import leb128
from gaimua.trace import implements

NCB1: Final = "NCB-1"
JCS: Final = "RFC8785-JCS"
ALGORITHM: Final = "sha-256"
ENVELOPE_DOMAIN: Final = "GAI-MUA/V5/ARTIFACT-ENVELOPE-CONSTITUTIONAL-BINDING/v1"
EVOLUTION_DOMAIN: Final = "GAI-MUA/V6/CONSTITUTIONAL-BINDING/v1"
LEGACY_DOMAINS: Final = ("GAI-MUA/V5/ROOT-SET/v1",)

DOMAINS: Final[dict[str, str]] = {
    ENVELOPE_DOMAIN: NCB1,
    EVOLUTION_DOMAIN: NCB1,
    "GAI-MUA/ENGINE-VALUE/v1": NCB1,
    "GAI-MUA/JCS/EVIDENCE-PACKAGE/v1": JCS,
    "GAI-MUA/JCS/EDGE-RECORD/v1": JCS,
    "GAI-MUA/JCS/MANIFEST/v1": JCS,
    "GAI-MUA/JCS/KERNEL-RPC/v1": JCS,
    "GAI-MUA/JCS/KERNEL-ENVIRONMENT/v1": JCS,
    "GAI-MUA/JCS/ARTIFACT-PAYLOAD/v1": JCS,
    "GAI-MUA/JCS/ARTIFACT-RECORD/v1": JCS,
}


@dataclass(frozen=True, slots=True)
class Digest:
    """A digest with its algorithm, domain and profile recorded (`[GM-ART-016]`)."""

    algorithm: str
    domain: str
    profile: str
    hex: str

    def to_json(self) -> dict[str, str]:
        """The wire form, shared with Lean."""
        return {"algorithm": self.algorithm, "digest": self.hex, "domain": self.domain, "profile": self.profile}

    @staticmethod
    def from_json(obj: dict[str, str]) -> Digest:
        """Read a digest record; a digest without its algorithm is refused."""
        if "algorithm" not in obj:
            raise CanonError("F-BYT-ALGORITHM-UNRECORDED", "a digest is stored without its algorithm")
        return Digest(obj["algorithm"], obj["domain"], obj["profile"], obj["digest"])


def _lp(b: bytes) -> bytes:
    return leb128(len(b)) + b


def check_domain(domain: str, profile: str) -> None:
    """Refuse a legacy or unregistered domain, and a profile the domain does not admit."""
    if domain in LEGACY_DOMAINS:
        raise CanonError("F-BIND-LEGACY-FORM", f"the legacy form {domain} is refused")
    if domain not in DOMAINS:
        raise CanonError("F-BYT-DOMAIN-UNREGISTERED", f"{domain} is not a registered digest domain")
    if DOMAINS[domain] != profile:
        raise CanonError("F-BYT-PROFILE-SUBSTITUTED", f"{domain} requires {DOMAINS[domain]}, not {profile}")


@implements("GM-ART-012", "GM-ART-014")
def frame(domain: str, schema_id: str, schema_digest: bytes, profile: str, payload: bytes) -> bytes:
    """The frame over which a digest is computed."""
    check_domain(domain, profile)
    return b"".join(_lp(x) for x in (domain.encode(), schema_id.encode(), schema_digest, profile.encode(), payload))


@implements("GM-ART-014", "GM-ART-016")
def digest(domain: str, schema_id: str, schema_digest: bytes, profile: str, payload: bytes) -> Digest:
    """SHA-256 over the frame, with algorithm, domain and profile recorded."""
    h = hashlib.sha256(frame(domain, schema_id, schema_digest, profile, payload)).hexdigest()
    return Digest(ALGORITHM, domain, profile, h)


@implements("GM-ART-014")
def accept(d: Digest, domain: str) -> Digest:
    """Accept a digest for use under `domain`; a digest of another domain is refused."""
    if d.algorithm != ALGORITHM:
        raise CanonError("F-BYT-ALGORITHM-UNRECORDED", f"unknown digest algorithm {d.algorithm!r}")
    if d.domain != domain:
        raise CanonError("F-BYT-DOMAIN-REUSED", f"a digest under {d.domain} is offered under {domain}")
    return d
