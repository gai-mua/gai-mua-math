"""Canonical bytes (Part III, Chapter 19): NCB-1 for engine values, RFC 8785 JCS for JSON, domain-tagged digests.

The package mirrors `GaiMua.Core.Bytes` in Lean byte for byte; the two implementations share one set of test
vectors (`work/vectors/canonical-v1.json`), and a release is not made while any vector diverges
(`F-BYT-VECTOR-DIVERGENT`).
"""

from __future__ import annotations


class CanonError(ValueError):
    """A value or a document is refused by the canonical encoding; `code` is the failure code of Chapter 19."""

    def __init__(self, code: str, detail: str) -> None:
        super().__init__(f"{code}: {detail}")
        self.code = code
        self.detail = detail
