"""The storage of the trusted ring as an append-only system (Part III; Chapters 20, 26 and 27).

`eventlog` is the ledger: append-only, deduplicated by idempotency scope and key, applied by compare-and-append
against the expected predecessor, committed into Merkle checkpoints. `artifacts` is the content-addressed artifact
store whose admissions are judged by the Lean kernel. `registry` keeps registry epochs as manifests. Nothing here
decides mathematics, and nothing here offers an update or a delete.
"""

from __future__ import annotations


class StoreRefusal(Exception):  # noqa: N818
    """A refusal of the store, with the failure identifier of the chapter that names it."""

    def __init__(self, code: str, detail: str, field: str = "") -> None:
        super().__init__(f"{code}: {detail}")
        self.code = code
        self.detail = detail
        self.field = field
