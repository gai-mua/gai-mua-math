"""Statement freeze (E10): the statements of the method library and the campaigns do not change unannounced.

The frozen set maps a theorem's name to the SHA-256 of its statement as the kernel holds it (computed by the axiom
audit). `drift` compares a frozen set with the current one; `tools/statement_freeze.py` is the gate that runs it.
"""

from __future__ import annotations

from collections.abc import Mapping
from typing import Any, Final

from gaimua.trace import implements

PREFIXES: Final = ("GaiMua.Core.Method", "GaiMua.Core.Campaigns", "GaiMua.Campaigns")


def frozen_set(audit: Mapping[str, Any]) -> dict[str, dict[str, Any]]:
    """The theorems of the audit that the freeze covers: bound to a requirement, in a method or campaign module."""
    return {
        t["name"]: {
            "module": t["module"],
            "requirements": sorted(t["requirements"]),
            "statement_sha256": t.get("statement_sha256") or "",
        }
        for t in audit.get("theorems", [])
        if t["kind"] == "theorem" and t["requirements"] and t["module"].startswith(PREFIXES)
    }


@implements("GM-MCL-023")
def drift(frozen: Mapping[str, Mapping[str, Any]], now: Mapping[str, Mapping[str, Any]]) -> list[str]:
    """Every difference between the frozen statements and the current ones (F-MCL-STATEMENT-DRIFT)."""
    errs: list[str] = []
    for n, f in sorted(frozen.items()):
        c = now.get(n)
        if c is None:
            errs.append(f"F-MCL-STATEMENT-DRIFT: {n} is frozen but no longer exists")
        elif c["statement_sha256"] != f["statement_sha256"]:
            errs.append(f"F-MCL-STATEMENT-DRIFT: the statement of {n} changed")
    for n, c in sorted(now.items()):
        if not c["statement_sha256"]:
            errs.append(f"F-MCL-STATEMENT-DRIFT: {n} has no statement digest in the audit")
        elif n not in frozen:
            errs.append(f"F-MCL-STATEMENT-DRIFT: {n} is not frozen")
    return errs
