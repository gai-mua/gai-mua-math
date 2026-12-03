"""Failure identifiers belong to the registered families of the edition (`[GM-ART-059]`).

The families are generated from the frozen failure-family tables (`gaimua._failure_registry`, by
`tools/sw_codes.py`), together with the families the specification extension defines (MCL, merged into the edition
at S3.5). The orchestrator reports a refusal only under an identifier of a registered family.
"""

from __future__ import annotations

from gaimua._failure_registry import EXTENSION_FAMILIES, FAMILIES
from gaimua.trace import implements


class UnregisteredFailure(ValueError):  # noqa: N818
    """An identifier outside every registered family."""


@implements("GM-ART-059")
def family_of(code: str) -> str:
    """The family of a failure identifier; an identifier of no registered family is refused."""
    parts = code.split("-")
    if len(parts) < 3 or parts[0] != "F" or (parts[1] not in FAMILIES and parts[1] not in EXTENSION_FAMILIES):
        raise UnregisteredFailure(f"{code} belongs to no registered failure family")
    return parts[1]
