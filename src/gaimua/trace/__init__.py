"""Requirement binding on the Python side of the traceability matrix (Chapter 98, `[GM-CNF-015]`).

`@implements("GM-ART-018", ...)` marks a function or class as an implementing module of the named requirements;
the matrix generator (`tools/traceability.py`) reads the decorator from the source text, so the binding is
declared once, next to the code, and never in a separate list. Tests name the requirements they check with
`@pytest.mark.requirement(...)`; the pytest plugin of this package writes one receipt per test.
"""

from __future__ import annotations

import re
from collections.abc import Callable
from typing import Final

REQUIREMENT_ID: Final = re.compile(r"^GM-[A-Z]{2,3}-\d{3}$")


def implements[T: Callable[..., object] | type](*ids: str) -> Callable[[T], T]:
    """Bind the decorated function or class to requirement identifiers; the identifiers are checked for form."""
    for i in ids:
        if not REQUIREMENT_ID.match(i):
            raise ValueError(f"not a requirement identifier: {i!r}")
    if not ids:
        raise ValueError("implements() needs at least one requirement identifier")

    def mark(obj: T) -> T:
        setattr(obj, "__gaimua_requirements__", tuple(ids))  # noqa: B010
        return obj

    return mark
