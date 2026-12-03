"""RFC 8785 JSON Canonicalization Scheme, restricted to I-JSON integers (§19.1, `[GM-ART-012]`, BACKFILL BF-003).

`parse` is strict: duplicate member names, lone surrogates, a number with a fraction or an exponent, an integer
outside [-(2^53-1), 2^53-1], NaN and Infinity are refused. `canonical` serialises without insignificant whitespace,
sorts members by the UTF-16 code units of their names and escapes strings as ECMAScript `JSON.stringify` does. The
failure codes are those of `GaiMua.Json` in Lean.
"""

from __future__ import annotations

import json
from typing import Any, Final

from gaimua.canon import CanonError
from gaimua.trace import implements

type Json = bool | int | str | list[Json] | dict[str, Json] | None

MAX_SAFE: Final = 2**53 - 1
_ESC: Final = {'"': '\\"', "\\": "\\\\", "\b": "\\b", "\f": "\\f", "\n": "\\n", "\r": "\\r", "\t": "\\t"}


def _pairs(kvs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in kvs:
        if k in out:
            raise CanonError("F-BYT-JSON-DUPLICATE-KEY", f"duplicate member name {k!r}")
        out[k] = v
    return out


def _float(s: str) -> None:
    raise CanonError("F-BYT-FLOAT-ADMITTED", f"the number {s} has a fraction or an exponent")


def _constant(s: str) -> None:
    raise CanonError("F-BYT-JSON-SYNTAX", f"{s} is not JSON")


def _int(s: str) -> int:
    if len(s.lstrip("-")) > 16:  # before int(): Python limits the length of a decimal conversion
        raise CanonError("F-BYT-JSON-INT-RANGE", "integer outside [-(2^53-1), 2^53-1]")
    v = int(s)
    if abs(v) > MAX_SAFE:
        raise CanonError("F-BYT-JSON-INT-RANGE", "integer outside [-(2^53-1), 2^53-1]")
    return v


def _check_text(v: Json) -> None:
    if isinstance(v, str):
        if any(0xD800 <= ord(c) < 0xE000 for c in v):
            raise CanonError("F-BYT-JSON-SURROGATE", "lone surrogate")
    elif isinstance(v, list):
        for x in v:
            _check_text(x)
    elif isinstance(v, dict):
        for k, x in v.items():
            _check_text(k)
            _check_text(x)


@implements("GM-ART-012")
def parse(text: str) -> Json:
    """Parse one JSON document under the strict profile."""
    try:
        v: Json = json.loads(
            text, object_pairs_hook=_pairs, parse_float=_float, parse_int=_int, parse_constant=_constant
        )
    except CanonError:
        raise
    except json.JSONDecodeError as e:
        raise CanonError("F-BYT-JSON-SYNTAX", e.msg) from None
    _check_text(v)
    return v


def _quote(s: str) -> str:
    return '"' + "".join(_ESC.get(c) or (f"\\u{ord(c):04x}" if ord(c) < 0x20 else c) for c in s) + '"'


def _utf16(s: str) -> bytes:
    return s.encode("utf-16-be", "surrogatepass")


@implements("GM-ART-012")
def canonical(v: Json) -> str:
    """The RFC 8785 canonical text of a value."""
    if v is None:
        return "null"
    if v is True:
        return "true"
    if v is False:
        return "false"
    if isinstance(v, int):
        if abs(v) > MAX_SAFE:
            raise CanonError("F-BYT-JSON-INT-RANGE", "integer outside [-(2^53-1), 2^53-1]")
        return str(v)
    if isinstance(v, str):
        return _quote(v)
    if isinstance(v, list):
        return "[" + ",".join(canonical(x) for x in v) + "]"
    if isinstance(v, dict):  # pyright: ignore[reportUnnecessaryIsInstance]
        items = sorted(v.items(), key=lambda kv: _utf16(kv[0]))
        return "{" + ",".join(_quote(k) + ":" + canonical(x) for k, x in items) + "}"
    raise CanonError("F-BYT-FLOAT-ADMITTED", f"not a canonical JSON value: {type(v).__name__}")


def canonical_bytes(v: Json) -> bytes:
    """The UTF-8 bytes of the canonical text."""
    return canonical(v).encode("utf-8")
