"""Value descriptors: the implementation-independent JSON form of an NCB-1 value (§19.5, `TestVector.typed_value`).

    {"t": "null"}                         {"t": "bool", "v": true}
    {"t": "int", "v": "-5"}               {"t": "rat", "n": "1", "d": "3"}       integers as decimal strings
    {"t": "bytes", "hex": "00ff"}         {"t": "text", "s": "…", "policy": "NFC"}
    {"t": "seq", "xs": [...]}             {"t": "set", "xs": [...]}
    {"t": "map", "kvs": [[k, v], ...]}    {"t": "record", "fields": [[id, v], ...]}
    {"t": "sum", "variant": 3, "payload": v}

Integers are written as strings so that a descriptor may carry an integer of any size without leaving I-JSON. The
type `float` exists only to be refused: no floating-point value enters a canonical encoding (`[GM-ART-015]`).
The same reader is implemented in Lean (`GaiMua.Core.Bytes.Descriptor`).
"""

from __future__ import annotations

import re
from typing import Any, cast

from gaimua.canon import CanonError
from gaimua.canon import ncb1 as n
from gaimua.canon.jcs import Json

_INT = re.compile(r"^-?(0|[1-9][0-9]*)$")


def _int(s: Any) -> int:
    if not isinstance(s, str) or not _INT.match(s) or s == "-0":
        raise CanonError("F-BYT-DESCRIPTOR-MALFORMED", f"not a canonical decimal integer: {s!r}")
    return int(s)


def _nat(x: Any) -> int:
    if not isinstance(x, int) or isinstance(x, bool) or x < 0:
        raise CanonError("F-BYT-DESCRIPTOR-MALFORMED", f"not a natural number: {x!r}")
    return x


def to_value(d: Json) -> n.Value:
    """Read a descriptor."""
    if not isinstance(d, dict) or not isinstance(d.get("t"), str):
        raise CanonError("F-BYT-DESCRIPTOR-MALFORMED", "a descriptor is an object with a string member 't'")
    o = cast(dict[str, Any], d)
    match o["t"]:
        case "null":
            return n.Null()
        case "bool":
            if not isinstance(o.get("v"), bool):
                raise CanonError("F-BYT-DESCRIPTOR-MALFORMED", "bool without a boolean 'v'")
            return n.Bool(o["v"])
        case "int":
            return n.Int(_int(o.get("v")))
        case "rat":
            return n.Rat(_int(o.get("n")), _int(o.get("d")))
        case "bytes":
            h = o.get("hex")
            if not isinstance(h, str) or not re.fullmatch(r"(?:[0-9a-f]{2})*", h):
                raise CanonError("F-BYT-DESCRIPTOR-MALFORMED", "bytes without lowercase hex")
            return n.Bytes(bytes.fromhex(h))
        case "text":
            s, policy = o.get("s"), o.get("policy", "NFC")
            if not isinstance(s, str) or not isinstance(policy, str):
                raise CanonError("F-BYT-DESCRIPTOR-MALFORMED", "text without a string 's'")
            return n.Text(s, policy)
        case "float":
            raise CanonError("F-BYT-FLOAT-ADMITTED", "a floating-point value enters a canonical encoding")
        case "seq" | "set":
            xs = o.get("xs")
            if not isinstance(xs, list):
                raise CanonError("F-BYT-DESCRIPTOR-MALFORMED", f"{o['t']} without a list 'xs'")
            items = tuple(to_value(x) for x in cast(list[Json], xs))
            return n.Seq(items) if o["t"] == "seq" else n.Set(items)
        case "map":
            kvs = o.get("kvs")
            if not isinstance(kvs, list):
                raise CanonError("F-BYT-DESCRIPTOR-MALFORMED", "map without a list 'kvs'")
            pairs: list[tuple[n.Value, n.Value]] = []
            for kv in cast(list[Json], kvs):
                if not isinstance(kv, list) or len(kv) != 2:
                    raise CanonError("F-BYT-DESCRIPTOR-MALFORMED", "a map entry is a pair")
                pairs.append((to_value(kv[0]), to_value(kv[1])))
            return n.Map(tuple(pairs))
        case "record":
            fs = o.get("fields")
            if not isinstance(fs, list):
                raise CanonError("F-BYT-DESCRIPTOR-MALFORMED", "record without a list 'fields'")
            fields: list[tuple[int, n.Value]] = []
            for f in cast(list[Json], fs):
                if not isinstance(f, list) or len(f) != 2:
                    raise CanonError("F-BYT-DESCRIPTOR-MALFORMED", "a record field is a pair")
                fields.append((_nat(f[0]), to_value(f[1])))
            return n.Record(tuple(fields))
        case "sum":
            return n.Sum(_nat(o.get("variant")), to_value(o.get("payload")))
        case t:
            raise CanonError("F-BYT-DESCRIPTOR-MALFORMED", f"unknown descriptor type {t!r}")
