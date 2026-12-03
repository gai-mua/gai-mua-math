"""The canonical byte profile NCB-1 (§19.2; [S01, Vol. III, §87.6, p. 9680]), mirroring `GaiMua.Core.Bytes.Ncb1`.

Every value begins with a one-octet type tag (the octets are fixed by this implementation and published with the
test vectors, BACKFILL BF-002). Lengths and counts are minimal unsigned LEB128. An integer is a sign octet, then the
length and the minimal big-endian magnitude; zero is encoded once and negative zero is refused. A rational is a
reduced numerator and a strictly positive denominator. Floating point is not admitted. A set and a map are sorted by
the encodings of their members (keys) and refuse duplicates; a record orders its fields by field identifier, and
an absent field is not encoded, which is distinct from a field whose value is `Null`. A sum encodes its variant
identifier before its payload.

`decode` is strict: it refuses every byte string that `encode` would not produce, so that `encode(decode(b)) == b`
whenever `decode(b)` succeeds.
"""

from __future__ import annotations

import itertools
from dataclasses import dataclass
from math import gcd
from typing import Final

from gaimua.canon import CanonError
from gaimua.canon.nfc import nfc, normalise
from gaimua.trace import implements

T_NULL: Final = 0x00
T_BOOL: Final = 0x01
T_INT: Final = 0x02
T_RAT: Final = 0x03
T_BYTES: Final = 0x04
T_TEXT: Final = 0x05
T_SEQ: Final = 0x06
T_SET: Final = 0x07
T_MAP: Final = 0x08
T_RECORD: Final = 0x09
T_SUM: Final = 0x0A
MAX_DEPTH: Final = 128


@dataclass(frozen=True, slots=True)
class Null:
    """The null value; a present field whose value is null."""


@dataclass(frozen=True, slots=True)
class Bool:
    """A boolean."""

    value: bool


@dataclass(frozen=True, slots=True)
class Int:
    """An integer of any magnitude."""

    value: int


@dataclass(frozen=True, slots=True)
class Rat:
    """A rational number; `encode` requires it reduced with a positive denominator."""

    num: int
    den: int


@dataclass(frozen=True, slots=True)
class Bytes:
    """Exact octets."""

    value: bytes


@dataclass(frozen=True, slots=True)
class Text:
    """Text under a declared normalisation policy (`NFC` or `PRESERVE`)."""

    value: str
    policy: str = "NFC"


@dataclass(frozen=True, slots=True)
class Seq:
    """An ordered sequence."""

    items: tuple[Value, ...]


@dataclass(frozen=True, slots=True)
class Set:
    """A finite set; the order of `items` is irrelevant."""

    items: tuple[Value, ...]


@dataclass(frozen=True, slots=True)
class Map:
    """A finite map; the order of `entries` is irrelevant."""

    entries: tuple[tuple[Value, Value], ...]


@dataclass(frozen=True, slots=True)
class Record:
    """A record of present fields keyed by unsigned field identifier; an absent field is not listed."""

    fields: tuple[tuple[int, Value], ...]


@dataclass(frozen=True, slots=True)
class Sum:
    """A value of a sum type: the variant identifier and its payload."""

    variant: int
    payload: Value


type Value = Null | Bool | Int | Rat | Bytes | Text | Seq | Set | Map | Record | Sum


def leb128(n: int) -> bytes:
    """Minimal unsigned LEB128."""
    if n < 0:
        raise CanonError("F-BYT-MALFORMED", "LEB128 of a negative number")
    out = bytearray()
    while True:
        b = n & 0x7F
        n >>= 7
        if n:
            out.append(b | 0x80)
        else:
            out.append(b)
            return bytes(out)


def _int_body(i: int) -> bytes:
    m = abs(i)
    mag = m.to_bytes((m.bit_length() + 7) // 8, "big") if m else b""
    return bytes([1 if i < 0 else 0]) + leb128(len(mag)) + mag


def _float_guard(v: object) -> None:
    if isinstance(v, float):
        raise CanonError("F-BYT-FLOAT-ADMITTED", "a floating-point value enters a canonical encoding")


@implements("GM-ART-012", "GM-ART-013", "GM-ART-015", "GM-ART-018")
def encode(v: Value, _depth: int = 0) -> bytes:
    """The NCB-1 bytes of a value."""
    if _depth > MAX_DEPTH:
        raise CanonError("F-BYT-RESOURCE-BOUND", "nesting deeper than the resource profile admits")
    d = _depth + 1
    match v:
        case Null():
            return bytes([T_NULL])
        case Bool(b):
            return bytes([T_BOOL, 1 if b else 0])
        case Int(i):
            _float_guard(i)
            return bytes([T_INT]) + _int_body(i)
        case Rat(n, den):
            _float_guard(n)
            _float_guard(den)
            if den <= 0 or gcd(n, den) != 1:
                raise CanonError("F-BYT-RATIONAL-UNREDUCED", f"{n}/{den} is not reduced with a positive denominator")
            return bytes([T_RAT]) + _int_body(n) + _int_body(den)
        case Bytes(b):
            return bytes([T_BYTES]) + leb128(len(b)) + b
        case Text(s, policy):
            if any(0xD800 <= ord(c) < 0xE000 for c in s):
                raise CanonError("F-BYT-TEXT-INVALID", "text is not a sequence of Unicode scalar values")
            u = normalise(s, policy).encode("utf-8")
            return bytes([T_TEXT]) + leb128(len(u)) + u
        case Seq(xs):
            return bytes([T_SEQ]) + leb128(len(xs)) + b"".join(encode(x, d) for x in xs)
        case Set(xs):
            enc = sorted(encode(x, d) for x in xs)
            if len(set(enc)) != len(enc):
                raise CanonError("F-BYT-DUPLICATE-MEMBER", "a set has two members with one canonical encoding")
            return bytes([T_SET]) + leb128(len(enc)) + b"".join(enc)
        case Map(kvs):
            pairs = sorted((encode(k, d), encode(x, d)) for k, x in kvs)
            keys = [k for k, _ in pairs]
            if len(set(keys)) != len(keys):
                raise CanonError("F-BYT-DUPLICATE-MEMBER", "a map has two keys with one canonical encoding")
            return bytes([T_MAP]) + leb128(len(pairs)) + b"".join(k + x for k, x in pairs)
        case Record(fs):
            ids = [i for i, _ in fs]
            if any(i < 0 for i in ids):
                raise CanonError("F-BYT-MALFORMED", "a field identifier is negative")
            if len(set(ids)) != len(ids):
                raise CanonError("F-BYT-DUPLICATE-MEMBER", "a record lists one field identifier twice")
            body = b"".join(leb128(i) + encode(x, d) for i, x in sorted(fs, key=lambda f: f[0]))
            return bytes([T_RECORD]) + leb128(len(fs)) + body
        case Sum(variant, payload):
            return bytes([T_SUM]) + leb128(variant) + encode(payload, d)


class _Reader:
    __slots__ = ("buf", "pos", "text_policy")

    def __init__(self, buf: bytes, text_policy: str) -> None:
        self.buf, self.pos, self.text_policy = buf, 0, text_policy

    def take(self, n: int) -> bytes:
        if n > len(self.buf) - self.pos:
            raise CanonError("F-BYT-TRUNCATED", "the encoding ends inside a value")
        b = self.buf[self.pos : self.pos + n]
        self.pos += n
        return b

    def byte(self) -> int:
        return self.take(1)[0]

    def leb(self) -> int:
        n, shift = 0, 0
        while True:
            b = self.byte()
            if b == 0 and shift > 0:
                raise CanonError("F-BYT-INTEGER-NONMINIMAL", "overlong LEB128")
            n |= (b & 0x7F) << shift
            shift += 7
            if not b & 0x80:
                return n

    def int_body(self) -> int:
        sign = self.byte()
        if sign not in (0, 1):
            raise CanonError("F-BYT-MALFORMED", "integer sign octet is neither 0 nor 1")
        mag = self.take(self.leb())
        if mag[:1] == b"\x00":
            raise CanonError("F-BYT-INTEGER-NONMINIMAL", "integer magnitude with a leading zero octet")
        if sign == 1 and not mag:
            raise CanonError("F-BYT-INTEGER-NONMINIMAL", "negative zero")
        m = int.from_bytes(mag, "big")
        return -m if sign else m

    def count(self) -> int:
        n = self.leb()
        if n > len(self.buf) - self.pos:
            raise CanonError("F-BYT-TRUNCATED", "a count exceeds the remaining bytes")
        return n

    def value(self, depth: int) -> tuple[Value, bytes]:
        if depth > MAX_DEPTH:
            raise CanonError("F-BYT-RESOURCE-BOUND", "nesting deeper than the resource profile admits")
        start = self.pos
        v = self._value(depth + 1)
        return v, self.buf[start : self.pos]

    def _value(self, d: int) -> Value:
        tag = self.byte()
        match tag:
            case 0x00:
                return Null()
            case 0x01:
                b = self.byte()
                if b not in (0, 1):
                    raise CanonError("F-BYT-MALFORMED", "boolean octet is neither 0 nor 1")
                return Bool(b == 1)
            case 0x02:
                return Int(self.int_body())
            case 0x03:
                n, den = self.int_body(), self.int_body()
                if den <= 0 or gcd(n, den) != 1:
                    raise CanonError("F-BYT-RATIONAL-UNREDUCED", f"{n}/{den}")
                return Rat(n, den)
            case 0x04:
                return Bytes(self.take(self.leb()))
            case 0x05:
                raw = self.take(self.leb())
                try:
                    s = raw.decode("utf-8")
                except UnicodeDecodeError:
                    raise CanonError("F-BYT-TEXT-INVALID", "text is not valid UTF-8") from None
                if self.text_policy == "NFC" and nfc(s) != s:
                    raise CanonError("F-BYT-TEXT-NOT-NORMALISED", "text under NFC is not in NFC")
                return Text(s, self.text_policy)
            case 0x06:
                return Seq(tuple(self.value(d)[0] for _ in range(self.count())))
            case 0x07:
                members = [self.value(d) for _ in range(self.count())]
                self._ordered([e for _, e in members])
                return Set(tuple(v for v, _ in members))
            case 0x08:
                entries = [(self.value(d), self.value(d)) for _ in range(self.count())]
                self._ordered([k[1] for k, _ in entries])
                return Map(tuple((k[0], x[0]) for k, x in entries))
            case 0x09:
                fields: list[tuple[int, Value]] = []
                for _ in range(self.count()):
                    i = self.leb()
                    if fields and i <= fields[-1][0]:
                        code = "F-BYT-DUPLICATE-MEMBER" if i == fields[-1][0] else "F-BYT-ORDER-NONCANONICAL"
                        raise CanonError(code, "record fields are not in strictly increasing identifier order")
                    fields.append((i, self.value(d)[0]))
                return Record(tuple(fields))
            case 0x0A:
                variant = self.leb()
                return Sum(variant, self.value(d)[0])
            case _:
                raise CanonError("F-BYT-UNKNOWN-TAG", f"type tag 0x{tag:02x} is not admitted")

    @staticmethod
    def _ordered(encs: list[bytes]) -> None:
        for a, b in itertools.pairwise(encs):
            if a == b:
                raise CanonError("F-BYT-DUPLICATE-MEMBER", "two members with one canonical encoding")
            if a > b:
                raise CanonError("F-BYT-ORDER-NONCANONICAL", "members are not sorted by their encodings")


@implements("GM-ART-013")
def decode(b: bytes, text_policy: str = "NFC") -> Value:
    """Decode canonical bytes; any non-canonical or trailing byte is refused."""
    r = _Reader(b, text_policy)
    v, _ = r.value(0)
    if r.pos != len(b):
        raise CanonError("F-BYT-TRAILING", "bytes after the value")
    return v
