"""Unicode normalisation form C over the pinned tables (§19.3, `[GM-ART-017]`).

The algorithm is the one of UAX #15: full canonical decomposition (Hangul syllables algorithmically), canonical
ordering of combining marks, then canonical composition. The tables are those of `_unicode_data` (Unicode 15.0.0),
shared with Lean, so that the result does not depend on the Unicode version of the interpreter. Compatibility
normalisation (NFKC, NFKD) is refused: it identifies distinct mathematical symbols.
"""

from __future__ import annotations

from typing import Final

from gaimua.canon import CanonError
from gaimua.canon import _unicode_data as data
from gaimua.trace import implements

S_BASE, L_BASE, V_BASE, T_BASE = 0xAC00, 0x1100, 0x1161, 0x11A7
L_COUNT, V_COUNT, T_COUNT = 19, 21, 28
N_COUNT = V_COUNT * T_COUNT
S_COUNT = L_COUNT * N_COUNT


def _parse_ccc() -> dict[int, int]:
    out: dict[int, int] = {}
    for item in data.CCC.split(";"):
        cp, k = item.split(":")
        out[int(cp, 16)] = int(k)
    return out


def _parse_decomp() -> dict[int, tuple[int, ...]]:
    out: dict[int, tuple[int, ...]] = {}
    for item in data.DECOMP.split(";"):
        cp, seq = item.split(":")
        out[int(cp, 16)] = tuple(int(x, 16) for x in seq.split())
    return out


def _parse_comp() -> dict[tuple[int, int], int]:
    out: dict[tuple[int, int], int] = {}
    for item in data.COMP.split(";"):
        pair, c = item.split(":")
        a, b = pair.split()
        out[(int(a, 16), int(b, 16))] = int(c, 16)
    return out


CCC: Final = _parse_ccc()
DECOMP: Final = _parse_decomp()
COMP: Final = _parse_comp()


def _decompose(cp: int) -> tuple[int, ...]:
    s = cp - S_BASE
    if 0 <= s < S_COUNT:
        lv = (L_BASE + s // N_COUNT, V_BASE + (s % N_COUNT) // T_COUNT)
        t = s % T_COUNT
        return (*lv, T_BASE + t) if t else lv
    return DECOMP.get(cp, (cp,))


def _compose_pair(a: int, b: int) -> int | None:
    li, vi = a - L_BASE, b - V_BASE
    if 0 <= li < L_COUNT and 0 <= vi < V_COUNT:
        return S_BASE + (li * V_COUNT + vi) * T_COUNT
    si, ti = a - S_BASE, b - T_BASE
    if 0 <= si < S_COUNT and si % T_COUNT == 0 and 0 < ti < T_COUNT:
        return a + ti
    return COMP.get((a, b))


def _reorder(cps: list[int]) -> list[int]:
    """Stable sort of every maximal run of non-starters by combining class."""
    out: list[int] = []
    run: list[int] = []
    for cp in cps:
        if CCC.get(cp, 0) == 0:
            out += sorted(run, key=lambda c: CCC[c])
            run = []
            out.append(cp)
        else:
            run.append(cp)
    out += sorted(run, key=lambda c: CCC[c])
    return out


def _compose(cps: list[int]) -> list[int]:
    out: list[int] = []
    starter: int | None = None
    last_cc: int | None = None  # class of the last character appended after the starter; None if none
    for cp in cps:
        cc = CCC.get(cp, 0)
        if starter is not None and (last_cc is None or (last_cc != 0 and last_cc < cc)):
            c = _compose_pair(out[starter], cp)
            if c is not None:
                out[starter] = c
                continue
        if cc == 0:
            starter, last_cc = len(out), None
        else:
            last_cc = cc
        out.append(cp)
    return out


@implements("GM-ART-017")
def nfc(s: str) -> str:
    """The NFC form of `s` under the pinned tables."""
    cps = [d for ch in s for d in _decompose(ord(ch))]
    return "".join(map(chr, _compose(_reorder(cps))))


@implements("GM-ART-017")
def normalise(s: str, policy: str) -> str:
    """Apply a declared normalisation policy: `NFC` or `PRESERVE`; compatibility forms are refused."""
    if policy == "NFC":
        return nfc(s)
    if policy == "PRESERVE":
        return s
    if policy in ("NFKC", "NFKD"):
        raise CanonError("F-BYT-NFKC-APPLIED", f"{policy} identifies distinct mathematical symbols")
    raise CanonError("F-BYT-NORMALISATION-UNDECLARED", f"unknown normalisation policy {policy!r}")
