"""Seed registry (plan v16.1 Y0, R-3 / R-8 / R-9): engine-general.

Every table that once sat on a creative path of the engine (feature names, sign-law shapes, normalizations, world
hypotheses, Möbius maps, matrix functionals, theorem ↔ field maps, Lean fragments, triage rules, conjecture
templates, world generators, thinking families) is a **seed**: a JSON file under `work/m5/seeds/`, with
* `provenance` — `design:R3`, `lit:<source>` or `engine:<round>`;
* `role` — `prior` (it biases search; the engine may reweight or drop it) or `legacy` (kept only to replay a past
  round bit for bit);
* `maskable` — whether a masked run may withhold it.

Code reads seeds only through `load`. A run can **mask** seeds (`mask`), and then `load` returns the empty content,
so a rediscovery test sees nothing of them. Every `load` is logged (`used`), and the provenance ledger v2 counts the
seeds a cycle used as `seed` steps (`provenance.record_v2`).
"""

from __future__ import annotations

import json
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[4]
DIR = ROOT / "work" / "m5" / "seeds"

_MASK: set[str] = set()
_USED: list[str] = []
_CACHE: dict[str, dict[str, Any]] = {}


def _read(name: str) -> dict[str, Any]:
    if name not in _CACHE:
        _CACHE[name] = json.loads((DIR / f"{name}.json").read_text("utf-8"))
    return _CACHE[name]


def load(name: str, default: Any = None) -> Any:
    """The content of a seed, or the empty content of its type when the seed is masked."""
    s = _read(name)
    if name in _MASK and s.get("maskable", True):
        c = s["content"]
        return type(c)() if isinstance(c, (dict, list)) else default
    if name not in _USED:
        _USED.append(name)
    return s["content"]


def meta(name: str) -> dict[str, Any]:
    return {k: v for k, v in _read(name).items() if k != "content"}


def catalog() -> list[dict[str, Any]]:
    return [{"name": f.stem, **meta(f.stem)} for f in sorted(DIR.glob("*.json"))]


def mask(names: set[str] | list[str]) -> None:
    _MASK.clear()
    _MASK.update(names)


def masked() -> set[str]:
    return set(_MASK)


def used(reset: bool = False) -> list[str]:
    out = list(_USED)
    if reset:
        _USED.clear()
    return out


__all__ = ["DIR", "catalog", "load", "mask", "masked", "meta", "used"]
