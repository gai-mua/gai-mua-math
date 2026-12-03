"""Provenance ledger and autonomy measure (E71, plan v15): engine-general (D71).

Every creative step of a cycle is recorded with its source:
* `engine` — the engine produced it (search, data, abduction, generation);
* `R3` — the session model proposed it (an idea, a theorem, a test design), and the engine and kernel checked it;
* `human` — the author.

The R3 share is the reverse indicator of emergence. The dissolution standard asks for ≤ 30% per cycle. A step counts
as `engine` only if the engine found it inside a search space. The search spaces themselves (grammars, feature
libraries) are recorded separately as `design`, with their author. They are infrastructure, not creative steps, and
the report says so.
"""

from __future__ import annotations

import json
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[4]
LEDGER = ROOT / "out" / "m5" / "rsl" / "provenance.json"


def baseline() -> dict[str, Any]:
    from gaimua.discover import seeds as SE  # noqa: PLC0415

    return {k: [tuple(x) for x in v] for k, v in SE.load("provenance-baseline-v14").items()}


def share(steps: list[tuple[str, str]]) -> float:
    return round(sum(1 for _, s in steps if s == "R3") / len(steps), 3) if steps else 0.0


def load() -> dict[str, Any]:
    if LEDGER.exists():
        return json.loads(LEDGER.read_text("utf-8"))
    return {"cycles": {k: {"steps": v, "r3_share": share(v)} for k, v in baseline().items()}, "designs": []}


def record(cycle: str, steps: list[tuple[str, str]], designs: list[tuple[str, str]]) -> dict[str, Any]:
    led = load()
    led["cycles"][cycle] = {"steps": steps, "r3_share": share(steps)}
    led["designs"] = [d for d in led["designs"] if d[0] != cycle] + [[cycle, n, a] for n, a in designs]
    LEDGER.parent.mkdir(parents=True, exist_ok=True)
    LEDGER.write_bytes((json.dumps(led, ensure_ascii=False, indent=1) + "\n").encode("utf-8"))
    return led


# ---- v2 (plan v16.1 Y0, R-7): designs, seeds, scripts and generators count

R3_KINDS = ("R3", "design:R3", "script:R3", "seed:R3")


def share_v2(steps: list[dict[str, Any]]) -> float:
    """Every creative step, design, seed and script is one unit; the R3 share is the units authored by the session
    model. A seed counts as R3 when its provenance is a design by R3 and the cycle used it."""
    return round(sum(1 for x in steps if x["source"] in R3_KINDS) / len(steps), 3) if steps else 0.0


def record_v2(cycle: str, steps: list[dict[str, Any]], seeds_used: list[str] | None = None) -> dict[str, Any]:
    from gaimua.discover import seeds as SE  # noqa: PLC0415

    units = list(steps)
    for name in seeds_used or []:
        prov = SE.meta(name).get("provenance", "")
        units.append({"step": f"seed {name}", "source": "seed:R3" if "design:R3" in prov else "seed:lit"})
    led = load()
    led.setdefault("cycles_v2", {})[cycle] = {"units": units, "r3_share": share_v2(units)}
    LEDGER.parent.mkdir(parents=True, exist_ok=True)
    LEDGER.write_bytes((json.dumps(led, ensure_ascii=False, indent=1) + "\n").encode("utf-8"))
    return led


def rebaseline() -> dict[str, float]:
    """The v14 and v15 cycles under the v2 accounting: their recorded steps, their recorded designs, and one script
    unit each (every ladder of those cycles was written step by step by R3)."""
    led = load()
    out = {}
    for c, v in led["cycles"].items():
        units = [{"step": n, "source": s} for n, s in v["steps"]]
        units += [
            {"step": n, "source": "design:R3" if a.startswith("R3") else "design:" + a}
            for cc, n, a in led.get("designs", [])
            if cc == c
        ]
        units.append({"step": f"ladder script of {c}", "source": "script:R3"})
        led.setdefault("cycles_v2", {})[c] = {"units": units, "r3_share": share_v2(units), "rebaselined": True}
        out[c] = share_v2(units)
    LEDGER.write_bytes((json.dumps(led, ensure_ascii=False, indent=1) + "\n").encode("utf-8"))
    return out


__all__ = ["baseline", "load", "rebaseline", "record", "record_v2", "share", "share_v2"]
