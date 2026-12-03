"""The results record of a release (RELEASE-PLAN.md E7, D93; `[GM-MAT-014]`, §113.12.5 and §113.12.6 of the source).

One record holds the configurations of an ablation run on one frozen task, and the comparison with an archived run
of the same task. The rules are the benchmark constitution's: every item of the task stays visible in every
configuration, whatever its outcome ("Unsupported items remain visible rather than being removed after evaluation");
every aggregate is a count with its denominator; each configuration carries its resources (seconds, kernel calls),
so that configurations are compared on what they spent. A configuration whose outcomes omit an item of the task, or
whose count disagrees with its outcomes, is refused rather than summarised.
"""

from __future__ import annotations

import hashlib
import json
from typing import Any, cast

from gaimua.trace import implements


class ResultsError(ValueError):
    """A configuration that cannot be recorded as it stands."""


def _digest(v: Any) -> str:
    return hashlib.sha256(json.dumps(v, ensure_ascii=False, sort_keys=True).encode("utf-8")).hexdigest()


def _how(r: dict[str, Any]) -> str | None:
    """How a target was proved: the method the record names, else that of the first successful attempt."""
    if r.get("proved") and r.get("by"):
        return str(r["by"])
    for t in cast(list[dict[str, Any]], r.get("tried") or []):
        if t.get("proved"):
            return str(t.get("how") or "")
    return None


@implements("GM-MAT-014")
def configuration(run: dict[str, Any], targets: list[str]) -> dict[str, Any]:
    """One configuration of the ablation, every target of the task listed with its outcome."""
    results = cast(dict[str, dict[str, Any]], run.get("results") or {})
    missing = [t for t in targets if t not in results]
    if missing:
        raise ResultsError(f"configuration {run.get('config')}: targets without an outcome: {missing}")
    proved = [t for t in targets if results[t].get("proved")]
    if sorted(proved) != sorted(cast(list[str], run.get("proved") or [])):
        raise ResultsError(f"configuration {run.get('config')}: the proved list disagrees with the outcomes")
    timeline = cast(list[dict[str, Any]], run.get("timeline") or [])
    return {
        "config": run.get("config"),
        "experts": run.get("experts"),
        "outcomes": [{"target": t, "proved": bool(results[t].get("proved")), "how": _how(results[t])} for t in targets],
        "proved": {"count": len(proved), "of": len(targets)},
        "seconds": run.get("seconds"),
        "kernel_calls": sum(int(s.get("kernel_calls") or 0) for s in timeline),
        "record_sha256": _digest(run),
    }


@implements("GM-MAT-014")
def compare(current: dict[str, Any], archived_proved: list[str], targets: list[str]) -> dict[str, Any]:
    """A configuration against the archived run of the same task: what each proved that the other did not."""
    now = {o["target"] for o in cast(list[dict[str, Any]], current["outcomes"]) if o["proved"]}
    then = set(archived_proved)
    return {
        "archived": {"count": len(then), "of": len(targets)},
        "current": {"count": len(now), "of": len(targets)},
        "only_archived": sorted(then - now),
        "only_current": sorted(now - then),
    }
