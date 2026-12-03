"""The Rising-Sea Loop (RSL): GAI-MUA's general mathematical-universe discovery loop (plan v13.1, D70).

> ① discover obstructions → ② propose conjectures → ③ reason and prove in Lean → ④ on an obstruction that cannot be
> routed, reason creatively and **discover a new mathematical structure** → ⑤ **abstract and distil** it into a new
> mathematical language → ⑥ build new mathematical worlds → ⑦ Aha and rising-sea events → ⑧ verify in Lean, then back
> to ①: an iterated loop (D72).

Step ⑤ may only abstract structure that step ④ discovered on raw data of unrouted obstructions. There is no lookup
table (`structure.abstract`, emergence gate E53).

This module is the **problem-independent core**. A **profile** (`Profile`) supplies the problem: the domain fields of
its obstructions, its triage rules, its world-genome operators, its router and admission, its benchmark and its target
function. T3 is the first profile (`rsl_t3`). Judgement stays in the kernel (R1), and the core only schedules (R2).

* `ONF` — the obstruction normal form. Generic fields are `world`, `block`, `missing` and `distance`; profile fields go
  in `fields`.
* `Operator` — a world-genome operator: `applies(onf)`, `predict(onf)` returning the predicted improvement and the
  evidence, `calibrate(onf, pred)`, and the proposal (the worlds, packs or language it would admit).
* `Profile` — `route(onf, masked)` covers ③, `triage(onf)` ④, `operators` ⑤⑥, `admit(proposal, masked)` ⑥.
* `Tide` — the controller. One cycle is ① → ⑧ on one obstruction, with a stage record. `run` iterates over a queue
  with a budget, ordered by target distance; every failure is recorded.
* Sea level: the weighted share of closed obstructions. Aha events are obstructions removed after an admission, with
  the kernel receipt. A rising-sea event is one admission that removes ≥ 3 obstructions of distinct world types, or
  ≥ 3 obstructions sharing one template.
"""

from __future__ import annotations

import time
from collections.abc import Callable
from dataclasses import dataclass, field
from typing import Any

from gaimua.trace import implements


@dataclass
class ONF:
    world: str
    block: str
    missing: str
    fields: dict[str, Any] = field(default_factory=dict[str, Any])
    distance: float = 1.0
    source: str = ""
    template: str = ""


@dataclass
class Operator:
    id: str
    name: str
    applies: Callable[[ONF], bool]
    predict: Callable[[ONF], dict[str, Any]]
    calibrate: Callable[[ONF, dict[str, Any]], bool] = lambda o, p: True


@dataclass
class Profile:
    name: str
    target: str
    route: Callable[[ONF, set[str]], dict[str, Any]]
    triage: Callable[[ONF], str]
    operators: list[Operator]
    admit: Callable[[dict[str, Any], set[str]], set[str]]
    conjecture: Callable[[ONF], dict[str, Any]] = lambda o: {}
    language: Callable[[ONF, dict[str, Any]], dict[str, Any]] = lambda o, p: {}


@dataclass
class CycleRecord:
    onf: ONF
    stages: dict[str, Any] = field(default_factory=dict[str, Any])
    closed: bool = False
    admitted: set[str] = field(default_factory=set[str])
    seconds: float = 0.0


class Tide:
    def __init__(self, profile: Profile, budget_cycles: int = 50) -> None:
        self.p = profile
        self.budget = budget_cycles
        self.log: list[CycleRecord] = []
        self.aha: list[dict[str, Any]] = []

    @implements("GM-MAT-010")
    def cycle(self, onf: ONF, masked: set[str]) -> CycleRecord:
        t0 = time.time()
        rec = CycleRecord(onf)
        rec.stages["1_obstruction"] = {"world": onf.world, "missing": onf.missing, "fields": onf.fields}
        rec.stages["2_conjecture"] = self.p.conjecture(onf)
        r = self.p.route(onf, masked)
        rec.stages["3_route"] = {k: v for k, v in r.items() if k != "raw"}
        if r.get("ok"):
            rec.closed = True
            rec.stages["8_verify"] = {"kernel": r.get("kernel"), "status": r.get("status")}
            rec.seconds = round(time.time() - t0, 2)
            return rec
        action = self.p.triage(onf)
        rec.stages["4_triage"] = action
        props = []
        for op in self.p.operators:
            if not op.applies(onf):
                continue
            pred = op.predict(onf)
            pred["calibrated"] = bool(pred.get("improves")) and op.calibrate(onf, pred)
            props.append({"operator": op.id, "name": op.name, **pred})
        rec.stages["6_world_proposals"] = props
        good = [x for x in props if x.get("improves") and x.get("calibrated") and x.get("proposal")]
        # ⑤ follows ④: language is invented from the structure discovered on the unrouted obstruction (D72)
        rec.stages["5_language"] = [self.p.language(onf, x) for x in (good or props[:1])]
        for x in good:
            adm = self.p.admit(x["proposal"], masked)
            if not adm:
                continue
            rec.admitted |= adm
            r2 = self.p.route(onf, masked - adm)
            rec.stages["8_verify"] = {k: v for k, v in r2.items() if k != "raw"}
            if r2.get("ok"):
                rec.closed = True
                self.aha.append(
                    {
                        "obstruction": f"{onf.world}/{onf.missing}",
                        "removed_by": x["operator"],
                        "admitted": sorted(adm),
                        "status": r2.get("status"),
                        "kernel": r2.get("kernel"),
                    }
                )
                break
        rec.stages["7_aha"] = self.aha[-1] if rec.closed and self.aha else None
        rec.seconds = round(time.time() - t0, 2)
        return rec

    def run(self, queue: list[ONF], masked: set[str] | None = None) -> dict[str, Any]:
        masked = set(masked or set())
        queue = sorted(queue, key=lambda o: o.distance)
        for onf in queue[: self.budget]:
            rec = self.cycle(onf, masked)
            self.log.append(rec)
            masked -= rec.admitted
        return self.report()

    def report(self) -> dict[str, Any]:
        n = len(self.log)
        closed = [r for r in self.log if r.closed]
        events = rising_sea_events(self.aha)
        return {
            "cycles": n,
            "closed": len(closed),
            "sea_level": round(len(closed) / n, 3) if n else 0.0,
            "aha": self.aha,
            "rising_sea_events": events,
            "residuals": [
                {
                    "world": r.onf.world,
                    "missing": r.onf.missing,
                    "triage": r.stages.get("4_triage"),
                    "fields": r.onf.fields,
                }
                for r in self.log
                if not r.closed
            ],
        }


def rising_sea_events(aha: list[dict[str, Any]]) -> list[dict[str, Any]]:
    by_adm: dict[tuple[str, ...], list[dict[str, Any]]] = {}
    for a in aha:
        by_adm.setdefault(tuple(a["admitted"]), []).append(a)
    out = []
    for adm, xs in by_adm.items():
        worlds = {x["obstruction"].split("/")[0] for x in xs}
        if len(worlds) >= 3:
            out.append({"admitted": list(adm), "removed": len(xs), "world_types": sorted(worlds)})
    return out


def replay(rounds: list[dict[str, Any]]) -> dict[str, Any]:
    """History replay: each round records the world types it closed and the template of its mechanism. A rising-sea
    event is a round whose single new mechanism closes ≥ 3 world types."""
    level, series, events = 0, [], []
    for r in rounds:
        level += len(r["closed"])
        series.append({"round": r["round"], "level": level})
        if len(r["closed"]) >= 3:
            events.append({"round": r["round"], "mechanism": r["mechanism"], "closed": r["closed"]})
    return {"series": series, "events": events}


__all__ = ["CycleRecord", "ONF", "Operator", "Profile", "Tide", "replay", "rising_sea_events"]
