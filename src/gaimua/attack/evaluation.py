"""The evaluation of the proposer tiers (M3.5-6; GM-PRP-008, `[GM-RSJ-012]`, `[GM-RSJ-014]`).

A run is one configuration (a tier and its options) on one frozen probe set under one declared budget. A comparison
reports every tier separately — pure-symbolic, local-model, hosted-model — and never combines rows of different
tiers (`F-PRP-TIER-MIXED`). Every aggregate publishes the count of each outcome constructor with its denominator, so
a timeout, a rejection or an unknown never inherits another outcome's label (`[GM-RSJ-014]`). A comparison across
tiers is made under at least two declared budgets, with the checker calls, the search nodes (expansions) and the
bytes of model output (tokens) of every run (`[GM-RSJ-012]`); a single budget is reported as such and not compared.
A tier that was not run is reported as not run.
"""

from __future__ import annotations

from collections import Counter
from dataclasses import dataclass, field
from typing import Any, Literal

from gaimua.trace import implements

Tier = Literal["pure-symbolic", "local-model", "hosted-model"]
TIERS: tuple[Tier, ...] = ("pure-symbolic", "local-model", "hosted-model")
OUTCOMES = ("Success", "Timeout", "Unknown", "Rejection", "InternalFailure")


class TierMixedError(ValueError):
    """Rows of different tiers offered as one run."""

    def __init__(self, detail: str) -> None:
        super().__init__(f"F-PRP-TIER-MIXED: {detail}")
        self.code = "F-PRP-TIER-MIXED"


@dataclass(frozen=True, slots=True)
class Budget:
    """The declared budget of a run."""

    expansions: int
    kernel_calls: int
    seconds: float
    width: int

    def label(self) -> str:
        """A short name of the budget."""
        return f"{self.expansions} exp / {self.kernel_calls} calls / {self.seconds:g} s / width {self.width}"


@dataclass(slots=True)
class Run:
    """One configuration on one probe set under one budget."""

    tier: Tier
    config: str
    probe_set: str
    budget: Budget
    rows: list[dict[str, Any]] = field(default_factory=list[dict[str, Any]])

    def counts(self) -> dict[str, int]:
        """The count of every outcome constructor; unknown labels are counted under their own name."""
        c = Counter(str(r.get("outcome")) for r in self.rows)
        return {**{o: c.get(o, 0) for o in OUTCOMES}, **{k: v for k, v in c.items() if k not in OUTCOMES}}

    def totals(self) -> dict[str, float]:
        """Checker calls, search nodes, model tokens and wall seconds of the run."""
        return {
            "kernel_calls": float(sum(int(r.get("kernel_calls", 0)) for r in self.rows)),
            "expansions": float(sum(int(r.get("expansions", 0)) for r in self.rows)),
            "completion_tokens": float(sum(int(r.get("completion_tokens", 0)) for r in self.rows)),
            "seconds": float(sum(float(r.get("seconds", 0.0)) for r in self.rows)),
        }

    def by_bucket(self) -> dict[str, tuple[int, int]]:
        """Solved and total per bucket of the probe set."""
        out: dict[str, tuple[int, int]] = {}
        for r in self.rows:
            b = str(r.get("bucket"))
            s, n = out.get(b, (0, 0))
            out[b] = (s + (r.get("outcome") == "Success"), n + 1)
        return out


@implements("GM-PRP-008")
def make_run(tier: Tier, config: str, probe_set: str, budget: Budget, rows: list[dict[str, Any]]) -> Run:
    """A run of one tier; a row that names another tier is refused."""
    if tier not in TIERS:
        raise TierMixedError(f"{tier!r} is not a tier")
    for r in rows:
        t = r.get("tier", tier)
        if t != tier:
            raise TierMixedError(f"row {r.get('id')} is of tier {t}, the run is of tier {tier}")
    return Run(tier, config, probe_set, budget, list(rows))


@implements("GM-RSJ-012", "GM-RSJ-014", "GM-PRP-008")
def render(runs: list[Run]) -> str:
    """The comparison as Markdown: one table per probe set, a row per run, the tiers never merged."""
    out: list[str] = []
    for ps in sorted({r.probe_set for r in runs}):
        group = [r for r in runs if r.probe_set == ps]
        budgets = {r.budget for r in group}
        out += [f"### Probe set `{ps[:16]}…`", ""]
        if len(budgets) < 2:
            out += ["One declared budget only: the rows below are reported, not compared.", ""]
        out += [
            "| Tier | Configuration | Budget | Success | Timeout | Unknown | Rejection | Other | Denominator | "
            "Kernel calls | Nodes | Model tokens | Seconds |",
            "|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
        ]
        for tier in TIERS:
            rows = [r for r in group if r.tier == tier]
            if not rows:
                out.append(f"| {tier} | not run | — | — | — | — | — | — | — | — | — | — | — |")
                continue
            for r in sorted(rows, key=lambda x: (x.config, x.budget.label())):
                c, t = r.counts(), r.totals()
                other = sum(v for k, v in c.items() if k not in ("Success", "Timeout", "Unknown", "Rejection"))
                out.append(
                    f"| {tier} | {r.config} | {r.budget.label()} | {c['Success']} | {c['Timeout']} | {c['Unknown']} | "
                    f"{c['Rejection']} | {other} | {len(r.rows)} | {int(t['kernel_calls'])} | {int(t['expansions'])} "
                    f"| {int(t['completion_tokens'])} | {t['seconds']:.0f} |"
                )
        out.append("")
    return "\n".join(out)
