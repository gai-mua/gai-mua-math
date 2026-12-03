"""Best-first step search (M3.5-3; ring R3 orchestration, the step mode of the local attack engine).

A node is a tactic prefix and the goals Lean reported after it (`tactic.step`, ring R2). Expanding a node asks the
proposer for candidate tactics on its goals and runs them through `tactic.step` — all candidates of one expansion at
once, on a pool of kernel processes; a tactic that fails leaves its error as a diagnostic of the attempt, a tactic
that runs gives a child node, and a tactic that leaves no goal gives a candidate proof. A candidate counts only when
the kernel's `check` accepts the assembled proof; the search itself decides nothing. The frontier is ordered by the
cumulative score of the prefix (the proposer's log-probabilities, plus a small penalty per remaining goal); states
already seen are not expanded twice. The budget is fixed at the start: expansions, kernel calls and wall time.
"""

from __future__ import annotations

import heapq
import itertools
import re
import time
from collections.abc import Callable, Iterator
from dataclasses import dataclass, field
from typing import Any, cast

from gaimua.proposers.protocol import ProposalRecord, ProposalRequest, Tactic, sha256_text
from gaimua.trace import implements

StepManyFn = Callable[[str, list[list[str]]], list[dict[str, Any]]]
CheckFn = Callable[[str, str], dict[str, Any]]
ResolveFn = Callable[[list[str]], dict[str, list[str]]]
# Lean names the missing identifier between backquotes, or between typographic quotes in older messages
UNKNOWN = re.compile("[Uu]nknown (?:identifier|constant) [`'\u2018]([^`'\u2019\\s]+)[`'\u2019]")


@dataclass(frozen=True, slots=True)
class Budget:
    """The budget of one search, fixed at its start."""

    expansions: int = 64
    kernel_calls: int = 400
    seconds: float = 300.0
    width: int = 8


@dataclass(slots=True)
class Attempt:
    """The record of one search: what was proposed, what Lean said, and how it ended."""

    statement: str
    outcome: str = "Unknown"
    proof: str = ""
    expansions: int = 0
    kernel_calls: int = 0
    repairs: int = 0
    seconds: float = 0.0
    proposals: list[ProposalRecord] = field(default_factory=list[ProposalRecord])
    diagnostics: list[dict[str, Any]] = field(default_factory=list[dict[str, Any]])
    check: dict[str, Any] = field(default_factory=dict[str, Any])


def assemble(prefix: list[str]) -> str:
    """The tactic block of a prefix, as the proof of `check`."""
    body = "\n".join("  " + line for t in prefix for line in t.split("\n"))
    return "by\n" + body


@dataclass(frozen=True, slots=True)
class Engine:
    """The three calls a search makes.

    `propose` is untrusted, `step_many` is ring R2 (many prefixes at once), `check` is the kernel; `resolve`
    (ring R2, optional) suggests current names for names the library does not have.
    """

    propose: Callable[[ProposalRequest], ProposalRecord]
    step_many: StepManyFn
    check: CheckFn
    resolve: ResolveFn | None = None


def _goals(v: dict[str, Any]) -> tuple[str, ...]:
    gs = v.get("goals")
    return tuple(str(g) for g in cast(list[Any], gs)) if isinstance(gs, list) else ()


def _kind(r: dict[str, Any]) -> tuple[str, dict[str, Any]]:
    v = cast(dict[str, Any], r.get("value") or {})
    return (str(v.get("step")) if r.get("tag") == "Success" else str(r.get("tag"))), v


Node = tuple[float, int, list[str], tuple[str, ...]]


def _rename(tactic: str, old: str, new: str) -> str:
    """Replace every whole occurrence of the identifier `old` in `tactic` by `new`."""
    return re.sub(rf"(?<![\w.']){re.escape(old)}(?![\w'])", new, tactic)


def _unknown_names(v: dict[str, Any]) -> list[str]:
    text = " ".join(str(e) for e in cast(list[Any], v.get("errors") or []))
    return list(dict.fromkeys(UNKNOWN.findall(text)))


def _repairs(tactic: str, names: list[str], cands: dict[str, list[str]], width: int = 3) -> list[str]:
    """The tactic with each unknown name replaced by its resolved candidates (at most `width` variants)."""
    variants = [tactic]
    for n in names:
        variants = [_rename(t, n, c) for t in variants for c in (cands.get(n) or [])[:width]][:width]
    return [t for t in variants if t != tactic]


@dataclass(slots=True)
class _Run:
    """The state of one search: its budget, its record and its frontier."""

    statement: str
    engine: Engine
    budget: Budget
    att: Attempt
    t0: float
    goal_penalty: float
    frontier: list[Node] = field(default_factory=list[Node])
    tie: Iterator[int] = field(default_factory=itertools.count)
    proved: bool = False

    def spent(self) -> bool:
        b = self.budget
        return self.att.kernel_calls >= b.kernel_calls or time.monotonic() - self.t0 > b.seconds

    def push(self, cost: float, tactics: list[str], goals: tuple[str, ...]) -> None:
        heapq.heappush(self.frontier, (cost + self.goal_penalty * len(goals), next(self.tie), tactics, goals))

    def closed(self, tactics: list[str], v: dict[str, Any]) -> bool:
        """A prefix that left no goal: write a search tactic as what it found, then ask the kernel."""
        tips = [str(s) for s in cast(list[Any], v.get("suggestions") or [])]
        attempts = [[*tactics[:-1], tips[0]], tactics] if tips and "?" in tactics[-1] else [tactics]
        for tacs in attempts:
            proof = assemble(tacs)
            verdict = self.engine.check(self.statement, proof)
            self.att.kernel_calls += 1
            if verdict.get("tag") == "Success":
                self.att.outcome, self.att.proof, self.att.check = "Success", proof, verdict
                self.proved = True
                return True
            self.att.diagnostics.append({"prefix": tacs, "kernel_refused": verdict})
        return False

    def expand(self, cost: float, prefix: list[str], tacs: list[Tactic]) -> list[tuple[Tactic, list[str]]]:
        """Run the candidates on `prefix`; return those that failed on unknown names, with the names."""
        tacs = tacs[: max(0, self.budget.kernel_calls - self.att.kernel_calls)]
        results = self.engine.step_many(self.statement, [[*prefix, c.tactic] for c in tacs])
        self.att.kernel_calls += len(tacs)
        broken: list[tuple[Tactic, list[str]]] = []
        for cand, r in zip(tacs, results, strict=True):
            tactics = [*prefix, cand.tactic]
            k, v = _kind(r)
            if k == "NoGoals":
                if self.closed(tactics, v):
                    return []
            elif k == "Goals":
                self.push(cost - cand.score, tactics, _goals(v))
            else:
                self.att.diagnostics.append({"prefix": tactics, "result": {"step": k, **v}})
                names = _unknown_names(v)
                if names:
                    broken.append((cand, names))
        return broken

    def expand_and_repair(self, cost: float, prefix: list[str], tacs: list[Tactic]) -> None:
        """Expand, then repair once the candidates that failed on names the library does not have."""
        broken = self.expand(cost, prefix, tacs)
        if self.proved or not broken or self.engine.resolve is None or self.spent():
            return
        cands = self.engine.resolve(list(dict.fromkeys(n for _, ns in broken for n in ns)))
        fixed = [Tactic(t, c.score - 0.25) for c, ns in broken for t in _repairs(c.tactic, ns, cands)]
        if fixed:
            self.att.repairs += len(fixed)
            self.expand(cost, prefix, fixed)


@implements("GM-FML-003", "GM-PRP-004")
def search(
    statement: str, engine: Engine, budget: Budget, start: tuple[str, ...] = (), goal_penalty: float = 0.5
) -> Attempt:
    """Search for a proof of `statement` within `budget`; the outcome is Success only on the kernel's acceptance.

    `start` is a prefix run before the search (the `intro` of the statement's binders), so the proposer reads the
    hypotheses as a tactic state. A tactic that fails on a name the library does not have is repaired once with the
    names `engine.resolve` suggests; a search tactic that closes the goal is written as what it found.
    """
    att = Attempt(statement)
    t0 = time.monotonic()
    kind, value = _kind(engine.step_many(statement, [list(start) or ["skip"]])[0])
    att.kernel_calls += 1
    if kind != "Goals":
        att.outcome = "Rejection"
        att.diagnostics.append({"prefix": list(start), "result": {"step": kind, **value}})
        att.seconds = time.monotonic() - t0
        return att
    task = sha256_text(statement)
    run = _Run(statement, engine, budget, att, t0, goal_penalty)
    run.push(0.0, list(start), _goals(value))
    seen: set[tuple[str, ...]] = set()
    att.outcome = "Unknown"
    while run.frontier and not run.proved:
        if att.expansions >= budget.expansions or run.spent():
            att.outcome = "Timeout"
            break
        cost, _, prefix, goals = heapq.heappop(run.frontier)
        if goals in seen:
            continue
        seen.add(goals)
        att.expansions += 1
        rec = engine.propose(ProposalRequest(task, statement, goals, tuple(prefix), n=budget.width))
        att.proposals.append(rec)
        run.expand_and_repair(
            cost - goal_penalty * len(goals), prefix, [c for c in rec.candidates if isinstance(c, Tactic)]
        )
    att.seconds = time.monotonic() - t0
    return att
