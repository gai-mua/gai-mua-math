"""The tower as a pipeline on residue tasks: L0 builds the site, L6 decomposes, L4 glues (M4-2; M4-PLAN §1.1).

A task `∀ n : ℤ, P n` whose statement mentions residues modulo `N` is run through the layers of the tower, each of
whose outputs is a judgment of ring R1 recorded in the run:

* **L0, the site** — the chain of moduli `1 | p₁ | p₁p₂ | … | N` (the prime factors of `N` in increasing order) gives
  the residue site (`GaiMua.Discover.residueSite`), checked by ALG-019 in the kernel (`judge forcing_status`);
* **the local attack** — every stage `(m, r)` is a local task `∀ n : ℤ, n % m = r → P n`, its goal frozen by digest
  (`LocalTask`), proved or not by the engine's own local attack (`gaimua.attack.search`);
* **L6, forcing** — the stages with kernel receipts are the atom-level test of `P`; the kernel computes their support
  sieve and says whether the top is forced (`topForced_iff`, `forces_iff_mem`). When it is not, the reply is a
  certified forcing failure, the gate authorizes `decomposeBySupport` (`gaimua.discover.trigger.Gate`), and the
  decomposition is read off the support: the stages that failed and are outside the support are refined into their
  children at the next level, and only those children are attacked. No cover is chosen by hand;
* **L4, gluing** — once the top is forced, the proof is assembled from the receipts along the covers that the support
  used, each cover being a local task of its own (`n % m = r → n % m' = r ∨ …`), and the kernel's `check` of the
  global statement decides.

A stage of the finest level that fails is a forcing failure the decomposition cannot remove on this site; the run
ends with it, certified, in the record.

**Topos-MoE** (Chapter 35). A local task is routed to the experts in their declared order — the symbolic portfolio,
the premise index, the local model — and the first kernel receipt wins; the receipt records its expert, so the run
says which component proved what (D50: the local experts give local receipts; the decomposition is L6's).
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass, field
from typing import Any, cast

from gaimua.attack.demos import EngineFor, attack, indent
from gaimua.attack.obstruction import CertifiedObstruction, ObstructionLedger, certify
from gaimua.attack.search import Attempt, Budget
from gaimua.attack.tasks import LocalTask
from gaimua.discover.trigger import Gate
from gaimua.proposers.protocol import sha256_text
from gaimua.trace import implements

Call = Callable[[str, dict[str, Any]], dict[str, Any]]
CheckFn = Callable[[str, str], dict[str, Any]]
Stage = tuple[int, int]
TOP: Stage = (1, 0)


def chain_of(n: int) -> list[int]:
    """`1 | p₁ | p₁p₂ | … | N`, the prime factors in increasing order."""
    out, m, k, p = [1], 1, n, 2
    while k > 1:
        while k % p == 0:
            m *= p
            out.append(m)
            k //= p
        p += 1
    return out


@dataclass(frozen=True, slots=True)
class ResidueTask:
    """`∀ n : ℤ, P n`, with the modulus `N` its residues are taken at."""

    body: str
    modulus: int
    world: str = "Z"

    @property
    def statement(self) -> str:
        """The global statement."""
        return f"∀ n : ℤ, {self.body}"

    def local(self, s: Stage, budget: Budget) -> LocalTask:
        """The local task of a stage."""
        if s == TOP:
            return LocalTask(self.world, "top", self.statement, intro=("intro n",), budget=budget, source="L0 top")
        m, r = s
        return LocalTask(
            self.world,
            f"n ≡ {r} (mod {m})",
            f"∀ n : ℤ, n % {m} = {r} → {self.body}",
            intro=("intro n h",),
            budget=budget,
            source=f"L6 stage {m}:{r}",
        )


def children(s: Stage, chain: list[int]) -> list[Stage]:
    """The stages one level finer below `s` (none at the finest level)."""
    m, r = s
    i = chain.index(m)
    if i + 1 >= len(chain):
        return []
    m2 = chain[i + 1]
    return [(m2, r + k * m) for k in range(m2 // m)]


def cover_task(s: Stage, chain: list[int], budget: Budget, world: str = "Z") -> LocalTask:
    """The cover of a stage by its children, as a local task."""
    kids = children(s, chain)
    cases = " ∨ ".join(f"n % {m2} = {r2}" for m2, r2 in kids)
    if s == TOP:
        return LocalTask(world, "cover of the top", f"∀ n : ℤ, {cases}", intro=("intro n",), budget=budget)
    m, r = s
    return LocalTask(
        world, f"cover of {m}:{r}", f"∀ n : ℤ, n % {m} = {r} → {cases}", intro=("intro n h",), budget=budget
    )


@dataclass(slots=True)
class TowerRun:
    """The record of one run: every layer's step, with its judgment."""

    task: str
    chain: list[int]
    steps: list[dict[str, Any]] = field(default_factory=list[dict[str, Any]])
    outcome: str = "Unknown"
    proof: str = ""
    receipts: dict[Stage, str] = field(default_factory=dict[Stage, str])
    covers: dict[Stage, str] = field(default_factory=dict[Stage, str])

    def add(self, layer: str, step: str, **data: Any) -> None:
        """Record one step of one layer."""
        self.steps.append({"layer": layer, "step": step, **data})


def _name(s: Stage) -> str:
    return f"L_{s[0]}_{s[1]}"


def glue(task: ResidueTask, run: TowerRun) -> str:
    """The proof of the global statement from the receipts along the covers (L4)."""
    lines = ["by"]
    order = sorted(run.receipts.keys() | run.covers.keys(), key=lambda s: (-s[0], s[1]))
    for s in order:
        if s == TOP:
            continue
        m, r = s
        stmt = f"∀ n : ℤ, n % {m} = {r} → {task.body}"
        if s in run.receipts:
            lines.append(f"  have {_name(s)} : {stmt} := {indent(run.receipts[s], 4)}")
            continue
        kids = children(s, run.chain)
        cases = " ∨ ".join(f"n % {m2} = {r2}" for m2, r2 in kids)
        lines.append(f"  have C_{m}_{r} : ∀ n : ℤ, n % {m} = {r} → {cases} := {indent(run.covers[s], 4)}")
        lines += [
            f"  have {_name(s)} : {stmt} := by",
            "    intro n h",
            f"    rcases C_{m}_{r} n h with {' | '.join(['h'] * len(kids))}",
            "    exacts [" + ", ".join(f"{_name(k)} n h" for k in kids) + "]",
        ]
    if TOP in run.receipts:
        return run.receipts[TOP]
    kids = children(TOP, run.chain)
    cases = " ∨ ".join(f"n % {m2} = {r2}" for m2, r2 in kids)
    lines.append(f"  have C_top : ∀ n : ℤ, {cases} := {indent(run.covers[TOP], 4)}")
    lines += [
        "  intro n",
        f"  rcases C_top n with {' | '.join(['h'] * len(kids))}",
        "  exacts [" + ", ".join(f"{_name(k)} n h" for k in kids) + "]",
    ]
    return "\n".join(lines)


@dataclass(frozen=True, slots=True)
class Tools:
    """What the pipeline calls: the kernel, the engine of a local task, and the kernel's `check`.

    `experts`, when given, are the Topos-MoE experts in their routing order, each with its budget; otherwise the one
    engine is used with the run's budget.
    """

    call: Call
    engine_for: EngineFor
    check: CheckFn
    ledger: ObstructionLedger
    experts: tuple[tuple[str, EngineFor, Budget], ...] = ()


def routed(task: LocalTask, tools: Tools) -> tuple[Attempt, str]:
    """Route a local task through the experts; the first kernel receipt wins."""
    if not tools.experts:
        return attack(task, tools.engine_for), "engine"
    att: Attempt | None = None
    name = ""
    for expert, ef, b in tools.experts:
        name = expert
        att = attack(LocalTask(task.world, task.context, task.statement, task.opens, task.intro, b, task.source), ef)
        if att.outcome == "Success":
            break
    if att is None:
        raise ValueError("Topos-MoE routing needs at least one expert")
    return att, name


@implements("GM-TGD-006")
def run_residue(task: ResidueTask, tools: Tools, budget: Budget, max_rounds: int = 8) -> TowerRun:
    """L0 → local attack → L6 forcing and decomposition → L4 gluing.

    The run ends when the kernel accepts the glued proof or a stage of the finest level fails.
    """
    chain = chain_of(task.modulus)
    run = TowerRun(task.statement, chain)
    gate = Gate(tools.call)
    failed: set[Stage] = set()
    pending: list[Stage] = [TOP]
    for _ in range(max_rounds):
        for s in pending:
            lt = task.local(s, budget)
            att, expert = routed(lt, tools)
            run.add(
                "local-attack",
                "attack",
                stage=list(s),
                expert=expert,
                goal_sha256=lt.goal_sha256,
                outcome=att.outcome,
                proof=att.proof,
                expansions=att.expansions,
                kernel_calls=att.kernel_calls,
                seconds=round(att.seconds, 2),
            )
            if att.outcome == "Success":
                run.receipts[s] = att.proof
            else:
                failed.add(s)
        if TOP in run.receipts:
            break
        req = {"judgment": "forcing_status", "chain": chain, "receipts": [list(s) for s in run.receipts]}
        rep = tools.call("judge", req)
        out = cast(dict[str, Any], rep.get("outcome") or {})
        val = cast(dict[str, Any], out.get("value") or {})
        support = {(int(a), int(b)) for a, b in cast(list[list[int]], val.get("support") or [])}
        run.add("L0+L6", "forcing", verdict=str(val.get("class") or out.get("code")), support=sorted(support))
        if val.get("class") == "forced":
            break
        ob = certify(req, rep)
        if not isinstance(ob, CertifiedObstruction):
            run.outcome = "undetermined"
            return run
        event = tools.ledger.admit(ob).event_id
        auth = gate.authorize(ob, "decomposeBySupport")
        unforced = {(int(a), int(b)) for a, b in cast(list[list[int]], val["unforced"])}
        refine = sorted(s for s in failed if s in unforced and children(s, chain) and s not in run.covers)
        stuck = sorted(s for s in failed if s in unforced and not children(s, chain))
        run.add("L6", "decompose", obstruction=event, action=auth.action, theorem=auth.theorem, refine=refine)
        if stuck or not refine:
            run.outcome = "forcing failure at the finest level" if stuck else "no stage to refine"
            run.add("L6", "stuck", stages=stuck)
            return run
        pending = []
        for s in refine:
            ct = cover_task(s, chain, budget, task.world)
            att, expert = routed(ct, tools)
            run.add(
                "local-attack",
                "cover",
                stage=list(s),
                expert=expert,
                goal_sha256=ct.goal_sha256,
                outcome=att.outcome,
                proof=att.proof,
                seconds=round(att.seconds, 2),
            )
            if att.outcome != "Success":
                run.outcome = "a cover was not proved"
                return run
            run.covers[s] = att.proof
            pending += children(s, chain)
    else:
        run.outcome = "rounds exhausted"
        return run
    run.proof = glue(task, run)
    verdict = tools.check(task.statement, run.proof)
    run.add(
        "L4",
        "glue",
        statement_sha256=sha256_text(task.statement),
        kernel=verdict.get("tag"),
        axioms=cast(dict[str, Any], verdict.get("value") or {}).get("axioms"),
    )
    run.outcome = "Success" if verdict.get("tag") == "Success" else "glue refused"
    return run
