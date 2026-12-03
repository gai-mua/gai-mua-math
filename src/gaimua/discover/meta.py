"""The meta-reasoning layer (plan v17, D78): reflection M1, meta-learning M2, creation M3. Engine-general.

The layer is the Rising-Sea Loop applied to the engine itself. Its obstructions are the engine's own failures, read
from **atom-call records**: `{"atom", "inputs": {feature: value}, "outcome", "error", "seconds"}` (kernel calls,
tactic steps, channel runs, strategist steps), and from strategist results.

**M1 — reflection** (`reflect`):
* error templates — the error texts of failures are abstracted (identifiers in backquotes become `<X>`), grouped, and
  their slot values collected;
* contrastive causes — an input feature value present in ≥ 90 % of the failures of an atom and in ≤ 10 % of its
  successes (list-valued inputs are split into their items);
* latency causes — an item whose presence multiplies the median time of the atom by ≥ 3;
* termination audits — strategist runs that stopped with untried applicable atoms on residual leaves;
* each finding is a **meta-obstacle** with repair hypotheses from the repair operators `REPAIRS` (drop the item,
  qualify the item by a known namespace, introduce the binders of an inlined statement, flip a boolean policy
  parameter, scale a numeric one). `verify(obstacle, rerun)` tests a repair by an intervention: the affected calls are
  rerun with the repair and the outcome is compared.

**M2 — meta-learning** (`fit`): random search over a parameter box with a training set of obstructions and a held-out
set; a candidate replaces the incumbent only when it is better on the held-out set. The objective is supplied by the
caller (for the strategist: entropy reduction per atom call).

**M3 — creation** (`synthesize`): typed program synthesis over atoms. An atom has input types, an output type, an
executor and a bridge. Given a goal type and available inputs, breadth-first search over compositions
returns programs (depth ≤ 8); each program is **grounded by an experiment** (it must agree with the decided values on the decided
members) before it can become a channel. `compress_tactics` learns macro tactics from successful proofs
(library learning); `replace_seed` compares a seed with generated alternatives on the same masked test.

Nothing here decides mathematics: verdicts are the kernel's and the knowledge layer's.
"""

from __future__ import annotations

import random
import re
import statistics
from collections.abc import Callable
from dataclasses import dataclass, field
from typing import Any

from gaimua.trace import implements

REPAIRS = ("drop-item", "qualify-item", "intro-binders", "flip-param", "scale-param")
TEMPLATE = re.compile(r"[`'‘]([^`'’\s]+)[`'’]")


# ---------------------------------------------------------------- M1 reflection


def template(err: str) -> tuple[str, list[str]]:
    slots = TEMPLATE.findall(err or "")
    t = TEMPLATE.sub("<X>", (err or "").split("\n")[0])
    t = re.sub(r"\d+", "<n>", t)
    return t[:160], slots


def _items(inputs: dict[str, Any]) -> list[tuple[str, str]]:
    out = []
    for k, v in inputs.items():
        if isinstance(v, (list, tuple, set)):
            out += [(k, str(x)) for x in v]
        else:
            out.append((k, str(v)))
    return out


@dataclass
class MetaObstacle:
    kind: str
    atom: str
    finding: dict[str, Any]
    repairs: list[dict[str, Any]] = field(default_factory=list[dict[str, Any]])
    verified: dict[str, Any] | None = None


@implements("GM-MAT-007")
def reflect(
    records: list[dict[str, Any]],
    runs: list[dict[str, Any]] | None = None,
    known_namespaces: list[str] | None = None,
    policy: dict[str, Any] | None = None,
) -> list[MetaObstacle]:
    obs: list[MetaObstacle] = []
    by_atom: dict[str, list[dict[str, Any]]] = {}
    for r in records:
        by_atom.setdefault(r["atom"], []).append(r)
    for atom, rs in by_atom.items():
        fails = [r for r in rs if r["outcome"] != "Success"]
        oks = [r for r in rs if r["outcome"] == "Success"]
        if fails:
            groups: dict[str, list[list[str]]] = {}
            for r in fails:
                t, slots = template(r.get("error", ""))
                groups.setdefault(t, []).append(slots)
            for t, slot_lists in sorted(groups.items(), key=lambda kv: -len(kv[1])):
                if len(slot_lists) < max(2, len(fails) // 10):
                    continue
                vals = sorted({x for s in slot_lists for x in s})
                ob = MetaObstacle(
                    "error-template", atom, {"template": t, "count": len(slot_lists), "slot_values": vals[:20]}
                )
                for v in vals[:10]:  # every repair operator is offered; the interventions decide
                    quals = [n for n in (known_namespaces or []) if n.endswith("." + v)]
                    if quals:
                        ob.repairs.append({"op": "qualify-item", "item": v, "to": quals[0]})
                    ob.repairs.append({"op": "drop-item", "item": v})
                    ob.repairs.append({"op": "intro-binders", "item": v})
                obs.append(ob)
            for key, val in sorted({kv for r in fails for kv in _items(r.get("inputs", {}))}):
                pf = sum(1 for r in fails if (key, val) in _items(r.get("inputs", {}))) / len(fails)
                ps = (sum(1 for r in oks if (key, val) in _items(r.get("inputs", {}))) / len(oks)) if oks else 0.0
                if pf >= 0.9 and ps <= 0.1 and len(fails) >= 2:
                    obs.append(
                        MetaObstacle(
                            "contrastive-cause",
                            atom,
                            {"feature": key, "value": val, "fail_rate_with": pf, "success_rate_with": ps},
                            [{"op": "drop-item", "feature": key, "item": val}],
                        )
                    )
        timed = [r for r in rs if r.get("seconds") is not None]
        if len(timed) >= 4:
            items = sorted({kv for r in timed for kv in _items(r.get("inputs", {}))})
            for key, val in items:
                w = [r["seconds"] for r in timed if (key, val) in _items(r.get("inputs", {}))]
                wo = [r["seconds"] for r in timed if (key, val) not in _items(r.get("inputs", {}))]
                if len(w) >= 2 and len(wo) >= 2:
                    mw, mo = statistics.median(w), statistics.median(wo)
                    if mo > 0 and mw / mo >= 3:
                        obs.append(
                            MetaObstacle(
                                "latency-cause",
                                atom,
                                {
                                    "feature": key,
                                    "value": val,
                                    "median_with": round(mw, 3),
                                    "median_without": round(mo, 3),
                                    "ratio": round(mw / mo, 1),
                                },
                                [{"op": "drop-item", "feature": key, "item": val}],
                            )
                        )
    for run in runs or []:
        if run.get("residual_with_untried_atoms"):
            ob = MetaObstacle(
                "termination-audit",
                "strategist",
                {
                    "identity": run.get("identity"),
                    "stop": run.get("stop"),
                    "residual_with_untried_atoms": run["residual_with_untried_atoms"][:5],
                },
            )
            for k, v in (policy or {}).items():
                if isinstance(v, bool):
                    ob.repairs.append({"op": "flip-param", "param": k, "to": not v})
                elif isinstance(v, (int, float)) and not isinstance(v, bool):
                    ob.repairs.append({"op": "scale-param", "param": k, "to": v * 2})
            obs.append(ob)
    return _merge_audits(obs)


def _merge_audits(obs: list[MetaObstacle]) -> list[MetaObstacle]:
    audits = [o for o in obs if o.kind == "termination-audit"]
    rest = [o for o in obs if o.kind != "termination-audit"]
    if audits:
        m = MetaObstacle(
            "termination-audit",
            "strategist",
            {"runs": len(audits), "examples": [a.finding for a in audits[:3]]},
            audits[0].repairs,
        )
        rest.append(m)
    return rest


def verify(
    ob: MetaObstacle, rerun: Callable[[dict[str, Any]], dict[str, Any]], baseline: dict[str, Any]
) -> MetaObstacle:
    """Interventions: each repair is applied by `rerun(repair)`, which returns a score dict with `score` (higher is
    better); the best repair that beats the baseline is kept."""
    results = []
    for rp in ob.repairs:
        try:
            r = rerun(rp)
        except Exception as ex:
            r = {"score": float("-inf"), "error": repr(ex)[:200]}
        results.append({"repair": rp, **r})
    best = max(results, key=lambda x: x["score"], default=None)
    ok = best is not None and best["score"] > baseline["score"]
    ob.verified = {
        "baseline": baseline,
        "tested": len(results),
        "best": best if ok else None,
        "results": results[:12],
        "confirmed": ok,
    }
    return ob


# ---------------------------------------------------------------- M2 meta-learning


def fit(
    box: dict[str, tuple[Any, ...]],
    objective: Callable[[dict[str, Any], str], float],
    incumbent: dict[str, Any],
    trials: int = 24,
    seed: int = 17,
) -> dict[str, Any]:
    """Random search in `box` (each key: a tuple of allowed values). `objective(params, split)` with split 'train' or
    'held_out'. A candidate replaces the incumbent only if it is better on the training set and not worse on the
    held-out set."""
    rng = random.Random(seed)
    inc = dict(incumbent)
    base_tr, base_ho = objective(inc, "train"), objective(inc, "held_out")
    hist = [{"params": dict(inc), "train": base_tr, "held_out": base_ho, "role": "incumbent"}]
    best, best_tr, best_ho = dict(inc), base_tr, base_ho
    for _ in range(trials):
        cand = {k: rng.choice(v) for k, v in box.items()}
        cand = {**inc, **cand}
        tr = objective(cand, "train")
        hist.append({"params": cand, "train": tr})
        if tr > best_tr:
            ho = objective(cand, "held_out")
            hist[-1]["held_out"] = ho
            if ho >= best_ho:
                best, best_tr, best_ho = cand, tr, ho
    return {
        "incumbent": inc,
        "incumbent_score": {"train": base_tr, "held_out": base_ho},
        "best": best,
        "best_score": {"train": best_tr, "held_out": best_ho},
        "improved": best != inc,
        "history": hist,
    }


# ---------------------------------------------------------------- M3 creation


@dataclass
class Atom:
    id: str
    inputs: tuple[str, ...]
    output: str
    run: Callable[..., Any]
    bridge: str = ""
    status: str = "E"


def synthesize(atoms: list[Atom], available: dict[str, Any], goal: str, max_depth: int = 8) -> list[dict[str, Any]]:
    """Breadth-first composition of atoms from the available typed values to the goal type. Returns the programs
    (lists of atom ids in execution order) that reach the goal, shortest first."""
    progs: list[dict[str, Any]] = []
    frontier: list[tuple[frozenset[str], list[str]]] = [(frozenset(available), [])]
    seen = {frozenset(available)}
    for _ in range(max_depth):
        nxt = []
        for have, prog in frontier:
            for a in atoms:
                if a.output in have or not all(t in have for t in a.inputs):
                    continue
                h2 = have | {a.output}
                p2 = prog + [a.id]
                if a.output == goal:
                    progs.append({"program": p2, "depth": len(p2)})
                    continue
                if h2 not in seen:
                    seen.add(h2)
                    nxt.append((h2, p2))
        frontier = nxt
        if progs:
            break
    return progs


def execute(program: list[str], atoms: list[Atom], available: dict[str, Any]) -> dict[str, Any]:
    by = {a.id: a for a in atoms}
    vals = dict(available)
    for aid in program:
        a = by[aid]
        vals[a.output] = a.run(*[vals[t] for t in a.inputs])
    return vals


def compress_tactics(proofs: list[str], min_support: int = 3, max_len: int = 3) -> list[dict[str, Any]]:
    """Tactic macros: recurring sequences of top-level tactic heads (names abstracted to their head word) across
    successful proofs; each macro is returned with an instance that occurred."""
    seqs = []
    for pf in proofs:
        lines = [ln.strip() for ln in pf.split("\n") if ln.strip() and not ln.strip().startswith(("--", "·"))]
        seqs.append([ln for ln in lines if not ln.startswith(("by", "have", "calc", "_"))])
    count: dict[tuple[str, ...], list[tuple[str, ...]]] = {}
    for sq in seqs:
        heads = [ln.split()[0] for ln in sq]
        seen = set()
        for n in range(2, max_len + 1):
            for i in range(len(sq) - n + 1):
                key = tuple(heads[i : i + n])
                if key in seen:
                    continue
                seen.add(key)
                count.setdefault(key, []).append(tuple(sq[i : i + n]))
    out = [
        {"heads": list(k), "support": len(v), "instance": list(v[0])}
        for k, v in count.items()
        if len(v) >= min_support and len(set(k)) > 1
    ]
    out.sort(key=lambda m: -m["support"] * len(m["heads"]))
    return out[:20]


def replace_seed(seed_value: Any, alternatives: list[Any], test: Callable[[Any], float]) -> dict[str, Any]:
    base = test(seed_value)
    scored = [{"alternative": a, "score": test(a)} for a in alternatives]
    best = max(scored, key=lambda x: x["score"], default=None)
    return {
        "seed_score": base,
        "alternatives": scored,
        "replaced": bool(best and best["score"] >= base),
        "winner": best["alternative"] if best and best["score"] >= base else seed_value,
    }


__all__ = [
    "Atom",
    "MetaObstacle",
    "REPAIRS",
    "compress_tactics",
    "execute",
    "fit",
    "reflect",
    "replace_seed",
    "synthesize",
    "template",
    "verify",
]
