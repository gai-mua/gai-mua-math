"""The strategist (E85, plan v16.1 Y6; R-10): the dynamic reasoning chain of RSL v3. Engine-general.

The eight steps of the Rising-Sea Loop stay as meanings; the order is no longer fixed. For one obstruction the
strategist **builds the chain while it runs**, from the shape of the wall:

* the state is a `Knowledge` (leaves, constraints, entropy) with a context;
* the candidate actions are generated from the state, never from a script:
  - `decompose(leaf)` — a domain adapter whose bridge query retrieves a mined bridge family (`moves.mine`); before
    the constraint of the decomposition is bound, an `experiment` must confirm the relation it asserts on generated
    instances (`knowledge.discover_relations`) — the bridge grounds it in Lean, the experiment tests it;
  - `acquire(leaf)` — every applicable channel not yet tried on the leaf (`channels`);
  - `lemma(leaf)` — on a residual leaf, the failure transformer (`moves.from_failure`) proposes the parameters of the
    certificate's models that determine the leaf; the new leaf is bound to the old one, and the step is classified by
    the knowledge layer (a pure re-description is a transport, ΔH = 0);
* the value of an action is its learned mean gain (ΔH_models plus a large weight on ΔH_target) per unit cost, plus
  an exploration bonus for kinds not yet tried in this run, plus the seed prior of its thinking family when seeds are
  not masked;
* **stagnation** (k actions in a row without gain) triggers the meta-operations `META` (lemma incorporation, then
  stop with a residual report); a run ends when the target is decided, the budget is spent, or no action is left;
* the trace (operation kinds with abstracted arguments) is returned for compression into macro-moves.
"""

from __future__ import annotations

import math
import time
from collections.abc import Callable
from dataclasses import dataclass, field
from typing import Any

from gaimua.discover import channels as CH
from gaimua.discover import knowledge as KN
from gaimua.discover import moves as MV

META = ("lemma", "stop")


@dataclass
class Adapter:
    """A decomposition the domain can execute, with the query that finds its bridge among mined families."""

    id: str
    acts_on: Callable[[KN.Leaf, dict[str, Any]], bool]
    query: list[str]
    run: Callable[[KN.Knowledge, dict[str, Any], str], dict[str, Any]]
    experiment: Callable[[], list[dict[str, Any]]] | None = None
    relation_type: str = ""
    family_prior: str = ""


def params(overrides: dict[str, Any] | None = None) -> dict[str, Any]:
    """Strategist parameters: the seed `strategist-params`, then the values fitted by M2 (out/m5/rsl/meta-params.json),
    then explicit overrides (an experiment of the meta layer)."""
    import json  # noqa: PLC0415
    from pathlib import Path  # noqa: PLC0415

    from gaimua.discover import seeds as SE  # noqa: PLC0415

    P = dict(SE.load("strategist-params"))
    f = Path(__file__).resolve().parents[4] / "out" / "m5" / "rsl" / "meta-params.json"
    if f.exists():
        P.update(json.loads(f.read_text("utf-8")).get("strategist", {}))
    P.update(overrides or {})
    return P


@dataclass
class Memory:
    """Learned values of action kinds, kept across obstructions of one run (and saved by the caller)."""

    stats: dict[str, dict[str, float]] = field(default_factory=dict[str, dict[str, float]])
    ucb: float = 0.5

    def value(self, kind: str) -> float:
        s = self.stats.get(kind)
        if not s or s["n"] == 0:
            return 1.0  # optimistic: untried kinds are tried
        return s["gain"] / s["n"] + self.ucb / math.sqrt(s["n"])

    def update(self, kind: str, gain: float) -> None:
        s = self.stats.setdefault(kind, {"n": 0, "gain": 0.0})
        s["n"] += 1
        s["gain"] += gain


def _gain(before: dict[str, Any], after: dict[str, Any], tw: float) -> float:
    bm, am = before["H_models"] or 0.0, after["H_models"] or 0.0
    bt, at = before["H_target"] or 0.0, after["H_target"] or 0.0
    return (bm - am) + tw * (bt - at)


def run(
    K: KN.Knowledge,
    ctx: dict[str, Any],
    adapters: list[Adapter],
    mined: dict[str, Any],
    memory: Memory,
    assume: dict[str, Any] | None = None,
    budget: int | None = None,
    patience: int | None = None,
    priors: dict[str, float] | None = None,
    P: dict[str, Any] | None = None,
    scorer: Any = None,
) -> dict[str, Any]:
    """One obstruction. `P` are the parameters (see `params`); `scorer(state_features, candidates)` is an optional
    learned ranking (the latent component of M2), which reorders the candidates and never decides."""
    P = P or params()
    budget = budget if budget is not None else int(P["budget"])
    patience = patience if patience is not None else int(P["patience"])
    memory.ucb = float(P["ucb"])
    t0 = time.time()
    tried: dict[str, set[str]] = {}
    done_decomp: set[str] = set()
    done_lemma: set[str] = set()
    trace: list[str] = []
    steps: list[dict[str, Any]] = []
    still = 0
    kinds_seen: set[str] = set()
    stop_reason = "budget"
    for _ in range(budget):
        ent = K.entropy(assume)
        if ent["dissolved"] or ent["inconsistent"]:
            stop_reason = "decided" if ent["dissolved"] else "inconsistent"
            break
        if P.get("adaptive") and still >= int(P["stop_patience"]):
            stop_reason = "adaptive stop (no gain)"
            break
        cands: list[tuple[float, str, Any]] = []
        eb = float(P["explore_bonus"])
        for lid, lf in K.leaves.items():
            if lf.status in ("computed", "bound", "moot"):
                continue
            for ad in adapters:
                if lid not in done_decomp and ad.acts_on(lf, ctx):
                    kind = f"decompose:{ad.id}"
                    v = (
                        memory.value(kind)
                        + (eb if kind not in kinds_seen else 0)
                        + (priors or {}).get(ad.family_prior, 0)
                    )
                    cands.append((v, kind, ("decompose", lid, ad)))
            states = ("open", "residual") if P.get("retry_residual", True) else ("open",)
            if lf.status in states:  # a residual certificate is per channel: try the others
                for ch in CH.applicable(lf, ctx, tried.get(lid, set())):
                    kind = f"acquire:{ch.id}"
                    v = (memory.value(kind) + (eb if kind not in kinds_seen else 0)) / ch.cost
                    cands.append((v, kind, ("acquire", lid, ch.id)))
            if lf.status == "residual" and lid not in done_lemma and lf.certificates:
                lw = float(P["lemma_late"]) if still >= patience else float(P["lemma_early"])
                cands.append((memory.value("lemma") * lw, "lemma", ("lemma", lid, None)))
        if not cands:
            stop_reason = "no applicable atom"
            break
        if scorer is not None:
            cands = scorer(state_features(K, ent), cands)
        else:
            cands.sort(key=lambda x: -x[0])
        _, kind, (op, lid, arg) = cands[0]
        kinds_seen.add(kind)
        before = K.entropy(assume)
        ts = time.time()
        rec: dict[str, Any] = {
            "op": op,
            "leaf": lid,
            "kind": kind,
            "leaf_status_before": K.leaves[lid].status,
            "state": state_features(K, before),
        }
        if op == "decompose":
            done_decomp.add(lid)
            fams = MV.retrieve(arg.query, mined, k=3)
            bridge = fams[0]["members"][0] if fams else ""
            rel = None
            if arg.experiment is not None:
                rel = KN.discover_relations(arg.experiment())
                ok = any(a["type"] == arg.relation_type and a["product"] == 1 for a in rel["aggregate"])
            else:
                ok = True
            rec.update(
                {
                    "bridge_family": fams[0]["name"] if fams else None,
                    "bridge": bridge,
                    "experiment": {"aggregate": rel["aggregate"]} if rel else None,
                    "confirmed": ok,
                }
            )
            if ok and bridge:
                arg.run(K, ctx, bridge)
            else:
                rec["refused"] = "no bridge retrieved" if not bridge else "the experiment did not confirm the relation"
        elif op == "acquire":
            tried.setdefault(lid, set()).add(arg)
            rec.update(CH.acquire(K, lid, ctx, set(), channel=arg))
            rec.pop("step", None)
        elif op == "lemma":
            done_lemma.add(lid)
            cert = K.leaves[lid].certificates[-1]
            prop = MV.from_failure(cert)
            rec["candidates"] = prop["candidates"]
            if prop["candidates"]:
                c = prop["candidates"][0]
                nid = f"{c['parameter']}@{prop['l']}"
                K.add_leaf(KN.Leaf(nid, sorted(c["map"]), kind="invented:" + c["parameter"]))
                K.constraints.append(
                    KN.Constraint(
                        "map", [nid, lid], c["map"], "functional dependency found in the certificate's models", "E"
                    )
                )
                rec["new_leaf"] = nid
        after = K.entropy(assume)
        g = _gain(before, after, float(P["target_weight"]))
        rec.update(
            {
                "H_target": [before["H_target"], after["H_target"]],
                "H_models": [before["H_models"], after["H_models"]],
                "gain": g,
                "seconds": round(time.time() - ts, 3),
                "verdict": (
                    f"transport (re-description: the leaf is now the class of {rec['candidates'][0]['parameter']})"
                    if op == "lemma" and rec.get("new_leaf") and after["H_target"] == before["H_target"]
                    else KN.classify(before, after, op)
                ),
            }
        )
        memory.update(kind.split(":")[0] if op == "lemma" else kind, g)
        trace.append(kind)
        steps.append(rec)
        still = 0 if g > 0 else still + 1
    final = K.entropy(assume)
    leftovers = []
    for lid, lf in K.leaves.items():
        if lf.status == "residual":
            more = [c.id for c in CH.applicable(lf, ctx, tried.get(lid, set()))]
            if more:
                leftovers.append({"leaf": lid, "untried_applicable": more})
    return {
        "identity": K.identity,
        "steps": steps,
        "trace": trace,
        "final": final,
        "stop": stop_reason,
        "residual_with_untried_atoms": leftovers,
        "atom_calls": len(steps),
        "unconditional": K.entropy(),
        "seconds": round(time.time() - t0, 2),
    }


def state_features(K: KN.Knowledge, ent: dict[str, Any]) -> dict[str, float]:
    """A fixed-size description of the research state (the input of the latent component)."""
    st = [lf.status for lf in K.leaves.values()]
    kinds = [lf.kind for lf in K.leaves.values() if lf.status in ("open", "residual")]
    return {
        "H_models": float(ent.get("H_models") or 0.0),
        "H_target": float(ent.get("H_target") or 0.0),
        "open": float(st.count("open")),
        "residual": float(st.count("residual")),
        "computed": float(st.count("computed")),
        "open_eps": float(sum(k.startswith("eps@") for k in kinds)),
        "open_cond": float(sum(k.startswith("condition") for k in kinds)),
        "leaves": float(len(st)),
    }


__all__ = ["Adapter", "META", "Memory", "params", "run", "state_features"]
