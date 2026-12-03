"""The latent component v3 on tactic ranking (plan v19 §3.2, D81 item 2): engine-general.

v18 showed that on the wall benchmark the explicit ranking already attains the lower bound, so no ranking can beat it
there. The benchmark of v3 is the step search's choice of tactics, where the explicit order is far from optimal.

* **Data** (`label`): proof states along the proofs of library theorems (each prefix of the proof, run by the kernel),
  and at each state the candidates of the explicit proposers (retrieval over the declaration index — the theorem
  itself masked — then structure and closers, in their order). Every candidate is run once; its label is *progress*
  (no goal left, or the goals changed without error).
* **Rankings**, compared on held-out files by the number of step calls until the first progressing candidate when the
  candidates are tried in ranked order (budget = width):
  - explicit — the proposers' order;
  - learned (ablation) — a logistic score of (goal features ⊗ tactic head), no recurrent state;
  - latent — the same with a recurrent state z_t = tanh(W z_{t−1} + U x_t + b) carried along the proof, as in
    `latent.py` (the Coconut-like part, outside the kernel).
  The prediction holds when the latent ranking needs fewer calls than the explicit one and solves no fewer states.
"""

from __future__ import annotations

import math
import random
import re
from typing import Any


def goal_keys() -> list[str]:
    from gaimua.discover import seeds as SE  # noqa: PLC0415

    return list(SE.load("tacrank-goal-vocabulary", []))


def head(tac: str) -> str:
    """The tactic's first word, marked when followed by `only` or combined with `<;>`."""
    t = tac.strip().lstrip("·").strip()
    m = re.match(r"([A-Za-z_?!]+)(\s+only\b)?", t)
    h = (m.group(1) + ("_only" if m.group(2) else "")) if m else t[:3]
    return h + ("<;>" if "<;>" in t else "")


def features(goals: list[str]) -> list[float]:
    g = goals[0] if goals else ""
    target = g.split("⊢")[-1]
    hyps = g.split("⊢")[0].count("\n")
    x = [min(target.count(k), 4) / 4.0 for k in goal_keys()]
    x += [min(hyps, 12) / 12.0, min(len(goals), 4) / 4.0, min(len(target), 300) / 300.0]
    return x


def label(
    theorems: list[dict[str, Any]],
    step_many: Any,
    propose: Any,
    steps_of: Any,
    intro_of: Any,
    max_states: int = 8,
    width: int = 24,
) -> list[dict[str, Any]]:
    """theorems: {name, statement, proof, opens, file}. Returns one record per proof state with labelled candidates."""
    out = []
    for th in theorems:
        steps = steps_of(th["proof"])
        intro = intro_of(th)
        prefixes = [intro + steps[:j] for j in range(min(len(steps), max_states))]
        if not prefixes:
            continue
        states = step_many(th["statement"], [p or ["skip"] for p in prefixes], th["opens"])
        for j, (pre, st) in enumerate(zip(prefixes, states, strict=True)):
            v = st.get("value") or {}
            if st.get("tag") != "Success" or v.get("step") != "Goals":
                break
            goals = [str(x) for x in v.get("goals") or []]
            cands = [c for c in propose(th, goals, pre) if "exact?" not in c and th["name"].split(".")[-1] not in c]
            cands = list(dict.fromkeys(cands))[:width]
            if not cands:
                continue
            res = step_many(th["statement"], [pre + [c] for c in cands], th["opens"])
            labs = []
            for r in res:
                vv = r.get("value") or {}
                k = vv.get("step") if r.get("tag") == "Success" else r.get("tag")
                prog = k == "NoGoals" or (
                    k == "Goals" and not vv.get("errors") and [str(x) for x in vv.get("goals") or []] != goals
                )
                labs.append(1 if prog else 0)
            out.append(
                {
                    "theorem": th["name"],
                    "file": th["file"],
                    "index": j,
                    "goals": goals[:2],
                    "candidates": cands,
                    "progress": labs,
                    "gold": steps[j] if j < len(steps) else None,
                }
            )
    return out


class Ranker:
    """Logistic score of (goal features ⊗ tactic head) with an optional recurrent latent state."""

    def __init__(self, heads: list[str], dx: int, dz: int = 8, latent: bool = True, seed: int = 3) -> None:
        rng = random.Random(seed)
        self.heads = {h: i for i, h in enumerate(heads)}
        self.latent = latent
        self.dz, self.dx = dz, dx
        r = lambda: rng.uniform(-0.2, 0.2)  # noqa: E731
        self.W = [[r() for _ in range(dz)] for _ in range(dz)]
        self.U = [[r() for _ in range(dx)] for _ in range(dz)]
        self.b = [0.0] * dz
        self.w = [[r() for _ in range(dz)] for _ in heads]
        self.c = [0.0] * len(heads)
        self.prior = 6.0  # weight of the explicit order (rank 0 is best); the ranking starts as the explicit one

    def _z(self, zp: list[float], x: list[float]) -> tuple[list[float], list[float]]:
        pre = [
            sum(self.U[i][j] * x[j] for j in range(self.dx))
            + self.b[i]
            + (sum(self.W[i][j] * zp[j] for j in range(self.dz)) if self.latent else 0.0)
            for i in range(self.dz)
        ]
        return [math.tanh(p) for p in pre], pre

    def score(self, z: list[float], h: str, rank: int, n: int) -> float:
        i = self.heads.get(h)
        s = -self.prior * rank / max(n, 1)
        if i is not None:
            s += sum(a * b for a, b in zip(self.w[i], z, strict=True)) + self.c[i]
        return s

    def train(self, seqs: list[list[dict[str, Any]]], epochs: int = 30, lr: float = 0.05) -> dict[str, Any]:
        """Listwise loss per state: −log Σ_{progressing} softmax(scores). The explicit order enters as a prior that
        starts strong (the ranking starts as the explicit one) and is learned with the rest."""
        loss, n = 0.0, 0
        for _ in range(epochs):
            loss, n = 0.0, 0
            for seq in seqs:
                z = [0.0] * self.dz
                for st in seq:
                    zp = z
                    x = features(st["goals"])
                    z, _ = self._z(zp, x)
                    m = len(st["candidates"])
                    ys = st["progress"]
                    if not any(ys) or all(ys):
                        continue
                    hs = [head(c) for c in st["candidates"]]
                    sc = [self.score(z, h, r, m) for r, h in enumerate(hs)]
                    mx = max(sc)
                    ex = [math.exp(v - mx) for v in sc]
                    tot = sum(ex)
                    p = [e / tot for e in ex]
                    pos = sum(pi for pi, y in zip(p, ys, strict=True) if y)
                    loss += -math.log(pos + 1e-12)
                    n += 1
                    q = [(pi / pos if y else 0.0) for pi, y in zip(p, ys, strict=True)]
                    gz = [0.0] * self.dz
                    for r, (h, pi, qi) in enumerate(zip(hs, p, q, strict=True)):
                        g = pi - qi  # d loss / d score_r
                        self.prior -= lr * g * (-r / max(m, 1))
                        i = self.heads.get(h)
                        if i is None:
                            continue
                        for k in range(self.dz):
                            gz[k] += g * self.w[i][k]
                            self.w[i][k] -= lr * g * z[k]
                        self.c[i] -= lr * g
                    for k in range(self.dz):
                        g = gz[k] * (1 - z[k] * z[k])
                        for j in range(self.dx):
                            self.U[k][j] -= lr * g * x[j]
                        if self.latent:
                            for j in range(self.dz):
                                self.W[k][j] -= lr * g * zp[j]
                        self.b[k] -= lr * g
            loss /= max(n, 1)
        return {"listwise_loss": round(loss, 4), "states": n}

    def rank_seq(self, seq: list[dict[str, Any]]) -> list[list[int]]:
        z = [0.0] * self.dz
        out = []
        for st in seq:
            z, _ = self._z(z, features(st["goals"]))
            m = len(st["candidates"])
            order = sorted(range(m), key=lambda r: -self.score(z, head(st["candidates"][r]), r, m))
            out.append(order)
        return out


def sequences(records: list[dict[str, Any]]) -> list[list[dict[str, Any]]]:
    by: dict[str, list[dict[str, Any]]] = {}
    for r in records:
        by.setdefault(r["theorem"], []).append(r)
    return [sorted(v, key=lambda r: r["index"]) for v in by.values()]


def calls(order: list[int], labs: list[int], width: int) -> tuple[int, bool]:
    for i, r in enumerate(order[:width]):
        if labs[r]:
            return i + 1, True
    return width, False


def evaluate(
    train: list[dict[str, Any]], held: list[dict[str, Any]], width: int = 8, seed: int = 3, epochs: int = 30
) -> dict[str, Any]:
    heads = sorted({head(c) for r in train for c in r["candidates"]})
    dx = len(features([""]))
    st_tr, st_ho = sequences(train), sequences(held)
    out: dict[str, Any] = {"train_states": len(train), "held_states": len(held), "heads": len(heads), "width": width}
    explicit = [calls(list(range(len(r["candidates"]))), r["progress"], width) for s in st_ho for r in s]
    out["explicit"] = {"calls": sum(c for c, _ in explicit), "solved": sum(1 for _, ok in explicit if ok)}
    for name, lat in (("learned", False), ("latent", True)):
        rk = Ranker(heads, dx, latent=lat, seed=seed)
        info = rk.train(st_tr, epochs=epochs)
        res = []
        for s in st_ho:
            for r, order in zip(s, rk.rank_seq(s), strict=True):
                res.append(calls(order, r["progress"], width))
        out[name] = {"calls": sum(c for c, _ in res), "solved": sum(1 for _, ok in res if ok), **info}
    oracle = [
        calls(sorted(range(len(r["candidates"])), key=lambda i: -r["progress"][i]), r["progress"], width)
        for s in st_ho
        for r in s
    ]
    out["lower_bound"] = {"calls": sum(c for c, _ in oracle), "solved": sum(1 for _, ok in oracle if ok)}
    out["latent_beats_explicit"] = (
        out["latent"]["calls"] < out["explicit"]["calls"] and out["latent"]["solved"] >= out["explicit"]["solved"]
    )
    out["latent_beats_learned"] = out["latent"]["calls"] < out["learned"]["calls"]
    return out


__all__ = ["Ranker", "calls", "evaluate", "features", "head", "label", "sequences"]
