"""The latent component of M2 (plan v17 §4.3 D): a small recurrent value model over research states. Engine-general.

It is the Coconut-like part placed where it is safe: a continuous state z, updated once per reasoning step,
z_t = tanh(W z_{t−1} + U x_t + b), from which the value of each candidate atom kind a is read, v(a) = w_a · z_t + c_a.
x_t is the state description of `strategist.state_features`. The model only **reorders candidates**; the atoms run as
before and the kernel and the knowledge layer decide. It is trained on the engine's own traces (regression of the
realized gain of the chosen atom, truncated back-propagation through one step) in pure Python, and it is kept only
if it beats the explicit value on held-out obstructions (`compare`).
"""

from __future__ import annotations

import math
import random
from typing import Any

KEYS = ("H_models", "H_target", "open", "residual", "computed", "open_eps", "open_cond", "leaves")


class LatentValue:
    def __init__(self, kinds: list[str], dz: int = 6, seed: int = 7) -> None:
        rng = random.Random(seed)
        self.kinds = list(kinds)
        self.dz, self.dx = dz, len(KEYS)
        r = lambda: rng.uniform(-0.3, 0.3)  # noqa: E731
        self.W = [[r() for _ in range(dz)] for _ in range(dz)]
        self.U = [[r() for _ in range(self.dx)] for _ in range(dz)]
        self.b = [0.0] * dz
        self.w = {k: [r() for _ in range(dz)] for k in self.kinds}
        self.c = {k: 0.0 for k in self.kinds}

    def _x(self, f: dict[str, float]) -> list[float]:
        return [f.get(k, 0.0) / 10.0 for k in KEYS]

    def step(self, z: list[float], f: dict[str, float]) -> list[float]:
        x = self._x(f)
        return [
            math.tanh(
                sum(self.W[i][j] * z[j] for j in range(self.dz))
                + sum(self.U[i][j] * x[j] for j in range(self.dx))
                + self.b[i]
            )
            for i in range(self.dz)
        ]

    def value(self, z: list[float], kind: str) -> float:
        if kind not in self.w:
            return 0.0
        return sum(a * b for a, b in zip(self.w[kind], z, strict=True)) + self.c[kind]

    def train(
        self, traces: list[list[dict[str, Any]]], epochs: int = 60, lr: float = 0.05, logistic: bool = False
    ) -> dict[str, Any]:
        """Regression of the realized gain, or (logistic) of whether the step gained at all."""
        loss = 0.0
        for _ in range(epochs):
            loss = 0.0
            n = 0
            for tr in traces:
                z = [0.0] * self.dz
                for st in tr:
                    zp = z
                    x = self._x(st["state"])
                    pre = [
                        sum(self.W[i][j] * zp[j] for j in range(self.dz))
                        + sum(self.U[i][j] * x[j] for j in range(self.dx))
                        + self.b[i]
                        for i in range(self.dz)
                    ]
                    z = [math.tanh(p) for p in pre]
                    k = st["kind"]
                    if k not in self.w:
                        continue
                    y = self.value(z, k)
                    if logistic:
                        y = 1 / (1 + math.exp(-max(-30.0, min(30.0, y))))
                        err = y - (1.0 if st["gain"] > 0 else 0.0)
                    else:
                        err = y - st["gain"]
                    loss += err * err
                    n += 1
                    gz = [err * self.w[k][i] for i in range(self.dz)]
                    for i in range(self.dz):
                        self.w[k][i] -= lr * err * z[i]
                    self.c[k] -= lr * err
                    for i in range(self.dz):
                        g = gz[i] * (1 - z[i] * z[i])
                        for j in range(self.dz):
                            self.W[i][j] -= lr * g * zp[j]
                        for j in range(self.dx):
                            self.U[i][j] -= lr * g * x[j]
                        self.b[i] -= lr * g
            loss = loss / max(n, 1)
        return {"mse": round(loss, 4), "kinds": len(self.kinds)}

    def scorer(self) -> Any:
        state = {"z": [0.0] * self.dz}

        def score(f: dict[str, float], cands: list[tuple[float, str, Any]]) -> list[tuple[float, str, Any]]:
            state["z"] = self.step(state["z"], f)
            z = state["z"]
            key = lambda c: (-(self.value(z, c[1]) if c[1] in self.w else c[0]), -c[0])  # noqa: E731
            return sorted(cands, key=key)

        return score


def traces_of(runs: list[dict[str, Any]]) -> list[list[dict[str, Any]]]:
    out = []
    for r in runs:
        tr = [
            {"state": s["state"], "kind": s["kind"] if s["op"] != "lemma" else "lemma", "gain": s["gain"]}
            for s in r["steps"]
            if "state" in s
        ]
        if tr:
            out.append(tr)
    return out


def calls_to_best(run: dict[str, Any]) -> int:
    """Atom calls until the run first reached its final model entropy."""
    best = run["final"]["H_models"]
    for i, s in enumerate(run["steps"], start=1):
        if s["H_models"][1] == best:
            return i
    return len(run["steps"])


__all__ = ["KEYS", "LatentValue", "calls_to_best", "traces_of"]
