"""The knowledge layer and residual entropy (E81, plan v16.1 Y1; R-1, R-6): engine-general, kernel layers L3–L5.

First principles (plan v16.1 §1). A **wall** is a proposition whose finite abstraction still has models on both
sides. Progress is excluding models. A **transport** is a bijection between two undecided problems (ΔH = 0). A wall is
**dissolved** when only one side keeps models, by kernel-accepted reasons.

* `Leaf` — one unknown of the finite abstraction: a domain of values, a status (`open`, `computed`, `bound`,
  `split`, `moot`, `residual`), the value when known, the reasons (channel, theorem, status of the reason) and
  certificates (for `residual`: a pair of models that agree on every tried channel and differ on the leaf).
* `Constraint` — a relation among leaves: `prod` (the product of ±1 leaves is a constant), `eq`, `implies`
  (if leaf a = x then leaf b = y), each with its reason (a theorem or a data law) and that reason's status.
* `Knowledge` — leaves, constraints, the target (a leaf). `models()` enumerates the assignments of the open leaves
  that satisfy every constraint. `entropy()` returns `H_models = log₂ #models` and `H_target = log₂ #(target values
  over the models)`.
* **Conditional reasons.** A value obtained under a conjecture is not knowledge: the conjecture becomes a leaf
  (`cond:<name>`, domain {true, false}), and the value enters as an `implies` constraint. So a world that decides a
  leaf only under a new conjecture leaves `H_target` unchanged: it *transports* the wall into the conjecture. A value
  obtained from a literature theorem (status `Lit`, `L-ext`, `E-conditional` on published results) or a kernel theorem
  (`E`) is knowledge.
* Operations (`OPS`): `decompose` (replace a leaf by sub-leaves and a constraint), `bind` (add a constraint),
  `acquire` (a channel decides a leaf, or returns an invisibility certificate), `propagate` (a value carried along a
  family by a local-constancy theorem), `reformulate` (change the target), `transport` (rename into another world).
  Every operation returns the new state and its ΔH; `classify(ΔH, …)` says whether it was progress, transport or
  restatement.
* `discover_relations(samples, …)` finds constraints from fully computed instances (experiments): products of ±1
  leaves of one type that are constant over every sample, and equalities. Constraints are not written in by hand.
"""

from __future__ import annotations

import copy
import math
from dataclasses import dataclass, field
from itertools import combinations, product
from typing import Any

OPS = ("decompose", "bind", "acquire", "propagate", "reformulate", "transport", "experiment")
KNOWLEDGE_STATUS = ("E", "E-conditional", "L-ext", "Lit")


@dataclass
class Leaf:
    id: str
    domain: list[Any]
    kind: str = ""
    status: str = "open"
    value: Any = None
    reasons: list[dict[str, Any]] = field(default_factory=list[dict[str, Any]])
    certificates: list[dict[str, Any]] = field(default_factory=list[dict[str, Any]])


@dataclass
class Constraint:
    kind: str  # prod | eq | map | implies (any constraint may carry a premise `when`)
    leaves: list[str]
    value: Any = None
    reason: str = ""
    status: str = "E"
    when: Any = None  # implies: (leaf, value) premise


@dataclass
class Knowledge:
    name: str
    target: str
    leaves: dict[str, Leaf] = field(default_factory=dict[str, Leaf])
    constraints: list[Constraint] = field(default_factory=list[Constraint])
    log: list[dict[str, Any]] = field(default_factory=list[dict[str, Any]])
    identity: str = ""

    def __post_init__(self) -> None:
        self.identity = self.identity or f"wall:{self.name}:{self.target}"

    # ---- models and entropy
    def _fixed(self) -> dict[str, Any]:
        return {k: lf.value for k, lf in self.leaves.items() if lf.status in ("computed", "bound")}

    def _sat(self, a: dict[str, Any]) -> bool:
        for c in self.constraints:
            if c.when is not None and c.kind != "implies":
                if c.when[0] not in a or a[c.when[0]] != c.when[1]:
                    continue
            if c.kind == "prod":
                if any(x not in a for x in c.leaves):
                    continue
                v = 1
                for x in c.leaves:
                    v *= a[x]
                if v != c.value:
                    return False
            elif c.kind == "eq":
                if all(x in a for x in c.leaves) and len({str(a[x]) for x in c.leaves}) > 1:
                    return False
            elif c.kind == "map":
                src, dst = c.leaves
                if src in a and dst in a and c.value.get(str(a[src])) != a[dst]:
                    return False
            elif c.kind == "implies":
                (pl, pv), (ql,) = c.when, c.leaves  # pyright: ignore[reportGeneralTypeIssues]
                if pl in a and ql in a and a[pl] == pv and a[ql] != c.value:
                    return False
        return True

    def models(self, limit: int = 1 << 20, assume: dict[str, Any] | None = None) -> list[dict[str, Any]]:
        fixed = self._fixed()
        fixed.update(assume or {})
        free = [
            k
            for k, lf in self.leaves.items()
            if lf.status not in ("computed", "bound", "moot") and k not in (assume or {})
        ]
        doms = [self.leaves[k].domain for k in free]
        n = math.prod(len(d) for d in doms) if doms else 1
        if n > limit:
            raise ValueError(f"model space too large ({n}); decompose first")
        out = []
        for vals in product(*doms):
            a = dict(fixed)
            a.update(zip(free, vals, strict=True))
            if self._sat(a):
                out.append(a)
        return out

    def entropy(self, assume: dict[str, Any] | None = None) -> dict[str, Any]:
        ms = self.models(assume=assume)
        tv = sorted({str(m.get(self.target)) for m in ms}) if ms else []
        return {
            "models": len(ms),
            "H_models": round(math.log2(len(ms)), 3) if ms else None,
            "target_values": tv,
            "H_target": round(math.log2(len(tv)), 3) if tv else None,
            "open": sorted(k for k, lf in self.leaves.items() if lf.status in ("open", "residual")),
            "dissolved": len(tv) == 1,
            "inconsistent": not ms,
        }

    def copy(self) -> Knowledge:
        return copy.deepcopy(self)

    # ---- operations
    def _step(self, op: str, detail: dict[str, Any], before: dict[str, Any]) -> dict[str, Any]:
        after = self.entropy()
        rec = {
            "op": op,
            **detail,
            "H_target": [before["H_target"], after["H_target"]],
            "H_models": [before["H_models"], after["H_models"]],
            "verdict": classify(before, after, op),
        }
        self.log.append(rec)
        return rec

    def add_leaf(self, leaf: Leaf) -> None:
        self.leaves[leaf.id] = leaf

    def bind(self, c: Constraint) -> dict[str, Any]:
        before = self.entropy()
        if c.status in KNOWLEDGE_STATUS:
            self.constraints.append(c)
        else:
            cid = f"cond:{c.reason}"
            if cid not in self.leaves:
                self.add_leaf(Leaf(cid, [True, False], kind="condition", reasons=[{"status": c.status}]))
            if c.kind == "prod" and len(c.leaves) == 1:
                self.constraints.append(Constraint("implies", c.leaves, c.value, c.reason, "E", (cid, True)))
            else:
                c.when = (cid, True)  # a conjectural relation constrains only under its condition
                self.constraints.append(c)
        return self._step(
            "bind", {"constraint": c.kind, "leaves": c.leaves, "reason": c.reason, "status": c.status}, before
        )

    def decide(self, leaf: str, value: Any, reason: str, status: str, channel: str = "") -> dict[str, Any]:
        """`acquire` with a result: a knowledge status fixes the leaf; a conjectural status adds a condition leaf."""
        before = self.entropy()
        lf = self.leaves[leaf]
        if status in KNOWLEDGE_STATUS:
            lf.status, lf.value = "computed", value  # also closes a leaf another channel left residual
            lf.reasons.append({"reason": reason, "status": status, "channel": channel})
        else:
            cid = f"cond:{reason}"
            if cid not in self.leaves:
                self.add_leaf(Leaf(cid, [True, False], kind="condition", reasons=[{"status": status}]))
            self.constraints.append(Constraint("implies", [leaf], value, reason, "E", (cid, True)))
            lf.reasons.append({"reason": reason, "status": status, "channel": channel, "conditional_on": cid})
        return self._step(
            "acquire", {"leaf": leaf, "value": value, "reason": reason, "status": status, "channel": channel}, before
        )

    def certify_residual(self, leaf: str, channel: str, cert: dict[str, Any]) -> dict[str, Any]:
        before = self.entropy()
        lf = self.leaves[leaf]
        lf.status = "residual"
        lf.certificates.append({"channel": channel, **cert})
        return self._step("acquire", {"leaf": leaf, "channel": channel, "residual": True}, before)

    def decompose(self, leaf: str, parts: list[Leaf], c: Constraint) -> dict[str, Any]:
        before = self.entropy()
        for p in parts:
            self.add_leaf(p)
        self.constraints.append(c)  # the leaf stays open: its value is fixed by its parts through c
        return self._step("decompose", {"leaf": leaf, "parts": [p.id for p in parts], "reason": c.reason}, before)

    def moot(self, leaf: str, reason: str) -> dict[str, Any]:
        before = self.entropy()
        self.leaves[leaf].status = "moot"
        self.leaves[leaf].reasons.append({"reason": reason})
        return self._step("reformulate", {"leaf": leaf, "moot_by": reason}, before)

    def summary(self) -> dict[str, Any]:
        e = self.entropy()
        return {
            "identity": self.identity,
            "target": self.target,
            **e,
            "leaves": {
                k: {"status": lf.status, "value": lf.value, "reasons": lf.reasons, "certificates": lf.certificates[:2]}
                for k, lf in self.leaves.items()
            },
            "constraints": [
                {
                    "kind": c.kind,
                    "leaves": c.leaves,
                    "value": c.value,
                    "reason": c.reason,
                    "status": c.status,
                    "when": c.when,
                }
                for c in self.constraints
            ],
            "log": self.log,
        }


def classify(before: dict[str, Any], after: dict[str, Any], op: str) -> str:
    if after["inconsistent"]:
        return "refuted (no model)"
    bt, at = before["H_target"] or 0, after["H_target"] or 0
    if at < bt:
        return "progress (target entropy down)"
    bm, am = before["H_models"] or 0, after["H_models"] or 0
    if am < bm:
        return "partial (models excluded, target undecided)"
    if op == "transport" or am == bm:
        return "transport / restatement (ΔH = 0)"
    return "growth (new unknowns)"


def transport(k: Knowledge, mapping: dict[str, str], world: str) -> tuple[Knowledge, dict[str, Any]]:
    """Rename leaves into another world. The identity of the wall is kept: the same obstruction, elsewhere."""
    before = k.entropy()
    k2 = k.copy()
    k2.leaves = {
        mapping.get(i, i): Leaf(mapping.get(i, i), lf.domain, lf.kind, lf.status, lf.value, lf.reasons, lf.certificates)
        for i, lf in k.leaves.items()
    }
    for c in k2.constraints:
        c.leaves = [mapping.get(x, x) for x in c.leaves]
        if c.when:
            c.when = (mapping.get(c.when[0], c.when[0]), c.when[1])
    k2.target = mapping.get(k.target, k.target)
    k2.name = world
    rec = k2._step("transport", {"to": world, "mapping": mapping}, before)
    return k2, rec


def discover_relations(
    samples: list[dict[str, Any]], kind_of: dict[str, str] | None = None, max_size: int = 3
) -> dict[str, Any]:
    """Constraints found from fully computed samples.

    * Aggregate products: for each leaf type (the prefix before `_` or `kind_of`), is the product of all its ±1 leaves
      in a sample constant over all samples? (The places of a sample may differ from sample to sample.)
    * Small products: subsets of ≤ `max_size` leaves present in every sample with a constant product.
    * Equalities between two leaves present in every sample.
    """

    def typ(k: str) -> str:
        return (kind_of or {}).get(k, k.split("_")[0])

    out: dict[str, Any] = {"samples": len(samples), "aggregate": [], "small": [], "eq": []}
    types = sorted({typ(k) for s in samples for k in s})
    for ty in types:
        vals = set()
        ok = True
        for s in samples:
            xs = [v for k, v in s.items() if typ(k) == ty]
            if not xs or any(v not in (1, -1) for v in xs):
                ok = False
                break
            vals.add(math.prod(xs))
        if ok and len(vals) == 1:
            out["aggregate"].append({"type": ty, "product": vals.pop()})
    common = sorted(set.intersection(*[set(s) for s in samples])) if samples else []
    pm = [k for k in common if all(s[k] in (1, -1) for s in samples)]
    for n in range(1, max_size + 1):
        for sub in combinations(pm, n):
            vals = {math.prod(s[k] for k in sub) for s in samples}
            if len(vals) == 1:
                out["small"].append({"leaves": list(sub), "product": vals.pop()})
    for a, b in combinations(common, 2):
        if all(s[a] == s[b] for s in samples):
            out["eq"].append([a, b])
    return out


__all__ = ["Constraint", "KNOWLEDGE_STATUS", "Knowledge", "Leaf", "OPS", "classify", "discover_relations", "transport"]
