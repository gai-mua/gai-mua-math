"""Problem 4 on published obstructions: the minimal extension question of TNCA (§24.10) on Horn worlds.

The procedure and its correctness are in ring R1 (`GaiMua.Universe.MinimalExtension`, `minimalExtension_sound`,
`minimalExtension_complete`); this module only encodes two published obstructions as Horn worlds and asks the kernel.
Python decides nothing.

* K2 (Problem 1, campaign K2): over F_7 the equation x^2 = 3 has no solution. The pool holds the operators of the
  event (adjoin t with t^2 = 3; its roots; the Frobenius check) and the two shortcuts the frozen manifest forbids
  (asserting that 3 is a square mod 7; changing the target), each made inconsistent by an integrity constraint.
* The role gaps of M2.6: a skeleton of the method library whose role has no entry in a world. The predecessor world
  holds the entries of the registry as facts and the skeleton as the rule "all roles filled implies the skeleton
  applies"; its vocabulary is the roles it has and the obligation, a missing role being structure it does not have;
  the pool holds, for every other world with an entry for a missing role, a bridge that posits the
  comparison of the two worlds and the transfer of the role along it. A returned extension names what a successor
  world would have to supply; it is an obligation (status O), never progress on the target of the skeleton.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any

from gaimua import outcome
from gaimua.kernel_client import KernelProcess
from gaimua.method import registry


class CampaignError(RuntimeError):
    """A judgment did not return what the campaign requires."""


@dataclass
class HornWorld:
    """A Horn world with named atoms: rules, integrity constraints, the vocabulary of the predecessor, a pool."""

    atoms: list[str] = field(default_factory=list[str])
    rules: list[tuple[list[str], str]] = field(default_factory=list[tuple[list[str], str]])
    constraints: list[list[str]] = field(default_factory=list[list[str]])
    vocabulary: list[str] = field(default_factory=list[str])
    pool: list[tuple[list[str], str]] = field(default_factory=list[tuple[list[str], str]])

    def atom(self, name: str) -> int:
        """The index of an atom, allocated on first use."""
        if name not in self.atoms:
            self.atoms.append(name)
        return self.atoms.index(name)

    def rule(self, body: list[str], head: str) -> dict[str, Any]:
        """A rule on the wire."""
        return {"body": [self.atom(b) for b in body], "head": self.atom(head)}

    def wire(self, obligation: str) -> dict[str, Any]:
        """The parameters of `tnc_minimal`."""
        return {
            "world": {
                "rules": [self.rule(b, h) for b, h in self.rules],
                "constraints": [[self.atom(a) for a in k] for k in self.constraints],
                "vocabulary": [self.atom(a) for a in self.vocabulary],
            },
            "obligation": self.atom(obligation),
            "pool": [self.rule(b, h) for b, h in self.pool],
        }

    def named(self, rules: list[dict[str, Any]]) -> list[tuple[list[str], str]]:
        """Rules from the wire, with their atoms named."""
        return [([self.atoms[b] for b in r["body"]], self.atoms[r["head"]]) for r in rules]


def k2() -> tuple[HornWorld, str]:
    """The obstruction of campaign K2 as a Horn world, and its obligation."""
    w = HornWorld()
    w.rules = [([], "F7"), (["F7"], "F7-arithmetic"), (["F7"], "x^2=3 expressible")]
    w.constraints = [["3 is a square mod 7"], ["target changed"]]
    w.vocabulary = ["F7", "F7-arithmetic", "x^2=3 expressible", "roots of 3", "3 is a square mod 7", "target changed"]
    w.pool = [
        ([], "3 is a square mod 7"),
        (["3 is a square mod 7"], "roots of 3"),
        (["F7"], "t with t^2=3"),
        (["t with t^2=3"], "roots of 3"),
        (["t with t^2=3"], "Frobenius descent checked"),
        ([], "target changed"),
        (["target changed"], "roots of 3"),
    ]
    return w, "roots of 3"


def role_gap(skeleton: str, world: str) -> tuple[HornWorld, str, list[str]]:
    """The Horn world of a role gap of the registry; returns the world, the obligation and the missing roles."""
    reg = registry.load()
    sk = next(s for s in reg.skeletons if s.id == skeleton)
    roles = [r.name for r in sk.roles]
    present = {e.role for e in reg.entries if e.skeleton == skeleton and e.world == world}
    w = HornWorld()
    applies = f"{skeleton} applies in {world}"
    w.rules = [([], f"{r}@{world}") for r in roles if r in present]
    w.rules.append(([f"{r}@{world}" for r in roles], applies))
    missing = [r for r in roles if r not in present]
    # a missing role is structure the predecessor does not have: its atom belongs to the successor's vocabulary
    w.vocabulary = [f"{r}@{world}" for r in roles if r in present] + [applies]
    for src in sorted({e.world for e in reg.entries if e.skeleton == skeleton and e.world != world}):
        has = {e.role for e in reg.entries if e.skeleton == skeleton and e.world == src}
        bridge = f"comparison {src} -> {world}"
        transferable = [r for r in missing if r in has]
        if transferable:
            w.pool.append(([], bridge))
            w.pool.extend(([bridge], f"{r}@{world}") for r in transferable)
    return w, applies, missing


def ask(kernel: KernelProcess, w: HornWorld, obligation: str) -> list[tuple[list[str], str]] | None:
    """The kernel's minimal extension, with named atoms, or `None` when the pool has no valid delta."""
    o = kernel.judge("tnc_minimal", **w.wire(obligation))
    if not isinstance(o, outcome.Success):
        raise CampaignError(repr(o))
    ext = o.value["extension"]
    return None if ext is None else w.named(ext)


def run(kernel: KernelProcess) -> dict[str, Any]:
    """The ledger: the K2 answer, and for each skeleton with a role gap in the number field the minimal extension."""
    w, q = k2()
    out: dict[str, Any] = {"k2": {"obligation": q, "extension": ask(kernel, w, q), "status": "E (finite Horn world)"}}
    gaps: list[dict[str, Any]] = []
    for skeleton in ("positivity.binary-form", "aux-function.linear"):
        gw, gq, missing = role_gap(skeleton, "number-field-Q")
        gaps.append(
            {
                "skeleton": skeleton,
                "missing_roles": missing,
                "extension": ask(kernel, gw, gq),
                "status": "O (what a successor world would have to supply)",
            }
        )
    out["role_gaps"] = gaps
    return out
