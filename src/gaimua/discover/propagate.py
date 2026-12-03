"""The propagation move (E87, plan v16.2 Z2; S8): invariant invention (T11) composed with deformation (T04).
Engine-general.

An undecided leaf at one member of a family is often a block invariant of a structure that exists over the whole
family. The move:
1. **experiment** — on the members where the leaf's quantity q is decided (by a theorem-level channel), and for every
   computable feature F offered by the domain (block invariants of the other blocks, fields of the data), compute the
   square class of q·F^e for e ∈ {0, 1};
2. **invent** — keep the combinations whose square class is constant on the training members and on the held-out
   members (a family invariant). The simplest one is the invented invariant I = q·F^e;
3. **ground** — an invariant of the family object over a connected base is locally constant; the bridge is retrieved
   from the mined thinking moves (a statement whose hypotheses mention connectedness or continuity and whose
   conclusion is a constancy); the move records which bridge it used;
4. **propagate** — at the undecided member, q ≡ I·F^{−e}, computed from the member's own data.

`invent(...)` returns the laws; `channel(...)` returns a `channels.Channel` that decides leaves of the given kind at a
member from the invented invariant. The domain supplies only: the decided quantity on decided members, the features,
and the map from the propagated value to the leaf value.
"""

from __future__ import annotations

from collections.abc import Callable
from fractions import Fraction as F
from typing import Any

from gaimua.discover.channels import Channel


def sqf(x: F) -> int:
    n = x.numerator * x.denominator
    s = -1 if n < 0 else 1
    n = abs(n)
    out, d = 1, 2
    while d * d <= n:
        while n % (d * d) == 0:
            n //= d * d
        if n % d == 0:
            out *= d
            n //= d
        d += 1
    return s * out * n


def invent(
    rows: list[dict[str, Any]],
    q: Callable[[dict[str, Any]], F | None],
    features: dict[str, Callable[[dict[str, Any]], F | None]],
    train: Callable[[dict[str, Any]], bool],
) -> dict[str, Any]:
    dec = [(r, q(r)) for r in rows]
    dec = [(r, v) for r, v in dec if v is not None and v != 0]
    laws = []
    cands = [("1", lambda r: F(1))] + list(features.items())
    for name, f in cands:
        vals_tr, vals_ho, ok = set(), set(), True
        for r, v in dec:
            x = f(r)
            if x is None or x == 0:
                ok = False
                break
            c = sqf(v * x)
            (vals_tr if train(r) else vals_ho).add(c)
        if ok and len(vals_tr) == 1 and vals_ho <= vals_tr:
            laws.append(
                {
                    "feature": name,
                    "invariant": f"sqclass(q · {name})" if name != "1" else "sqclass(q)",
                    "value": vals_tr.pop(),
                    "members": len(dec),
                    "held_out": sum(1 for r, _ in dec if not train(r)),
                }
            )
    laws.sort(key=lambda x: (x["feature"] != "1", len(x["feature"])))
    return {"decided_members": len(dec), "laws": laws}


def groundable(law: dict[str, Any], kinds: dict[str, str]) -> bool:
    """A law is groundable when its invariant is an invariant of the whole object: the feature is the same kind of
    block invariant on the complement (discriminants multiply over orthogonal sums), or there is no feature."""
    k = kinds.get(law["feature"], "")
    return k.startswith("block-invariant:disc:complement")


def ground(mined: dict[str, Any]) -> dict[str, Any] | None:
    """A constancy bridge among the mined moves: a statement that mentions connectedness and concludes an equality
    or a uniform property (the more of: a connectedness token, a constancy word in the name, research library)."""
    from gaimua.discover import seeds as SE  # noqa: PLC0415

    q = SE.load("propagate-bridge-query") or {}
    must, prefer = q.get("must", []), q.get("prefer", [])
    if not must:
        return None
    best, bs = None, 0.0
    for f in mined["families"]:
        for name, tk in f.get("member_tokens", {}).items():
            short = name.split(".")[-1]
            hit = any(m in t for m in must for t in tk)
            sc = 2.0 * hit + 1.0 * any(w in short for w in prefer)
            sc += 0.5 * (not name.startswith("Mathlib"))
            if hit and sc > bs:
                best, bs = {"bridge": name, "family": f["name"], "score": sc}, sc
    return best


def channel(
    law: dict[str, Any],
    features: dict[str, Callable[[dict[str, Any]], F | None]],
    acts_on_kind: str,
    to_leaf: Callable[[int], Any],
    bridge: dict[str, Any] | None,
    cid: str = "propagate",
) -> Channel:
    f = features.get(law["feature"], lambda r: F(1))

    def run(leaf: Any, ctx: dict[str, Any]) -> dict[str, Any]:
        x = f(ctx["row"])
        if x is None or x == 0:
            return {"nothing": f"feature {law['feature']} undefined at this member"}
        qv = sqf(F(law["value"]) / x)
        ctx.setdefault("propagated", {})[acts_on_kind] = qv
        if bridge is None:
            return {"nothing": "no constancy bridge retrieved"}
        return {
            "decided": to_leaf(qv),
            "reason": (
                f"invented family invariant {law['invariant']} ≡ {law['value']} (constant on "
                f"{law['members']} decided members, {law['held_out']} held out); an invariant of the family "
                f"object is locally constant over the connected base (bridge {bridge['bridge']}, mined "
                f"family '{bridge['family']}'); here q ≡ {qv}"
            ),
            "status": "Lit",
        }

    return Channel(cid, lambda lf, c: lf.kind == acts_on_kind, run, 0.8, "propagate")


__all__ = ["channel", "ground", "groundable", "invent", "sqf"]
