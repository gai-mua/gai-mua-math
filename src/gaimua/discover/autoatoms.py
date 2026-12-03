"""Atoms with execution-inferred signatures and grounded synthesis (plan v18 §3.3 X2, M3 v2): engine-general.

v17 synthesized over atom signatures written by R3. Here a signature is **inferred by executing** the function:
* the pool is every public function of the given modules (minus a mask of composite functions that implement a
  withheld channel), plus the arithmetic operations of the engine (`mul`, `sqf`, `det`, field access, list head);
* starting from root values (a family member, a family parameter), every function is applied to every value it
  accepts (it accepts a value when the call returns without error); each result gets a **structural label** read
  from the value itself (number, square-free integer, n×n matrix, list of matrices, record with keys …);
* values are expressions over the roots, kept up to a depth bound and a width bound per label;
* **grounding**: an expression is kept when, evaluated on every sample member, it equals the target value supplied
  by a theorem-level reference (here the rank-one law of the kernel on the generic members). Constant expressions
  are refused (a target with variation is required).

Nothing is told which composition is wanted. The found expression is returned with its evaluation record.
"""

from __future__ import annotations

import inspect
from collections.abc import Callable
from fractions import Fraction as F
from typing import Any

Expr = tuple[Any, ...]


def label(v: Any) -> str | None:
    if isinstance(v, bool):
        return "bool"
    if isinstance(v, int):
        return "int"
    if isinstance(v, F):
        return "rational"
    if isinstance(v, float):
        return None
    if isinstance(v, dict):
        return "record"
    if isinstance(v, list) and v and all(isinstance(r, list) for r in v):
        if all(len(r) == len(v) for r in v):
            return f"matrix{len(v)}"
        if all(isinstance(r, list) and r and isinstance(r[0], list) for r in v):
            return "list-of-matrices"
        return None
    if isinstance(v, list) and v and all(isinstance(x, (int, F)) for x in v):
        return f"vector{len(v)}"
    return None


def pool(modules: list[Any], mask: set[str]) -> dict[str, Callable[..., Any]]:
    out = {}
    for m in modules:
        for name, fn in inspect.getmembers(m, inspect.isfunction):
            if name.startswith("_") or name in mask or fn.__module__ != m.__name__:
                continue
            ps = [p for p in inspect.signature(fn).parameters.values() if p.kind == p.POSITIONAL_OR_KEYWORD]
            required = [p for p in ps if p.default is inspect.Parameter.empty]
            if len(required) <= 1 and ps:  # called with one value
                out[f"{m.__name__.rsplit('.', 1)[-1]}.{name}"] = fn
    return out


def evaluate(
    e: Expr,
    roots: dict[str, Any],
    fns: dict[str, Callable[..., Any]],
    ops: dict[str, Callable[..., Any]],
    memo: dict[str, Any] | None = None,
) -> Any:
    key = None
    if memo is not None:
        key = show(e)
        if key in memo:
            return memo[key]
    kind = e[0]
    if kind == "root":
        v = roots[e[1]]
    elif kind == "get":
        v = evaluate(e[1], roots, fns, ops, memo)[e[2]]
    elif kind == "head":
        v = evaluate(e[1], roots, fns, ops, memo)[0]
    elif kind == "fn":
        v = fns[e[1]](*[evaluate(a, roots, fns, ops, memo) for a in e[2]])
    elif kind == "op":
        v = ops[e[1]](*[evaluate(a, roots, fns, ops, memo) for a in e[2]])
    else:
        raise ValueError(kind)
    if memo is not None and key is not None:
        memo[key] = v
    return v


def show(e: Expr) -> str:
    if e[0] == "root":
        return e[1]
    if e[0] == "get":
        return f"{show(e[1])}[{e[2]!r}]"
    if e[0] == "head":
        return f"{show(e[1])}[0]"
    return f"{e[1]}(" + ", ".join(show(a) for a in e[2]) + ")"


def _small(v: Any, bound: int) -> bool:
    """Resource guard: library functions are not called on integers beyond `bound` (a cyclotomic polynomial of a
    trace value of size 10⁷ would never return)."""
    if isinstance(v, bool):
        return True
    if isinstance(v, int):
        return abs(v) <= bound
    if isinstance(v, F):
        return abs(v.numerator) <= bound and v.denominator <= bound
    return True


def enumerate_values(
    roots: dict[str, Any],
    fns: dict[str, Callable[..., Any]],
    ops: dict[str, Callable[..., Any]],
    depth: int = 6,
    width: int = 200,
    max_arg: int = 10**4,
) -> list[tuple[Expr, Any, str]]:
    """Program shape: chains of unary steps (functions, field access, list head, unary operations) up to `depth`,
    then one binary operation over the numeric values, then the unary operations once more."""
    vals: list[tuple[Expr, Any, str]] = []
    for k, v in roots.items():
        vals.append((("root", k), v, label(v) or "root"))
    seen = {show(e) for e, _, _ in vals}

    def add(bucket: list[tuple[Expr, Any, str]], e: Expr, v: Any) -> None:
        lb = label(v)
        s2 = show(e)
        if lb is None or s2 in seen or len(vals) + len(bucket) >= width:
            return
        seen.add(s2)
        bucket.append((e, v, lb))

    def unary(frontier: list[tuple[Expr, Any, str]]) -> list[tuple[Expr, Any, str]]:
        new: list[tuple[Expr, Any, str]] = []
        for e, v, lb in frontier:
            if lb == "record":
                for k2, v2 in v.items():
                    if isinstance(k2, str):
                        add(new, ("get", e, k2), v2)
            if lb == "list-of-matrices":
                add(new, ("head", e), v[0])
            for name, fn in fns.items():
                if not _small(v, max_arg):
                    break
                try:
                    add(new, ("fn", name, (e,)), fn(v))
                except Exception:  # noqa: S112
                    continue
            for name, op in ops.items():
                if op.__code__.co_argcount == 1:
                    try:
                        add(new, ("op", name, (e,)), op(v))
                    except Exception:  # noqa: S112
                        continue
        return new

    frontier = list(vals)
    for _ in range(depth):
        frontier = unary(frontier)
        if not frontier:
            break
        vals += frontier
    nums = [(e, v) for e, v, lb in vals if lb in ("int", "rational")]
    binary: list[tuple[Expr, Any, str]] = []
    width2 = width + len(nums) * len(nums) * len(ops)
    for name, op in ops.items():
        if op.__code__.co_argcount != 2:
            continue
        for i in range(len(nums)):
            for j in range(i, len(nums)):
                try:
                    v = op(nums[i][1], nums[j][1])
                except Exception:  # noqa: S112
                    continue
                e = ("op", name, (nums[i][0], nums[j][0]))
                lb = label(v)
                if lb and len(vals) + len(binary) < width2:
                    binary.append((e, v, lb))
    vals += binary
    post: list[tuple[Expr, Any, str]] = []
    for e, v, lb in binary:  # noqa: B007
        for name, op in ops.items():
            if op.__code__.co_argcount == 1:
                try:
                    post.append((("op", name, (e,)), op(v), label(op(v)) or ""))
                except Exception:  # noqa: S112
                    continue
    vals += [x for x in post if x[2]]
    return vals


def ground(
    vals: list[tuple[Expr, Any, str]],
    samples: list[dict[str, Any]],
    target: Callable[[dict[str, Any]], Any],
    fns: dict[str, Callable[..., Any]],
    ops: dict[str, Callable[..., Any]],
    label_of_target: str = "int",
) -> list[dict[str, Any]]:
    tv = [target(s) for s in samples]
    memos: list[dict[str, Any]] = [{} for _ in samples]
    if len(set(map(str, tv))) < 2:
        raise ValueError("the grounding target must vary over the samples")
    hits = []
    for e, _, lb in vals:
        if lb != label_of_target:
            continue
        ok = True
        outs = []
        for s, t, memo in zip(samples, tv, memos, strict=True):
            try:
                v = evaluate(e, s, fns, ops, memo)
            except Exception:
                ok = False
                break
            outs.append(v)
            if v != t:
                ok = False
                break
        if ok and len(set(map(str, outs))) >= 2:
            hits.append({"expr": show(e), "tree": e, "samples": len(samples)})
    hits.sort(key=lambda h: len(h["expr"]))
    return hits


__all__ = ["enumerate_values", "evaluate", "ground", "label", "pool", "show"]
