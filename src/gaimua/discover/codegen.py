"""The atom DSL and the code gate (plan v18 §3.3, X2): engine-general.

G-code writes **one Python function** for a meta-obstacle of M1. The gate admits it only when:
1. **syntax** — the code parses and defines exactly the requested function, with the requested parameter names;
2. **safety** — no import other than `re` and `math`, no `exec`/`eval`/`open`/`compile`/`__import__`, no dunder
   attribute, no global or nonlocal statement;
3. **behaviour** — the caller's test (the M1 intervention on the recorded failures) passes with the function in place.

`ask(gen, task)` builds the prompt from the task (the legacy function's source, the meta-obstacle's finding, the
helpers in scope and their signatures), samples candidates and returns the first admitted one with the record of
every candidate. The admitted function is recorded in `out/m5/rsl/codegen.json` with its source, the obstacle and the
test result; its provenance is the engine (G-code is a local generator called by the meta layer).
"""

from __future__ import annotations

import ast
import json
import re
from collections.abc import Callable
from pathlib import Path
from typing import Any

from gaimua.trace import implements

ROOT = Path(__file__).resolve().parents[4]
STORE = ROOT / "out" / "m5" / "rsl" / "codegen.json"
PROMPT = """You repair one Python function of a theorem-proving engine.

The current function:
```python
{legacy}
```

The engine's reflection layer recorded this failure (a meta-obstacle):
```json
{obstacle}
```

Goal: {goal}

Helpers already in scope (do not redefine them):
{helpers}

Write the corrected function `{call}`. Only `re` and `math` may be imported. Return only one ```python block with the
function."""
RETRY = """The previous attempt failed: {feedback}
Return a corrected function in one ```python block."""
FORBIDDEN_CALLS = {
    "exec",
    "eval",
    "open",
    "compile",
    "__import__",
    "globals",
    "locals",
    "vars",
    "input",
    "exit",
    "quit",
    "breakpoint",
    "setattr",
    "delattr",
    "getattr",
}
ALLOWED_IMPORTS = {"re", "math"}


@implements("GM-MAT-008")
def check_source(src: str, name: str, params: list[str]) -> tuple[bool, str]:
    try:
        tree = ast.parse(src)
    except SyntaxError as ex:
        return False, f"syntax: {ex}"
    fns = [n for n in tree.body if isinstance(n, ast.FunctionDef)]
    if [f.name for f in fns] != [name]:
        return False, f"must define exactly one function {name}"
    if [a.arg for a in fns[0].args.args] != params:
        return False, f"parameters must be {params}"
    for node in ast.walk(tree):
        if isinstance(node, (ast.Import, ast.ImportFrom)):
            mods = [a.name for a in node.names] if isinstance(node, ast.Import) else [node.module or ""]
            if any(m.split(".")[0] not in ALLOWED_IMPORTS for m in mods):
                return False, f"import not allowed: {mods}"
        if isinstance(node, (ast.Global, ast.Nonlocal)):
            return False, "global/nonlocal not allowed"
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id in FORBIDDEN_CALLS:
            return False, f"call not allowed: {node.func.id}"
        if isinstance(node, ast.Attribute) and node.attr.startswith("__"):
            return False, "dunder attribute not allowed"
    for n in tree.body:
        if not isinstance(n, (ast.FunctionDef, ast.Import, ast.ImportFrom)):
            return False, "only imports and the function at top level"
    return True, "ok"


def load(src: str, name: str, scope: dict[str, Any]) -> Callable[..., Any]:
    import math  # noqa: PLC0415

    ns: dict[str, Any] = {"re": re, "math": math, **scope}
    code = compile(src, f"<G-code:{name}>", "exec")
    exec(code, ns)  # noqa: S102 — the source passed check_source
    return ns[name]


def extract_code(text: str) -> str | None:
    blocks = re.findall(r"```(?:python)?\n(.*?)```", text, re.S)
    return blocks[-1] if blocks else None


def ask(
    gen: Any, task: dict[str, Any], test: Callable[[Callable[..., Any]], dict[str, Any]], n: int = 4, rounds: int = 2
) -> dict[str, Any]:
    """task: name, params, legacy (source), obstacle (dict), helpers (name → signature/doc), goal (text)."""
    helpers = "\n".join(f"- {k}: {v}" for k, v in task.get("helpers", {}).items())
    base = PROMPT.format(
        legacy=task["legacy"],
        goal=task["goal"],
        helpers=helpers or "- none",
        obstacle=json.dumps(task["obstacle"], ensure_ascii=False, indent=1)[:2500],
        call=f"{task['name']}({', '.join(task['params'])})",
    )
    record: list[dict[str, Any]] = []
    msgs = [{"role": "user", "content": base}]
    for rnd in range(rounds):
        outs = gen.chat(msgs, n=n, temperature=0.4, max_tokens=1500, seed=31 + rnd)
        feedback = None
        failed_src = None
        for o in outs:
            src = extract_code(o)
            if src is None:
                record.append({"round": rnd, "outcome": "no code block"})
                continue
            ok, why = check_source(src, task["name"], task["params"])
            if not ok:
                record.append({"round": rnd, "outcome": "gate: " + why})
                feedback = feedback or why
                continue
            try:
                fn = load(src, task["name"], task.get("scope", {}))
                res = test(fn)
            except Exception as ex:
                res = {"pass": False, "error": repr(ex)[:300]}
            record.append(
                {
                    "round": rnd,
                    "outcome": "test pass" if res.get("pass") else "test fail",
                    "result": {k: v for k, v in res.items() if k != "pass"},
                }
            )
            if res.get("pass"):
                entry = {
                    "name": task["name"],
                    "source": src,
                    "obstacle": task["obstacle"],
                    "test": res,
                    "attempts": record,
                }
                _save(entry)
                return {"admitted": True, **entry}
            if feedback is None:
                feedback = json.dumps({k: v for k, v in res.items() if k != "pass"}, default=str)[:1500]
                failed_src = src
        if feedback:
            prev = f"```python\n{failed_src}\n```" if failed_src else "(previous attempt)"
            msgs = [
                msgs[0],
                {"role": "assistant", "content": prev},
                {"role": "user", "content": RETRY.format(feedback=feedback)},
            ]
    return {"admitted": False, "name": task["name"], "attempts": record}


def _save(entry: dict[str, Any]) -> None:
    STORE.parent.mkdir(parents=True, exist_ok=True)
    old = json.loads(STORE.read_text("utf-8")) if STORE.exists() else []
    old = [e for e in old if e["name"] != entry["name"]] + [entry]
    STORE.write_bytes((json.dumps(old, ensure_ascii=False, indent=1, default=str) + "\n").encode("utf-8"))


__all__ = ["ALLOWED_IMPORTS", "ask", "check_source", "extract_code", "load"]
