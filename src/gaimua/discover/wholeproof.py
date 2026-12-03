"""Whole-proof generation with retrieval and self-correction (plan v18 §3.2, X1): engine-general.

For a masked target, the prompt is a Lean file the model completes: the `open` lines of the target's environment, the
statements of the retrieved environment theorems and of the definitions they and the target use (as comments: the
names exist in the kernel's environment), then the target theorem with `:= by sorry` removed. G-proof writes a plan
and a proof; the proof is cut from its last Lean block, the binders are introduced, and the kernel checks it in the
masked environment. A rejection is returned to the model with the kernel's message for one round of correction.
Masked names may not appear in an accepted proof.
"""

from __future__ import annotations

import re
from pathlib import Path
from typing import Any

from gaimua.discover import declindex as DI
from gaimua.discover import proofsynth as PS

INSTR = (
    "Before producing the Lean 4 code to formally prove the given theorem, provide a detailed proof plan "
    "outlining the main proof steps and strategies.\nThe plan should highlight key ideas, intermediate lemmas, "
    "and proof structures that will guide the construction of the final formal proof."
)


def definitions(names: set[str], files: list[Path]) -> list[str]:
    out = []
    for f in files:
        txt = f.read_text("utf-8")
        for m in re.finditer(r"^(?:noncomputable )?def\s+(\S+)([^\n]*(?:\n(?!\n)[^\n]*){0,6})", txt, re.M):
            if m.group(1).split(".")[-1] in names:
                out.append("def " + m.group(1) + m.group(2).split(":=")[0].rstrip() + " := …")
    return out[:12]


def prompt(
    target: dict[str, Any],
    index: DI.Index,
    masked: set[str],
    opens: list[str],
    extra_facts: list[str],
    env_files: list[Path],
    k: int = 14,
) -> str:
    stmt = PS.to_statement(target["signature"])
    near = index.retrieve(stmt, k, masked)
    used = DI.consts(target["signature"]) | {c for d in near for c in d["ca"]}
    defs = definitions(used, env_files)
    lines = ["import Mathlib", "import GaiMua", ""] + ([f"open {' '.join(opens)}", ""] if opens else [])
    if defs:
        lines += ["-- Definitions in scope:"] + [f"-- {d}" for d in defs] + [""]
    lines += ["-- Theorems in scope (use them by name):"]
    lines += [f"-- theorem {d['name']} {d['signature']}" for d in near]
    lines += [f"-- {x}" for x in extra_facts]
    lines += ["", f"theorem {target['name']} {target['signature']} := by", "  sorry"]
    body = "\n".join(lines)
    return f"Complete the following Lean 4 code:\n\n```lean4\n{body}\n```\n\n{INSTR}"


def extract(text: str, name: str) -> str | None:
    blocks = re.findall(r"```(?:lean4|lean)?\n(.*?)```", text, re.S)
    for b in reversed(blocks):
        m = re.search(rf"theorem\s+{re.escape(name)}\b", b)
        if not m:
            continue
        rest = b[m.end() :]
        depth, i = 0, 0
        while i < len(rest) - 1:
            ch = rest[i]
            if ch in "([{⦃⟨":
                depth += 1
            elif ch in ")]}⦄⟩":
                depth -= 1
            elif depth == 0 and rest.startswith(":=", i):
                proof = rest[i + 2 :]
                nxt = re.search(r"^(theorem|lemma|example|end)\b", proof, re.M)
                if nxt:
                    proof = proof[: nxt.start()]
                return proof.strip()
            i += 1
    return None


def as_check(target: dict[str, Any], proof: str) -> str:
    """The model proves the theorem with its binders in context; the kernel checks `∀ binders, T`: introduce them."""
    names = PS.binder_names(target["signature"])
    p = proof.strip()
    if p.startswith("by"):
        body = p[2:].strip("\n")
        lines = body.split("\n")
        ind = min((len(ln) - len(ln.lstrip()) for ln in lines if ln.strip()), default=0)
        lines = [ln[ind:] for ln in lines]
    else:
        lines = [f"exact ({p})"]
    if names:
        lines = ["intro " + " ".join(names)] + lines
    return "by\n" + "\n".join("  " + ln for ln in lines)


def attempt(
    gen: Any,
    target: dict[str, Any],
    kcheck: Any,
    opens: list[str],
    masked: set[str],
    index: DI.Index,
    env_files: list[Path],
    n: int = 4,
    extra_facts: list[str] | None = None,
    correct: int = 1,
    max_tokens: int = 7000,
) -> dict[str, Any]:
    stmt = PS.to_statement(target["signature"])
    pr = prompt(target, index, masked, opens, extra_facts or [], env_files)
    tried: list[dict[str, Any]] = []
    msgs = [{"role": "user", "content": pr}]
    outs = gen.chat(msgs, n=n, temperature=0.8, max_tokens=max_tokens)
    fails: list[tuple[str, str, str]] = []
    for i, o in enumerate(outs):
        pf = extract(o, target["name"])
        if pf is None:
            tried.append({"sample": i, "outcome": "no proof block"})
            continue
        if any(re.search(rf"\b{re.escape(m)}\b", pf) for m in masked):
            tried.append({"sample": i, "outcome": "refused: names a masked theorem"})
            continue
        full = as_check(target, pf)
        r = kcheck(stmt, full, opens)
        tried.append({"sample": i, "outcome": r.get("tag")})
        if r.get("tag") == "Success":
            return {"proved": True, "proof": full, "by": f"G-proof sample {i}", "tried": tried}
        fails.append((o, pf, r.get("detail", "")))
    for rnd in range(correct):
        for j, (o, pf, err) in enumerate(fails[:2]):  # noqa: B007
            msgs2 = msgs + [
                {"role": "assistant", "content": o[-6000:]},
                {
                    "role": "user",
                    "content": "The proof failed in Lean 4 with this error:\n"
                    + err[:1500]
                    + "\nRevise the proof. Give the complete corrected theorem in one ```lean4 block.",
                },
            ]
            outs2 = gen.chat(msgs2, n=2, temperature=0.6, max_tokens=max_tokens, seed=100 + j)
            for o2 in outs2:
                pf2 = extract(o2, target["name"])
                if pf2 is None or any(re.search(rf"\b{re.escape(m)}\b", pf2) for m in masked):
                    tried.append({"correction": rnd, "outcome": "no usable block"})
                    continue
                full = as_check(target, pf2)
                r = kcheck(stmt, full, opens)
                tried.append({"correction": rnd, "outcome": r.get("tag")})
                if r.get("tag") == "Success":
                    return {"proved": True, "proof": full, "by": "G-proof correction", "tried": tried}
    return {"proved": False, "tried": tried, "last_errors": [f[2][:400] for f in fails[:3]]}


__all__ = ["as_check", "attempt", "definitions", "extract", "prompt"]
