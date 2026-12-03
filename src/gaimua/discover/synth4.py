"""Proof synthesis v4 (plan v19 §3.1, v19.1; D81, D82): engine-general.

v18 generated whole proofs and threw away every rejected one. M1 named the causes: names the environment does not
have, proofs cut short, and long proofs that are right in outline and wrong in one step. v4 keeps the model's proof and
repairs it step by step.

* **Names.** The prompt lists the premises the kernel ranks for the statement (`index.premises`: names that exist in
  the environment, masked ones absent). An unknown name in a proof is replaced by the kernel's `index.resolve`
  candidates.
* **Examples.** The most similar statement–proof pairs of the library and of the grh-lean corpus (Apache-2.0, D81),
  with a leakage guard: a masked theorem, or any proof sharing ≥ 40% of its token 4-grams with a masked proof, is
  never shown.
* **Localisation.** A proof is cut into top-level steps and all its prefixes run at once (`tactic.step`); the first
  failing step is found. A failing `have h : T` is a subgoal: closers first; then (phase S, with the step model) the
  step search on `have h : T; swap; · sorry`, where the main goal is admitted only inside that search. A failing last
  step is replaced by closers or searched from its prefix.
* **Correction.** The model gets the failing step, Lean's message and the goal before it, for up to three rounds.
* **Cache.** A proof accepted for (statement, environment, masked set) can be reused after one kernel check; the
  standards are measured with the cache off.

Nothing here is trusted: the kernel's `check` of the assembled proof decides, and a proof naming a masked theorem is
refused.
"""

from __future__ import annotations

import hashlib
import json
import math
import re
from collections import Counter
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from gaimua.discover import proofsynth as PS
from gaimua.trace import implements

ROOT = Path(__file__).resolve().parents[4]
CORPUS = ROOT / "RH" / "analysis-grh"
CACHE = ROOT / "out" / "m5" / "rsl" / "synth4-cache.json"
UNKNOWN = re.compile("[Uu]nknown (?:identifier|constant) [`'‘]([^`'’\\s]+)[`'’]")
TOKEN = re.compile(r"[A-Za-zα-ωχℓ_][\w.'₀-₉]*|\S")


def closers() -> list[str]:
    from gaimua.discover import seeds as SE  # noqa: PLC0415

    return list(SE.load("synth4-closers", []))


# ---------------------------------------------------------------------------------------------- proof text


def _depth_cut(s: str, sym: str) -> int:
    """Index of the first `sym` at bracket depth 0, or -1."""
    depth = 0
    for i, ch in enumerate(s):
        if ch in "([{⦃⟨":
            depth += 1
        elif ch in ")]}⦄⟩":
            depth -= 1
        elif depth == 0 and s.startswith(sym, i):
            return i
    return -1


def steps_of(proof: str) -> list[str]:
    """The top-level tactic steps of a `by` block (continuation lines stay with their step; comments dropped)."""
    p = proof.strip()
    if p.startswith("by"):
        p = p[2:]
    lines = [ln.rstrip() for ln in p.split("\n")]
    lines = [ln for ln in lines if ln.strip() and not ln.strip().startswith("--")]
    if not lines:
        return []
    if lines[0].strip() and not lines[0].startswith((" ", "\t")) and len(lines) > 1:
        first, rest = [lines[0].strip()], lines[1:]
    else:
        first, rest = [], lines
    base = min((len(ln) - len(ln.lstrip()) for ln in rest), default=0)
    out: list[list[str]] = [[x] for x in first]
    for ln in rest:
        ind = len(ln) - len(ln.lstrip())
        body = ln[base:] if ind >= base else ln.lstrip()
        cont = ind > base or body.lstrip().startswith(("<;>", "|", ")", "]", "⟩"))
        if cont and out:
            out[-1].append(body)
        else:
            out.append([body])
    steps = []
    for blk in out:
        txt = "\n".join(blk)
        for part in _split_semis(txt) if "\n" not in txt and not txt.lstrip().startswith("·") else [txt]:
            steps.append(part)
    return [s for s in steps if s.strip()]


def _split_semis(line: str) -> list[str]:
    """`a; b` on one line at depth 0 → two steps (`<;>` is kept)."""
    out, depth, cur, i = [], 0, "", 0
    while i < len(line):
        ch = line[i]
        if ch in "([{⦃⟨":
            depth += 1
        elif ch in ")]}⦄⟩":
            depth -= 1
        if depth == 0 and ch == ";" and not line.startswith("<;>", max(0, i - 1)) and line[i - 1 : i] != "<":
            out.append(cur.strip())
            cur = ""
            i += 1
            continue
        cur += ch
        i += 1
    if cur.strip():
        out.append(cur.strip())
    return out


def have_header(step: str) -> str | None:
    """`have h : T := …` / `obtain ⟨…⟩ : T := …` → the header `have h : T` (the step without its proof)."""
    s = step.strip()
    if not s.startswith(("have ", "have:", "obtain ")):
        return None
    k = _depth_cut(s, ":=")
    head = s[:k].rstrip() if k >= 0 else s
    if _depth_cut(head, ":") < 0:
        return None
    return head


def intro_names(sig: str) -> list[str]:
    """The names to `intro` for `∀ binders, C`: one per bound variable, `_` for an anonymous instance binder (so
    the names stay aligned with the binders, unlike `binder_names`, which skips them)."""
    out: list[str] = []
    depth, start = 0, -1
    for k, ch in enumerate(sig):
        if ch in "([{⦃":
            if depth == 0:
                start = k + 1
            depth += 1
        elif ch in ")]}⦄":
            depth -= 1
            if depth == 0 and start >= 0:
                inner = sig[start:k]
                cut = _depth_cut(inner, ":")
                if cut > 0:
                    out += inner[:cut].split()
                elif sig[start - 1] == "[":
                    out.append("_")
                start = -1
        elif ch == ":" and depth == 0:
            break
    return out


def intro_of(sig: str) -> list[str]:
    names = intro_names(sig)
    return ["intro " + " ".join(names)] if names else []


def assemble(steps: list[str]) -> str:
    return "by\n" + "\n".join("  " + ln for t in steps for ln in t.split("\n"))


def indent(t: str, n: int = 2) -> str:
    return "\n".join(" " * n + ln for ln in t.split("\n"))


# ---------------------------------------------------------------------------------------------- examples


def _grams(text: str, n: int = 4) -> set[tuple[str, ...]]:
    toks = TOKEN.findall(re.sub(r"--[^\n]*", "", text))
    return {tuple(toks[i : i + n]) for i in range(max(0, len(toks) - n + 1))}


@dataclass
class Examples:
    """Statement–proof pairs, retrieved by the identifiers of the statement (tf–idf cosine)."""

    rows: list[dict[str, Any]] = field(default_factory=list[dict[str, Any]])
    df: Counter[str] = field(default_factory=Counter[str])

    @classmethod
    def load(cls, library: list[dict[str, Any]], corpus: bool = True, max_lines: int = 30) -> Examples:
        rows = [
            {"name": x["name"], "signature": x["signature"], "proof": x["proof"], "src": f"lib:{x['file']}"}
            for x in library
        ]
        if corpus:
            for fn in ("corpus-grh.jsonl",):
                f = CORPUS / fn
                if f.exists():
                    for ln in f.read_text("utf-8").splitlines():
                        r = json.loads(ln)
                        if r["proof"].count("\n") < max_lines and r["signature"].count("(") >= 1:
                            rows.append(
                                {
                                    "name": r["name"],
                                    "signature": r["signature"],
                                    "proof": r["proof"],
                                    "src": f"grh:{r['file']}",
                                }
                            )
        ex = cls(rows)
        for r in rows:
            r["tok"] = Counter(t for t in TOKEN.findall(r["signature"]) if len(t) > 1)
            ex.df.update(set(r["tok"]))
        return ex

    def guard(self, masked_proofs: list[str], limit: float = 0.4) -> int:
        """Drop every row whose proof shares ≥ `limit` of its 4-grams with a masked proof (or the converse)."""
        mg = [_grams(p) for p in masked_proofs if p.strip()]
        keep, dropped = [], 0
        for r in self.rows:
            g = _grams(r["proof"])
            bad = any(g and m and (len(g & m) / len(g) >= limit or len(g & m) / len(m) >= limit) for m in mg)
            if bad:
                dropped += 1
            else:
                keep.append(r)
        self.rows = keep
        return dropped

    def retrieve(self, signature: str, k: int, masked: set[str], prefer: str = "") -> list[dict[str, Any]]:
        q = Counter(t for t in TOKEN.findall(signature) if len(t) > 1)
        n = len(self.rows) or 1

        def w(t: str) -> float:
            return math.log(1 + n / (1 + self.df.get(t, 0)))

        qn = math.sqrt(sum((c * w(t)) ** 2 for t, c in q.items())) or 1.0
        scored = []
        for r in self.rows:
            if r["name"].split(".")[-1] in masked:
                continue
            dot = sum(c * r["tok"].get(t, 0) * w(t) ** 2 for t, c in q.items())
            if dot <= 0:
                continue
            rn = math.sqrt(sum((c * w(t)) ** 2 for t, c in r["tok"].items())) or 1.0
            s = dot / (qn * rn) + (0.05 if prefer and r["src"].startswith(prefer) else 0.0)
            scored.append((s, r))
        scored.sort(key=lambda x: -x[0])
        return [r for _, r in scored[:k]]


# ---------------------------------------------------------------------------------------------- the context


@dataclass
class Ctx:
    """What a synthesis needs from its cycle: the kernel (check, step, premises, resolve), the masked set, examples."""

    kcheck: Any  # (statement, proof, opens) -> {"tag", "detail"}
    step_many: Any  # (statement, [prefix], opens) -> [outcome]
    premises: Any = None  # (statement, opens, k) -> [{"name", "signature"}]
    resolve: Any = None  # ([names]) -> {name: [candidates]}
    masked: set[str] = field(default_factory=set[str])
    examples: Examples | None = None
    log: list[dict[str, Any]] = field(default_factory=list[dict[str, Any]])
    calls: int = 0


def _kind(o: dict[str, Any]) -> tuple[str, dict[str, Any]]:
    v = o.get("value") or {}
    return (str(v.get("step")) if o.get("tag") == "Success" else str(o.get("tag"))), v


@implements("GM-MAT-009")
def _names_masked(text: str, masked: set[str]) -> bool:
    return any(re.search(rf"(?<![\w.']){re.escape(m)}(?![\w'])", text) for m in masked)


# ---------------------------------------------------------------------------------------------- repair


@dataclass
class Repair:
    steps: list[str]
    subgoals: list[dict[str, Any]]
    closed: bool
    first_error: dict[str, Any] | None = None
    renamed: list[tuple[str, str]] = field(default_factory=list[tuple[str, str]])


def binder_patterns() -> list[str]:
    from gaimua.discover import seeds as SE  # noqa: PLC0415

    return list(SE.load("synth4-binder-patterns", []))


def local_names(steps: list[str]) -> set[str]:
    """Names bound inside the proof text (hypotheses and variables introduced by its steps)."""
    out: set[str] = set()
    for st in steps:
        for pat in binder_patterns():
            for m in re.finditer(pat, st):
                out.update(x for x in re.split(r"[\s,|⟨⟩()]+", m.group(1)) if x and x not in ("_", "rfl"))
    return out


def _looks_local(name: str) -> bool:
    """A hypothesis-like name (h, h₁, h1, hab, this, ih …): never sent to the global resolver."""
    return "." not in name and bool(re.fullmatch(r"(h|H|ih|hx|hy|this)[\w'₀-₉]*", name)) and len(name) <= 8


def inner_steps(step: str) -> list[str] | None:
    """A structured step as a flat list: `have h : T := by <block>` → [`have h : T`, *block]; a bullet
    `· <block>` → block. The flat form is valid Lean: `have h : T` without a value puts T first among the goals."""
    s = step.strip()
    head = have_header(s)
    if head is not None:
        k = _depth_cut(s, ":=")
        rest = s[k + 2 :].strip() if k >= 0 else ""
        if rest == "?_":  # already flat
            return None
        if rest.startswith("by"):
            body = steps_of(rest)
            return [f"{head} := ?_", "rotate_left", *body] if body else None
        if rest and "\n" not in rest:
            return [f"{head} := ?_", "rotate_left", f"exact {rest}"]
        return None
    if s.startswith("·"):
        lines = s[1:].split("\n")
        rest = lines[1:]
        base = min((len(ln) - len(ln.lstrip()) for ln in rest if ln.strip()), default=0)
        txt = "\n".join([lines[0].strip(), *[ln[base:] for ln in rest]])
        out = steps_of("by\n" + "\n".join("  " + ln for ln in txt.split("\n")))
        return out or None
    return None


def _ngoals(o: dict[str, Any] | None) -> int | None:
    if o is None:
        return None
    k, v = _kind(o)
    if k == "NoGoals":
        return 0
    if k == "Goals" and not v.get("errors"):
        return len(v.get("goals") or [])
    return None


def repair(
    ctx: Ctx,
    stmt: str,
    opens: list[str],
    intro: list[str],
    steps: list[str],
    max_rounds: int = 80,
    max_flatten: int = 12,
    max_delete: int = 4,
    chunk: int = 8,
) -> Repair:
    """Run the proof step by step. At the first failing step: rename unknown names; flatten a structured step into
    its inner steps (and look again); close the current goal with a closer; delete the step; otherwise put a
    placeholder on the current goal (a subgoal for phase S) and go on with the steps that still run."""
    steps = list(steps)
    subgoals: list[dict[str, Any]] = []
    renamed: list[tuple[str, str]] = []
    first_error = None
    flat = deleted = 0
    i = 0
    if steps:
        ctx.calls += 1
        if ctx.kcheck(stmt, assemble(intro + steps), opens).get("tag") == "Success":
            return Repair(steps, [], True, None, [])
    for _ in range(max_rounds):
        if i >= len(steps):
            break
        bad, done, before = None, None, None
        j0 = i
        while j0 < len(steps) and bad is None and done is None:
            js = list(range(j0, min(len(steps), j0 + chunk)))
            outs = ctx.step_many(stmt, [intro + steps[: j + 1] for j in js], opens)
            ctx.calls += len(js)
            for j, o in zip(js, outs, strict=True):
                k, v = _kind(o)
                if k == "NoGoals":
                    done = j
                    break
                if k != "Goals" or v.get("errors"):
                    bad = (j, k, v)
                    break
                before = o
            j0 = js[-1] + 1
        if done is not None:
            return Repair(steps[: done + 1], subgoals, not subgoals, first_error, renamed)
        if bad is None:
            fin = _try_closers(ctx, stmt, opens, intro + steps, None)
            if fin:
                steps.append(fin)
                return Repair(steps, subgoals, not subgoals, first_error, renamed)
            subgoals.append({"kind": "rest", "token": None})
            return Repair(steps, subgoals, False, first_error, renamed)
        j, k, v = bad
        errs = " ".join(str(e) for e in v.get("errors") or [])
        if before is None and (intro or j > 0):
            before = ctx.step_many(stmt, [intro + steps[:j]], opens)[0]
            ctx.calls += 1
        n_before = _ngoals(before) if before is not None else 1
        first_error = {
            "step": j,
            "text": steps[j],
            "kind": k,
            "errors": errs[:1200],
            "goals_before": (_kind(before)[1].get("goals") if before else None),
        }
        local = local_names(intro + steps)
        names = [x for x in dict.fromkeys(UNKNOWN.findall(errs)) if x not in local and not _looks_local(x)]
        if names and ctx.resolve is not None:
            cands = ctx.resolve(names)
            new = steps[j]
            for nm in names:
                c = [
                    x
                    for x in (cands.get(nm) or [])
                    if not _names_masked(x, ctx.masked) and x != nm and x.split(".")[-1] == nm.split(".")[-1]
                ]
                if c:
                    new = re.sub(rf"(?<![\w.']){re.escape(nm)}(?![\w'])", c[0], new)
                    renamed.append((nm, c[0]))
            if new != steps[j]:
                steps[j] = new
                i = j
                continue
        inner = inner_steps(steps[j]) if flat < max_flatten else None
        if inner is not None and inner != [steps[j]]:
            flat += 1
            steps = steps[:j] + inner + steps[j + 1 :]
            i = j
            continue
        fin = _try_closers(ctx, stmt, opens, intro + steps[:j], n_before)
        if fin:
            steps[j] = fin
            i = j + 1
            continue
        if deleted < max_delete and j + 1 < len(steps):
            o = ctx.step_many(stmt, [intro + steps[:j] + [steps[j + 1]]], opens)[0]
            ctx.calls += 1
            if _ngoals(o) is not None:
                deleted += 1
                steps = steps[:j] + steps[j + 1 :]
                i = j
                continue
        if not n_before:
            subgoals.append({"kind": "rest", "token": None})
            return Repair(steps[:j], subgoals, False, first_error, renamed)
        tok = f"sorry -- subgoal {len(subgoals)}"
        goal = (_kind(before)[1].get("goals") or [""])[0][:600] if before else ""
        subgoals.append({"kind": "goal", "token": tok, "goal": goal})
        steps = steps[:j] + [tok] + _after_goal(ctx, stmt, opens, intro, steps[:j] + [tok], steps[j + 1 :])
        i = j + 1
    return Repair(steps, subgoals, False, first_error, renamed)


def _after_goal(
    ctx: Ctx, stmt: str, opens: list[str], intro: list[str], prefix: list[str], rest: list[str]
) -> list[str]:
    """The suffix of `rest` from the first step that still runs after the placeholder: the steps that worked on
    the admitted goal are dropped."""
    for k in range(len(rest)):
        o = ctx.step_many(stmt, [intro + prefix + rest[k : k + 1]], opens)[0]
        ctx.calls += 1
        if _ngoals(o) is not None:
            return rest[k:]
    return []


def _try_closers(ctx: Ctx, stmt: str, opens: list[str], prefix: list[str], n_before: int | None) -> str | None:
    """A closer that closes the current goal: no goal left, or one goal fewer than before (`n_before`)."""
    cands = closers()
    outs = ctx.step_many(stmt, [prefix + [c] for c in cands], opens)
    ctx.calls += len(cands)
    for c, o in zip(cands, outs, strict=True):
        n = _ngoals(o)
        if n is None:
            continue
        if n == 0 or (n_before is not None and n < n_before):
            if c.endswith("?"):  # a search tactic: write what it found
                sug = _kind(o)[1].get("suggestions") or []
                if sug:
                    return str(sug[0])
                continue
            return c
    return None


def finish(ctx: Ctx, stmt: str, opens: list[str], intro: list[str], rep: Repair) -> str | None:
    """The assembled proof if the kernel accepts it (no subgoal left, no masked name)."""
    if rep.subgoals:
        return None
    proof = assemble(intro + rep.steps)
    if "sorry" in proof or _names_masked(proof, ctx.masked):
        return None
    ctx.calls += 1
    return proof if ctx.kcheck(stmt, proof, opens).get("tag") == "Success" else None


def _isolate(n: int, i: int) -> list[str]:
    """Tactics that leave only goal i (0-based) of n: bring it first, then admit the others (inside the search
    only)."""
    if n <= 1:
        return []
    return ([f"pick_goal {i + 1}"] if i else []) + ["rotate_left"] + ["· sorry"] * (n - 1)


def _solve_goal(ctx: Ctx, stmt: str, opens: list[str], prefix: list[str], n: int, i: int, search: Any) -> str | None:
    iso = _isolate(n, i)
    fin = _try_closers(ctx, stmt, opens, prefix + iso, None)
    if fin:
        return fin
    tacs = search(stmt, prefix + iso)
    return "\n".join(tacs) if tacs else None


def close_subgoals(ctx: Ctx, stmt: str, opens: list[str], intro: list[str], rep: Repair, search: Any) -> Repair:
    """Phase S: each open subgoal is solved on its own goal (closers, then the step search with the other goals
    admitted inside the search only). A `rest` subgoal (goals left after the last step) is split into its goals,
    which are solved one by one and assembled as bullets."""
    steps = list(rep.steps)
    left = []
    for sg in rep.subgoals:
        tok = sg.get("token")
        if tok and tok in steps:
            j = steps.index(tok)
            pre = intro + steps[:j]
            n = _ngoals(ctx.step_many(stmt, [pre], opens)[0]) if pre else 1
            ctx.calls += 1 if pre else 0
            sol = _solve_goal(ctx, stmt, opens, pre, n or 1, 0, search)
            if sol is not None:
                steps[j] = sol
            else:
                left.append(sg)
            continue
        pre = intro + steps
        n = _ngoals(ctx.step_many(stmt, [pre], opens)[0]) if pre else 1
        ctx.calls += 1 if pre else 0
        if not n:
            left.append(sg)
            continue
        sols = []
        for i in range(n):
            sol = _solve_goal(ctx, stmt, opens, pre, n, i, search)
            if sol is None:
                break
            sols.append(sol)
        if len(sols) == n:
            steps += sols if n == 1 else ["· " + "\n  ".join(x.split("\n")) for x in sols]
        else:
            left.append({**sg, "solved_goals": len(sols), "of": n})
    return Repair(steps, left, not left, rep.first_error, rep.renamed)


# ---------------------------------------------------------------------------------------------- prompts


INSTR = (
    "Before producing the Lean 4 code to formally prove the given theorem, provide a short proof plan (at most "
    "ten lines), then the complete Lean 4 proof in one ```lean4 block."
)


def prompt(
    target: dict[str, Any],
    opens: list[str],
    premises: list[dict[str, Any]],
    examples: list[dict[str, Any]],
    defs: list[str],
) -> str:
    lines = ["import Mathlib", "import GaiMua", ""] + ([f"open {' '.join(opens)}", ""] if opens else [])
    if defs:
        lines += ["-- Definitions in scope:"] + [f"-- {d}" for d in defs] + [""]
    if premises:
        lines += ["-- Theorems in scope. These names exist; do not use any other name of this project:"]
        lines += [f"-- theorem {p['name']} {' '.join(str(p['signature']).split())}"[:400] for p in premises]
        lines += [""]
    for e in examples:
        body = e["proof"].strip()
        lines += [
            f"-- Example ({e['src'].split(':')[0]}): how a similar statement was proved",
            "/-",
            f"theorem {e['name'].split('.')[-1]} {e['signature']} :=",
            body,
            "-/",
            "",
        ]
    lines += [f"theorem {target['name']} {target['signature']} := by", "  sorry"]
    body = "\n".join(lines)
    return f"Complete the following Lean 4 code:\n\n```lean4\n{body}\n```\n\n{INSTR}"


def direct_prefill(target: dict[str, Any], opens: list[str], facts: list[str] | None = None) -> str:
    """The start of the reply: the theorem header, then (optionally) the engine's forward facts as first steps."""
    head = ["```lean4", "import Mathlib", "import GaiMua", ""] + ([f"open {' '.join(opens)}", ""] if opens else [])
    body = [f"  {f}" for f in facts or []]
    return "\n".join(head + [f"theorem {target['name']} {target['signature']} := by", *body, ""])


def forward_facts(
    ctx: Ctx,
    stmt: str,
    opens: list[str],
    intro: list[str],
    target: dict[str, Any],
    decls: list[dict[str, Any]],
    k: int = 24,
    keep: int = 8,
) -> list[str]:
    """Forward chaining (engine): kernel-ranked premises applied to the local hypotheses; the steps that elaborate
    are kept and named `hf1, hf2, …` so the proof can use them."""
    cands = PS.forward_haves(target, PS.forward_candidates(target, decls, ctx.masked, k=k), max_per=12)
    cands = [h for h in cands if not _names_masked(h, ctx.masked)]
    if not cands:
        return []
    outs = ctx.step_many(stmt, [intro + [h] for h in cands], opens)
    ctx.calls += len(cands)
    good: list[str] = []
    seen_premise: dict[str, int] = {}
    for h, o in zip(cands, outs, strict=True):
        if _ngoals(o) is None:
            continue
        prem = h.split(":=", 1)[-1].split()[0]
        if seen_premise.get(prem, 0) >= 3:
            continue
        seen_premise[prem] = seen_premise.get(prem, 0) + 1
        good.append(h)
    named = []
    for i, h in enumerate(good[:keep], start=1):
        named.append(h.replace("have :=", f"have hf{i} :=", 1) if h.startswith("have :=") else h)
    if named:  # the facts together must still elaborate
        o = ctx.step_many(stmt, [intro + named], opens)[0]
        ctx.calls += 1
        if _ngoals(o) is None:
            named = [h for h in named if _ngoals(ctx.step_many(stmt, [intro + [h]], opens)[0]) is not None]
    return named


def correction(rep: Repair) -> str:
    e = rep.first_error or {}
    g = e.get("goals_before")
    goal = ("\n".join(str(x) for x in g[:2]) if isinstance(g, list) else "")[:1500]
    return (
        "The proof failed in Lean 4. Every step before step " + str(e.get("step", "?")) + " ran. The failing step "
        "is:\n```lean4\n"
        + str(e.get("text", ""))[:800]
        + "\n```\nLean says:\n"
        + str(e.get("errors", ""))[:1200]
        + ("\nThe goal before that step:\n" + goal if goal else "")
        + "\nRevise the proof from that step on. Give the complete corrected theorem in one ```lean4 block."
    )


# ---------------------------------------------------------------------------------------------- cache


def cache_key(stmt: str, opens: list[str], env_key: str, masked: set[str]) -> str:
    return hashlib.sha256(json.dumps([stmt, sorted(opens), env_key, sorted(masked)]).encode("utf-8")).hexdigest()


def cache_get(key: str) -> str | None:
    if CACHE.exists():
        return json.loads(CACHE.read_text("utf-8")).get(key)
    return None


def cache_put(key: str, proof: str) -> None:
    d = json.loads(CACHE.read_text("utf-8")) if CACHE.exists() else {}
    d[key] = proof
    CACHE.parent.mkdir(parents=True, exist_ok=True)
    CACHE.write_bytes((json.dumps(d, ensure_ascii=False, indent=1) + "\n").encode("utf-8"))


# ---------------------------------------------------------------------------------------------- phase G


INSTANCE_FAIL = re.compile(r"failed to synthesize(?: instance of type class)?\s+([A-Z][\w.]*)\s+(.+?)(?:\n|$)")


def instance_lets(ctx: Ctx, stmt: str, opens: list[str], intro: list[str], sig: str) -> list[str]:
    """`let _ : C args := term` for the instance terms the statement names explicitly (a term `C.of…`), when a
    probe step shows that Lean does not find an instance of C in the proof context."""
    terms = list(dict.fromkeys(re.findall(r"\b([A-Z][\w]*(?:\.[A-Z][\w]*)*\.of[A-Z]\w*)", sig)))
    if not terms:
        return []
    probe = ctx.step_many(
        stmt, [intro + ["have _probe := (inferInstance : " + t.rsplit(".", 1)[0] + " _)"] for t in terms], opens
    )
    ctx.calls += len(terms)
    out = []
    for t, o in zip(terms, probe, strict=True):
        cls = t.rsplit(".", 1)[0]
        errs = " ".join(str(e) for e in (_kind(o)[1].get("errors") or []))
        m = INSTANCE_FAIL.search(errs)
        arg = m.group(2).strip() if m and m.group(1).split(".")[-1] == cls.split(".")[-1] else None
        if arg is None:  # read the argument off the statement: the carrier of an explicit `@… (C …)`
            mm = re.search(r"\(([A-Z][\w.]*\s+[A-Za-z]\w*(?:\s+[A-Za-z]\w*)*)\)\s+" + re.escape(t), sig)
            arg = mm.group(1) if mm else None
        if arg is None:
            continue
        cand = (
            f"let _ : {cls} ({arg}) := {t}" if " " in arg and not arg.startswith("(") else f"let _ : {cls} {arg} := {t}"
        )
        r = ctx.step_many(stmt, [intro + [cand]], opens)[0]
        ctx.calls += 1
        if _ngoals(r) is not None:
            out.append(cand)
    return out


def attempt_g(
    gen: Any,
    ctx: Ctx,
    target: dict[str, Any],
    opens: list[str],
    defs: list[str],
    n_plan: int = 2,
    n_direct: int = 2,
    corrections: int = 3,
    plan_tokens: int = 4500,
    direct_tokens: int = 2500,
    k_premises: int = 24,
    k_examples: int = 4,
    decls: list[dict[str, Any]] | None = None,
    n_correct: int = 2,
    lemmas: list[tuple[str, str, str]] | None = None,
) -> dict[str, Any]:
    """Phase G: forward facts (engine), then G-proof samples (with and without the facts as first steps), each
    repaired step by step; corrections on the best-localised failure. `lemmas` (name, statement, kernel-accepted
    proof) are theorems proved earlier in the same run: they enter as first steps `have name : statement := proof`,
    so the assembled proof stays self-contained."""
    stmt = PS.to_statement(target["signature"])
    intro = intro_of(target["signature"]) + instance_lets(
        ctx, stmt, opens, intro_of(target["signature"]), target["signature"]
    )
    pre = [f"have {n} : {st} := {pf.strip()}" for n, st, pf in lemmas or []]
    if pre and _ngoals(ctx.step_many(stmt, [intro + pre], opens)[0]) is None:
        pre = []
    facts = pre + (forward_facts(ctx, stmt, opens, intro + pre, target, decls) if decls else [])
    if facts:  # the facts may already close the goal with a closer
        fin = _try_closers(ctx, stmt, opens, intro + facts, None)
        if fin:
            proof = assemble(intro + facts + [fin])
            if not _names_masked(proof, ctx.masked) and ctx.kcheck(stmt, proof, opens).get("tag") == "Success":
                return {"proved": True, "proof": proof, "by": "forward facts + closer", "tried": [], "facts": facts}
    prem = [
        p
        for p in (ctx.premises(stmt, opens, k_premises) if ctx.premises else [])
        if not _names_masked(p["name"], ctx.masked)
    ]
    exs = ctx.examples.retrieve(target["signature"], k_examples, ctx.masked, prefer="lib") if ctx.examples else []
    pr = prompt(target, opens, prem, exs, defs)
    msgs = [{"role": "user", "content": pr}]
    tried: list[dict[str, Any]] = []
    pending: list[Repair] = []
    outs = []
    if n_direct:
        n_f = (n_direct + 1) // 2 if facts else 0
        if n_f:
            outs += [
                ("facts", o)
                for o in gen.chat(
                    msgs,
                    n=n_f,
                    temperature=0.7,
                    max_tokens=direct_tokens,
                    prefill=direct_prefill(target, opens, facts),
                    seed=7,
                )
            ]
        if n_direct - n_f:
            outs += [
                ("direct", o)
                for o in gen.chat(
                    msgs,
                    n=n_direct - n_f,
                    temperature=0.7,
                    max_tokens=direct_tokens,
                    prefill=direct_prefill(target, opens),
                )
            ]
    if n_plan:
        outs += [("plan", o) for o in gen.chat(msgs, n=n_plan, temperature=0.8, max_tokens=plan_tokens, seed=50)]
    best: Repair | None = None
    for i, (mode, o) in enumerate(outs):
        r = _one(ctx, stmt, opens, intro, target, o, f"{mode} {i}", tried)
        if isinstance(r, str):
            return {
                "proved": True,
                "proof": r,
                "by": f"G-proof {mode} {i}",
                "tried": tried,
                "premises": len(prem),
                "examples": [e["name"] for e in exs],
                "facts": facts,
            }
        if r is not None:
            pending.append(r)
            best = _better(best, r)
    hist = msgs
    last = outs[-1][1] if outs else ""
    for rnd in range(corrections):
        if best is None or best.first_error is None:
            break
        hist2 = [*hist, {"role": "assistant", "content": last[-5000:]}, {"role": "user", "content": correction(best)}]
        o2s = gen.chat(
            hist2,
            n=n_correct,
            temperature=0.6,
            max_tokens=direct_tokens,
            seed=100 + rnd,
            prefill=direct_prefill(target, opens, facts),
        )
        progressed = False
        for o2 in o2s:
            r = _one(ctx, stmt, opens, intro, target, o2, f"correction {rnd}", tried)
            if isinstance(r, str):
                return {
                    "proved": True,
                    "proof": r,
                    "by": f"G-proof correction {rnd}",
                    "tried": tried,
                    "premises": len(prem),
                    "examples": [e["name"] for e in exs],
                }
            if r is not None:
                pending.append(r)
                nb = _better(best, r)
                progressed = progressed or nb is r
                best = nb
                last = o2
    pending.sort(key=lambda r: (len(r.subgoals), -len(r.steps)))
    return {
        "proved": False,
        "tried": tried,
        "pending": pending[:3],
        "premises": len(prem),
        "examples": [e["name"] for e in exs],
        "facts": facts,
    }


def _better(a: Repair | None, b: Repair) -> Repair:
    """Fewer open subgoals, then later first failure."""
    if a is None:
        return b
    ka = (len(a.subgoals), -((a.first_error or {}).get("step", 0)))
    kb = (len(b.subgoals), -((b.first_error or {}).get("step", 0)))
    return b if kb < ka else a


def _one(
    ctx: Ctx,
    stmt: str,
    opens: list[str],
    intro: list[str],
    target: dict[str, Any],
    text: str,
    tag: str,
    tried: list[dict[str, Any]],
) -> str | Repair | None:
    from gaimua.discover import wholeproof as WP  # noqa: PLC0415

    pf = WP.extract(text, target["name"])
    if pf is None and text.count("```") % 2 == 1:  # a block cut short (no closing fence): take it to the end
        pf = WP.extract(text + "\n```", target["name"])
    if pf is None:
        tried.append({"sample": tag, "outcome": "no proof block"})
        return None
    if _names_masked(pf, ctx.masked):
        tried.append({"sample": tag, "outcome": "refused: names a masked theorem"})
        return None
    steps = steps_of(pf if pf.startswith("by") else f"by\n  exact ({pf})")
    if steps and steps[0].startswith("intro ") and intro and steps[0].split()[1:] == intro[0].split()[1:]:
        steps = steps[1:]
    rep = repair(ctx, stmt, opens, intro, steps) if steps else Repair([], [{"kind": "rest", "token": None}], False)
    if rep.closed:
        proof = finish(ctx, stmt, opens, intro, rep)
        if proof:
            tried.append({"sample": tag, "outcome": "Success", "renamed": rep.renamed})
            return proof
    tried.append(
        {
            "sample": tag,
            "outcome": "open",
            "subgoals": [s.get("header", "rest")[:160] for s in rep.subgoals],
            "first_error": {k: str(v)[:300] for k, v in (rep.first_error or {}).items() if k != "goals_before"},
            "renamed": rep.renamed,
        }
    )
    return rep


__all__ = [
    "Ctx",
    "Examples",
    "Repair",
    "assemble",
    "attempt_g",
    "cache_get",
    "cache_key",
    "cache_put",
    "close_subgoals",
    "closers",
    "correction",
    "forward_facts",
    "inner_steps",
    "instance_lets",
    "intro_of",
    "intro_names",
    "local_names",
    "direct_prefill",
    "finish",
    "have_header",
    "prompt",
    "repair",
    "steps_of",
]
