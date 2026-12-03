"""Declaration index of a Lean environment (E86 v2, plan v16.2 Z1): engine-general.

`build(imports)` reads the Lean sources of an environment, **restricted to what the environment imports**: the
research modules reachable from the import roots (by their `import` lines) and Core/Base, and the Mathlib directories
of the M5 libraries. Each declaration gets its fully qualified name (tracking `namespace … end`), its signature, its
conclusion, and the constants of both. `retrieve(goal, k)` ranks declarations by the overlap of their conclusion
constants with the goal's (inverse-frequency weighted), which is what a rewrite or an `apply` needs.

`RetrievalProposer` turns the top declarations into tactics on a goal state: `rw [N]`, `rw [← N]`, `rw [N h]` and
`exact N h` for the local hypotheses `h` named in the state, `simp only [N]`, `apply N`, `exact N`, followed by
`exact?`. It is a proposer for `gaimua.attack.search`; the kernel decides.
"""

from __future__ import annotations

import math
import re
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from gaimua.proposers.protocol import ModelIdentity, ProposalRecord, ProposalRequest, Tactic, sha256_text

ROOT = Path(__file__).resolve().parents[4]
LEAN = ROOT / "work" / "lean"
MATHLIB = LEAN / ".lake" / "packages" / "mathlib" / "Mathlib"
MATHLIB_DIRS = (
    "NumberTheory/LegendreSymbol",
    "LinearAlgebra/QuadraticForm",
    "NumberTheory/NumberField",
    "Topology/Connected",
    "Algebra/Order/Ring",
    "Algebra/Ring/Parity",
    "Data/ZMod",
)
IDENT = re.compile(r"[A-Za-zα-ωχℓ_][A-Za-z0-9α-ωχℓ_.'₀-₉]*")


def _module_file(mod: str) -> Path:
    return LEAN / (mod.replace(".", "/") + ".lean")


def reachable(roots: tuple[str, ...]) -> set[Path]:
    seen: set[Path] = set()
    todo = [m for m in roots if m.startswith("GaiMua.Research")]
    while todo:
        m = todo.pop()
        f = _module_file(m)
        if f in seen or not f.exists():
            continue
        seen.add(f)
        for imp in re.findall(r"^(?:public )?import\s+(\S+)", f.read_text("utf-8"), re.M):
            if imp.startswith("GaiMua.Research"):
                todo.append(imp)
    return seen


def _decls(path: Path, prefix: str = "") -> list[dict[str, Any]]:
    txt = path.read_text("utf-8")
    out = []
    stack: list[str] = []
    pos = 0
    events = sorted(
        [(m.start(), "ns", m.group(1)) for m in re.finditer(r"^namespace\s+(\S+)", txt, re.M)]
        + [(m.start(), "end", m.group(1)) for m in re.finditer(r"^end\s+(\S+)\s*$", txt, re.M)]
        + [
            (m.start(), "decl", m)
            for m in re.finditer(
                r"^(?:@\[[^\]]*\]\s*)?(?:protected\s+|private\s+)?(?:theorem|lemma)\s+(\S+)(.*?):=", txt, re.S | re.M
            )
        ],
        key=lambda e: e[0],
    )
    for at, kind, val in events:
        if at < pos:
            continue
        if kind == "ns":
            stack.append(val)
        elif kind == "end":
            if stack and stack[-1].split(".")[-1] == val.split(".")[-1]:
                stack.pop()
        else:
            m = val
            name = m.group(1)  # pyright: ignore[reportAttributeAccessIssue]
            full = ".".join([*stack, name]) if not name.startswith("_root_.") else name[7:]
            sig = " ".join(m.group(2).split())  # pyright: ignore[reportAttributeAccessIssue]
            out.append({"name": full, "short": name, "signature": sig, "file": str(path.relative_to(LEAN))})
    return out


def _concl(sig: str) -> str:
    depth = 0
    for i, ch in enumerate(sig):
        if ch in "([{⦃":
            depth += 1
        elif ch in ")]}⦄":
            depth -= 1
        elif ch == ":" and depth == 0:
            return sig[i + 1 :]
    return sig


NUMERALS = {"(-1)": "neg_one", "-1": "neg_one", " 0 ": "zero", " 1 ": "one", " 2 ": "two", "^ 2": "sq"}


def consts(s: str) -> set[str]:
    out = {v for k, v in NUMERALS.items() if k in f" {s} "}
    for w in IDENT.findall(s):
        last = w.split(".")[-1]
        if "." in w or any(c.isupper() for c in last) or len(last) > 4 or last.startswith("χ"):
            out.add(last)
    return out


@dataclass
class Index:
    decls: list[dict[str, Any]]
    df: dict[str, int] = field(default_factory=dict[str, int])

    def __post_init__(self) -> None:
        for d in self.decls:
            d["cc"] = consts(_concl(d["signature"]))
            d["ca"] = consts(d["signature"])
            for t in d["cc"]:
                self.df[t] = self.df.get(t, 0) + 1

    def retrieve(self, goal: str, k: int = 12, masked: set[str] | None = None) -> list[dict[str, Any]]:
        g = consts(goal)
        n = len(self.decls)
        scored = []
        for d in self.decls:
            if masked and d["short"] in masked:
                continue
            s = sum(math.log(1 + n / self.df.get(t, 1)) for t in g & d["cc"])
            s += sum(0.5 for t in g if t.islower() and t in d["short"])  # the name mentions a goal feature
            if s > 0:
                scored.append((s - 0.02 * len(d["cc"]), d))
        scored.sort(key=lambda x: -x[0])
        return [d for _, d in scored[:k]]


def build(imports: tuple[str, ...], masked_files: set[str] | None = None) -> Index:
    files = reachable(imports) | set((LEAN / "GaiMua" / "Core" / "Base").glob("*.lean"))
    decls = []
    for f in sorted(files):
        decls += _decls(f)
    for sub in MATHLIB_DIRS:
        base = MATHLIB / sub
        if base.exists():
            for f in sorted(base.rglob("*.lean")):
                decls += _decls(f)
    return Index(decls)


HYP = re.compile(r"^([^\s:][^:]*?)\s*:\s*(.+)$")


def hyps(goal: str) -> list[tuple[str, str]]:
    out = []
    for line in goal.split("\n"):
        if line.startswith("⊢"):
            break
        m = HYP.match(line.strip())
        if m:
            for nm in m.group(1).split():
                if re.fullmatch(r"[A-Za-zα-ωℓ_][\w'₀-₉]*", nm) and not nm.startswith("inst"):
                    out.append((nm, m.group(2)))
    return out


def _top_split(t: str, sym: str) -> list[str] | None:
    depth = 0
    for i, ch in enumerate(t):
        if ch in "([{⦃⟨":
            depth += 1
        elif ch in ")]}⦄⟩":
            depth -= 1
        elif depth == 0 and t.startswith(sym, i):
            return [t[:i].strip(), t[i + len(sym) :].strip()]
    return None


def structural(goal: str, hs: list[tuple[str, str]]) -> list[str]:
    """Tactics read off the types of the state: split a conjunction or an iff hypothesis, split x ≠ 0 into the two
    signs, introduce a ∀ or an implication, split an ↔ or ∧ goal (syntax of the state, not choices)."""
    out: list[str] = []
    target = goal.split("⊢")[-1].strip()
    if target.startswith("∀") or _top_split(target, "→"):
        out.append("intro")
        out.append("intros")
    if _top_split(target, "↔") or _top_split(target, "∧"):
        out.append("constructor")
    for h, t in hs:
        if _top_split(t, "∧"):
            out.append(f"obtain ⟨{h}_1, {h}_2⟩ := {h}")
        if t.rstrip().endswith("≠ 0"):
            out.append(f"rcases lt_or_gt_of_ne {h} with {h}_lt | {h}_gt")
        if _top_split(t, "∨"):
            out.append(f"rcases {h} with {h}_l | {h}_r")
    return out


@dataclass(slots=True)
class RetrievalProposer:
    index: Index
    masked: set[str]
    k: int = 10
    extra: list[str] = field(default_factory=list[str])  # learned macro tactics (M3 library learning)
    identity: ModelIdentity = field(default_factory=lambda: ModelIdentity("local", "retrieval-index", "v2", "", "none"))

    def propose(self, request: ProposalRequest) -> ProposalRecord:
        t0 = time.monotonic()
        goal = request.goals[0] if request.goals else request.statement
        target = goal.split("⊢")[-1]
        hs = hyps(goal)
        tacs: list[str] = []
        top = self.index.retrieve(target, self.k, self.masked)
        for d in top:
            n = d["name"]
            tacs += [
                f"rw [{n}]",
                f"simp only [{n}]",
                f"exact {n}",
                f"apply {n}",
                f"apply {n} <;> assumption",
                f"rw [{n}] <;> assumption",
            ]
            for h, ht in hs[:6]:
                if consts(ht) & d["ca"]:
                    tacs += [f"rw [{n} {h}]", f"exact {n} {h}", f"rw [{n}] at {h}"]
            tacs.append(f"rw [← {n}]")
        if len(top) >= 2:
            names3 = ", ".join(d["name"] for d in top[:3])
            tacs += [f"simp [{names3}]", f"simp only [{names3}] at *", f"simp [{names3}, *]"]
        tacs = structural(goal, hs) + tacs
        tacs += list(self.extra)
        tacs += ["exact?", "omega", "simp", "decide", "norm_num", "ring", "positivity", "nlinarith", "linarith"]
        seen, uniq = set(), []
        for t in tacs:
            if t not in seen:
                seen.add(t)
                uniq.append(t)
        cands = tuple(Tactic(t, -0.05 * i) for i, t in enumerate(uniq))
        text = "\u0000".join(uniq)
        return ProposalRecord(
            model=self.identity,
            decoding={"order": "retrieval"},
            prompt_sha256=sha256_text(goal),
            reply_sha256=sha256_text(text),
            reply=text,
            candidates=cands,
            seconds=time.monotonic() - t0,
            prompt_tokens=0,
            completion_tokens=0,
        )


__all__ = ["Index", "RetrievalProposer", "build", "consts", "hyps", "reachable", "structural"]
