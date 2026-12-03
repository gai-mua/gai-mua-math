"""Thinking moves (E83, plan v16.1 Y3; R-8): engine-general.

A **move** is data plus a bridge: a pattern on a research state, a transformation, and a Lean theorem that carries the
conclusion back. Moves come from four sources, each recorded:

1. **mining** (`mine`) — the statements of the Lean library (the research library, Core/Base, and the chosen Mathlib
   directories) are tokenized; a theorem is a **bridge** when a property token of its conclusion also occurs in its
   hypotheses (it reduces a property to instances of itself on other objects), or when its conclusion is an
   equivalence. Bridges are clustered by their token profiles (tf-idf, cosine, average linkage) into **mined
   families**. A family's name is generated from its most distinctive tokens. No family is named by hand;
2. **abstraction** (`compress`) — successful traces of the strategist (sequences of operations with their arguments
   abstracted to kinds) that recur are stored as macro-moves in `out/m5/rsl/moves.json`;
3. **failure** (`from_failure`) — a residual certificate (two models that agree on every tried channel and disagree on
   the leaf) is turned into a *lemma-incorporation* move: the parameters of the models that functionally determine
   the leaf become a new leaf, bound to the old one (Lakatos);
4. **seeds** — the eighteen thinking families of plan v16.1 §4.1 (`seeds/thinking-families.json`), with exemplar
   theorems. They are priors only; `recovery` measures how well mining reproduces them when they are masked.

`SHAPES` lists the syntactic features of a statement that the miner reads (the arithmetic of syntax).
"""

from __future__ import annotations

import json
import math
import re
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[4]
STORE = ROOT / "out" / "m5" / "rsl" / "moves.json"
LEAN = ROOT / "work" / "lean"
MATHLIB = LEAN / ".lake" / "packages" / "mathlib" / "Mathlib"

SHAPES = {
    "iff": "↔",
    "forall": "∀",
    "exists": "∃",
    "prod": "∏",
    "sum": "∑",
    "lt": "<",
    "le": "≤",
    "ne": "≠",
    "arrow": "→",
}
_STOP = {"the", "and", "for", "fun", "with", "let", "have", "show", "from", "type", "theorem", "lemma"}


def _decls(text: str) -> list[tuple[str, str]]:
    out = []
    for m in re.finditer(r"^(?:theorem|lemma)\s+(\S+)(.*?):=", text, re.S | re.M):
        out.append((m.group(1), " ".join(m.group(2).split())))
    return out


def corpus(
    mathlib_dirs: tuple[str, ...] = (
        "NumberTheory/LegendreSymbol",
        "LinearAlgebra/QuadraticForm",
        "NumberTheory/NumberField",
        "Topology/Connected",
    ),
    max_mathlib: int = 4000,
) -> list[dict[str, Any]]:
    docs = []
    for d in (LEAN / "GaiMua" / "Research" / "StandardConjectures", LEAN / "GaiMua" / "Core" / "Base"):
        for f in sorted(d.glob("*.lean")):
            for n, t in _decls(f.read_text("utf-8")):
                docs.append({"name": f"{f.stem}.{n}", "text": t, "lib": "GaiMua"})
    k = 0
    for sub in mathlib_dirs:
        base = MATHLIB / sub
        if not base.exists():
            continue
        for f in sorted(base.rglob("*.lean")):
            for n, t in _decls(f.read_text("utf-8")):
                docs.append({"name": f"Mathlib.{sub.replace('/', '.')}.{n}", "text": t, "lib": "Mathlib"})
                k += 1
                if k >= max_mathlib:
                    return docs
    return docs


def split_statement(text: str) -> tuple[str, str]:
    """(hypotheses, conclusion): binders in parentheses/brackets and arrows before the last → are hypotheses."""
    depth, cut = 0, -1
    for i, ch in enumerate(text):
        if ch in "([{⦃":
            depth += 1
        elif ch in ")]}⦄":
            depth -= 1
        elif ch == ":" and depth == 0:
            cut = i
            break
    binders, typ = (text[:cut], text[cut + 1 :]) if cut >= 0 else ("", text)
    parts = [x for x in re.split(r"→(?![^()]*\))", typ)]
    concl = parts[-1]
    hyps = binders + " ".join(parts[:-1])
    return hyps, concl


def toks(s: str) -> list[str]:
    words = [w for w in re.findall(r"[A-Za-zα-ωℓ][A-Za-z0-9α-ωℓ_.']*", s) if len(w) > 1 and w.lower() not in _STOP]
    out = []
    for w in words:
        last = w.split(".")[-1]
        # constants: qualified, capitalized or camelCase names; local variables are short lowercase words
        if "." in w or any(ch.isupper() for ch in last) or len(last) > 4:
            out.append(last)
    syms = [k for k, v in SHAPES.items() if v in s]
    return out + [f"§{x}" for x in syms]


RELATIONS = ("§lt", "§le", "§iff", "§prod", "§sum", "§exists")


def skeleton(text: str) -> list[str]:
    """The logical skeleton of a statement: constants → C, variables → v, numerals → n; logical and relational symbols
    kept; consecutive repeats collapsed. Shape, not vocabulary."""
    out: list[str] = []
    for m in re.finditer(r"[A-Za-zα-ωℓ][A-Za-z0-9α-ωℓ_.'₀-₉]*|\d+|[∀∃→↔∏∑<≤≠=∧∨¬⊕⊗×+*()\[\]{}:,]", text):
        w = m.group(0)
        if w[0].isdigit():
            t = "n"
        elif w[0].isalpha():
            last = w.split(".")[-1]
            t = "C" if ("." in w or any(ch.isupper() for ch in last) or len(last) > 4) else "v"
        else:
            t = w
        if not out or out[-1] != t or t in "()[]{}":
            out.append(t)
    return out


def shape_grams(text: str, ns: tuple[int, ...] = (3, 4, 5)) -> dict[str, int]:
    h, c = split_statement(text)
    out: dict[str, int] = {}
    for part, tag in ((h, "H"), (c, "C")):
        sk = skeleton(part)
        for n in ns:
            for i in range(len(sk) - n + 1):
                g = tag + ":" + " ".join(sk[i : i + n])
                out[g] = out.get(g, 0) + 1
    return out


def profile(doc: dict[str, Any]) -> dict[str, Any]:
    h, c = split_statement(doc["text"])
    th, tc = set(toks(h)), set(toks(c))
    props = {t for t in tc if not t.startswith("§")} | {t for t in tc if t in RELATIONS}
    bridge = bool(props & th) or "↔" in c
    return {
        "name": doc["name"],
        "lib": doc.get("lib", ""),
        "hyp": sorted(th),
        "concl": sorted(tc),
        "bridge": bridge,
        "shared": sorted(props & th),
        "grams": shape_grams(doc["text"]),
    }


def _tfidf(profiles: list[dict[str, Any]], mode: str = "shape") -> list[dict[str, float]]:
    """tf-idf vectors: `shape` uses the skeleton n-grams (reasoning shape), `vocab` the constant tokens (topic)."""
    feats = [p["grams"] if mode == "shape" else {t: 1 for t in set(p["hyp"]) | set(p["concl"])} for p in profiles]
    df: dict[str, int] = {}
    for f in feats:
        for t in f:
            df[t] = df.get(t, 0) + 1
    n = len(profiles)
    vecs = []
    for f in feats:
        v = {}
        for t, c in f.items():
            v[t] = (1 + math.log(c)) * math.log(1 + n / df[t])
        norm = math.sqrt(sum(x * x for x in v.values())) or 1.0
        vecs.append({k: x / norm for k, x in v.items()})
    return vecs


def _cos(a: dict[str, float], b: dict[str, float]) -> float:
    if len(a) > len(b):
        a, b = b, a
    return sum(x * b.get(k, 0.0) for k, x in a.items())


def mine(
    docs: list[dict[str, Any]] | None = None,
    masked: set[str] | None = None,
    threshold: float = 0.22,
    max_bridges: int = 900,
    mode: str = "shape",
) -> dict[str, Any]:
    docs = docs if docs is not None else corpus()
    masked = masked or set()
    profs = [profile(d) for d in docs if d["name"].split(".")[-1] not in masked]
    br = [p for p in profs if p["bridge"]]
    br.sort(key=lambda p: (p["lib"] != "GaiMua", p["name"]))  # the research library first, then Mathlib
    br = br[:max_bridges]
    vecs = _tfidf(br, mode)
    clusters: list[list[int]] = []
    cent: list[dict[str, float]] = []
    # leader clustering: one pass, each bridge joins the closest centroid above the threshold
    for i, v in enumerate(vecs):
        best, bj = threshold, -1
        for j, c in enumerate(cent):
            s2 = _cos(v, c)
            if s2 > best:
                best, bj = s2, j
        if bj < 0:
            clusters.append([i])
            cent.append(dict(v))
        else:
            clusters[bj].append(i)
            k = len(clusters[bj])
            c = cent[bj]
            for t in set(c) | set(v):
                c[t] = c.get(t, 0.0) * (k - 1) / k + v.get(t, 0.0) / k
    df_all: dict[str, int] = {}
    for p in br:
        for t in set(p["hyp"]) | set(p["concl"]):
            df_all[t] = df_all.get(t, 0) + 1
    fams = []
    for idx, cl in enumerate(clusters):
        if len(cl) < 2:
            continue
        vt: dict[str, float] = {}
        for k in cl:
            for t in set(br[k]["hyp"]) | set(br[k]["concl"]):
                vt[t] = vt.get(t, 0.0) + 1.0 / (1 + df_all.get(t, 0))
        top = sorted(vt.items(), key=lambda kv: -kv[1])
        shape = sorted(cent[idx].items(), key=lambda kv: -kv[1])[:2]
        name = " · ".join(t for t, _ in top[:3]) + "  [" + " | ".join(g for g, _ in shape) + "]"
        fams.append(
            {
                "family": f"M{len(fams):03d}",
                "name": name,
                "size": len(cl),
                "members": [br[k]["name"] for k in cl],
                "tokens": [t for t, _ in top[:8]],
                "shape": [g for g, _ in shape],
                "member_tokens": {br[k]["name"]: sorted(set(br[k]["hyp"]) | set(br[k]["concl"])) for k in cl},
            }
        )
    fams.sort(key=lambda f: -f["size"])
    return {
        "documents": len(profs),
        "bridges": len(br),
        "families": fams,
        "singletons": sum(1 for c in clusters if len(c) == 1),
    }


def _proofs() -> dict[str, str]:
    from gaimua.discover import proofsynth as PS  # noqa: PLC0415

    return {d["name"]: d["proof"] for d in PS.library()}


def role_features(text: str) -> list[str]:
    """The reasoning role of a statement, read from its types: the head constant of every binder type (what kind of
    objects it quantifies over), the relation symbols of its Prop binders (what it assumes), and the relation and head
    constants of its conclusion (what it delivers)."""
    out: list[str] = []
    hyps, concl = split_statement(text)
    for m in re.finditer(
        r"[\(\{\[⦃]([^():{}\[\]⦃⦄]+?)\s*:\s*([^()\[\]{}⦃⦄]*(?:\([^()]*\)[^()\[\]{}⦃⦄]*)*)[\)\}\]⦄]", hyps
    ):
        ty = m.group(2)
        heads = [
            w.split(".")[-1]
            for w in re.findall(r"[A-Za-zα-ωℓ_][\w.'₀-₉]*", ty)
            if "." in w or any(c.isupper() for c in w.split(".")[-1])
        ]
        if heads:
            out.append("b:" + heads[0])
        for sym in ("<", "≤", "≠", "=", "∣", "∀", "∃", "→", "∧", "↔", "∑", "∏"):
            if sym in ty:
                out.append("r:" + sym)
    heads = [
        w.split(".")[-1]
        for w in re.findall(r"[A-Za-zα-ωℓ_][\w.'₀-₉]*", concl)
        if "." in w or any(c.isupper() for c in w.split(".")[-1])
    ]
    out += ["c:" + h for h in heads[:3]]
    for sym in ("<", "≤", "≠", "=", "↔", "∧", "∃", "∀"):
        if sym in concl:
            out.append("cr:" + sym)
    return out


def mine_v2(
    docs: list[dict[str, Any]] | None = None,
    masked: set[str] | None = None,
    threshold: float = 0.2,
    weights: tuple[float, ...] = (1.0, 1.0, 2.0),
) -> dict[str, Any]:
    """v16.2 (Z3): every theorem is clustered (not only bridges). Features: the skeleton n-grams of the statement
    (reasoning shape), its constants (topic), and its proof dependencies — the library theorems its proof uses
    (method), weighted twice. Leader clustering at the fixed threshold."""
    docs = docs if docs is not None else corpus()
    masked = masked or set()
    proofs = _proofs()
    names = {d["name"].split(".")[-1] for d in docs}
    profs = []
    for d in docs:
        short = d["name"].split(".")[-1]
        if short in masked:
            continue
        p = profile(d)
        pf = proofs.get(short, "") if d.get("lib") == "GaiMua" else ""
        deps = sorted(
            {
                w.split(".")[-1]
                for w in re.findall(r"[A-Za-zα-ωℓ_][\w.'₀-₉]*", pf)
                if w.split(".")[-1] in names and w.split(".")[-1] != short
            }
        )
        p["deps"] = deps
        p["roles"] = role_features(d["text"])
        profs.append(p)
    df: dict[str, int] = {}
    feats = []
    for p in profs:
        f: dict[str, float] = {}
        wg, wt, wd = weights[:3]  # pyright: ignore[reportAssignmentType]
        wr = weights[3] if len(weights) > 3 else 0.0
        if wr:
            for r_ in p["roles"]:
                f["o:" + r_] = f.get("o:" + r_, 0.0) + wr
        for g, c in p["grams"].items():
            f["g:" + g] = wg * (1 + math.log(c))
        for t in set(p["hyp"]) | set(p["concl"]):
            f["t:" + t] = wt
        for t in p["deps"]:
            f["d:" + t] = wd
        feats.append({t: x for t, x in f.items() if x > 0})
        for t in feats[-1]:
            df[t] = df.get(t, 0) + 1
    n = len(profs)
    vecs = []
    for f in feats:
        v = {t: x * math.log(1 + n / df[t]) for t, x in f.items()}
        nm = math.sqrt(sum(x * x for x in v.values())) or 1.0
        vecs.append({t: x / nm for t, x in v.items()})
    order = sorted(range(n), key=lambda i: (profs[i]["lib"] != "GaiMua", profs[i]["name"]))
    clusters: list[list[int]] = []
    cent: list[dict[str, float]] = []
    for i in order:
        v = vecs[i]
        best, bj = threshold, -1
        for j, c in enumerate(cent):
            s2 = _cos(v, c)
            if s2 > best:
                best, bj = s2, j
        if bj < 0:
            clusters.append([i])
            cent.append(dict(v))
        else:
            clusters[bj].append(i)
            k = len(clusters[bj])
            c = cent[bj]
            for t in set(c) | set(v):
                c[t] = c.get(t, 0.0) * (k - 1) / k + v.get(t, 0.0) / k
    fams = []
    for idx, cl in enumerate(clusters):
        if len(cl) < 2:
            continue
        top = sorted(cent[idx].items(), key=lambda kv: -kv[1])
        name = " · ".join(t[2:] for t, _ in top[:3])
        fams.append(
            {
                "family": f"N{len(fams):03d}",
                "name": name,
                "size": len(cl),
                "members": [profs[k]["name"] for k in cl],
                "member_tokens": {profs[k]["name"]: sorted(set(profs[k]["hyp"]) | set(profs[k]["concl"])) for k in cl},
            }
        )
    fams.sort(key=lambda f: -f["size"])
    return {
        "documents": n,
        "bridges": sum(p["bridge"] for p in profs),
        "families": fams,
        "singletons": sum(1 for c in clusters if len(c) == 1),
    }


def mine_graph(
    docs: list[dict[str, Any]] | None = None, masked: set[str] | None = None, knn: int = 3, rounds: int = 30
) -> dict[str, Any]:
    """v16.2 (Z3), the method graph: a theorem is linked to the library theorems its proof uses (weight 1/log(2 + the
    in-degree of the used theorem), so hub lemmas do not glue everything) and to its `knn` nearest statements by
    shape and vocabulary (weight = cosine). Families are the communities found by weighted label propagation
    (deterministic order, ties to the smaller label)."""
    docs = docs if docs is not None else corpus()
    masked = masked or set()
    proofs = _proofs()
    keep = [d for d in docs if d["name"].split(".")[-1] not in masked]
    short = [d["name"].split(".")[-1] for d in keep]
    pos = {n: i for i, n in enumerate(short)}
    profs = [profile(d) for d in keep]
    feats = []
    for p in profs:
        f = {"g:" + g: 1 + math.log(c) for g, c in p["grams"].items()}
        f.update({"t:" + t: 1.0 for t in set(p["hyp"]) | set(p["concl"])})
        feats.append(f)
    df: dict[str, int] = {}
    for f in feats:
        for t in f:
            df[t] = df.get(t, 0) + 1
    n = len(keep)
    vecs = []
    for f in feats:
        v = {t: x * math.log(1 + n / df[t]) for t, x in f.items()}
        nm = math.sqrt(sum(x * x for x in v.values())) or 1.0
        vecs.append({t: x / nm for t, x in v.items()})
    adj: list[dict[int, float]] = [dict() for _ in range(n)]
    deps: list[set[int]] = [set() for _ in range(n)]
    for i, d in enumerate(keep):
        pf = proofs.get(short[i], "") if d.get("lib") == "GaiMua" else ""
        for w in re.findall(r"[A-Za-zα-ωℓ_][\w.'₀-₉]*", pf):
            j = pos.get(w.split(".")[-1])
            if j is not None and j != i:
                deps[i].add(j)
    indeg = [0] * n
    for i in range(n):
        for j in deps[i]:
            indeg[j] += 1
    for i in range(n):
        for j in deps[i]:
            w = 1.0 / math.log(2 + indeg[j])
            adj[i][j] = adj[i].get(j, 0.0) + w
            adj[j][i] = adj[j].get(i, 0.0) + w
    inv: dict[str, list[int]] = {}
    for i, v in enumerate(vecs):
        for t in v:
            inv.setdefault(t, []).append(i)
    for i, v in enumerate(vecs):
        sc: dict[int, float] = {}
        for t, x in v.items():
            if df[t] > 200:
                continue
            for j in inv[t]:
                if j != i:
                    sc[j] = sc.get(j, 0.0) + x * vecs[j][t]
        for j, c in sorted(sc.items(), key=lambda kv: -kv[1])[:knn]:
            if c > 0.15:
                adj[i][j] = max(adj[i].get(j, 0.0), c)
                adj[j][i] = max(adj[j].get(i, 0.0), c)
    label = list(range(n))
    for _ in range(rounds):
        changed = 0
        for i in range(n):
            if not adj[i]:
                continue
            tally: dict[int, float] = {}
            for j, w in adj[i].items():
                tally[label[j]] = tally.get(label[j], 0.0) + w
            best = min(tally, key=lambda lb: (-tally[lb], lb))
            if best != label[i]:
                label[i] = best
                changed += 1
        if not changed:
            break
    groups: dict[int, list[int]] = {}
    for i, lb in enumerate(label):
        groups.setdefault(lb, []).append(i)
    fams = []
    for lb, cl in sorted(groups.items(), key=lambda kv: -len(kv[1])):  # noqa: B007
        if len(cl) < 2:
            continue
        vt: dict[str, float] = {}
        for k in cl:
            for t in set(profs[k]["hyp"]) | set(profs[k]["concl"]):
                vt[t] = vt.get(t, 0.0) + 1.0 / df.get("t:" + t, 1)
        top = sorted(vt.items(), key=lambda kv: -kv[1])
        fams.append(
            {
                "family": f"G{len(fams):03d}",
                "name": " · ".join(t for t, _ in top[:3]),
                "size": len(cl),
                "members": [keep[k]["name"] for k in cl],
                "member_tokens": {keep[k]["name"]: sorted(set(profs[k]["hyp"]) | set(profs[k]["concl"])) for k in cl},
            }
        )
    return {
        "documents": n,
        "bridges": sum(p["bridge"] for p in profs),
        "families": fams,
        "singletons": sum(1 for c in groups.values() if len(c) == 1),
        "edges": sum(len(a) for a in adj) // 2,
    }


def recovery_v2(mined: dict[str, Any], seed_families: list[dict[str, Any]]) -> dict[str, Any]:
    """Testable seed families: ≥ 2 exemplars in the clustered corpus. A family is recovered when one pair of its
    exemplars shares a mined family; the same-family pair rate is compared with the cross-family rate (chance)."""
    where = {m.split(".")[-1]: f["family"] for f in mined["families"] for m in f["members"]}
    r = recovery(mined, seed_families)
    present = {fam["id"]: [e for e in fam.get("exemplars", []) if e in where] for fam in seed_families}
    testable = [k for k, v in present.items() if len(v) >= 2]
    rec = [k for k in testable if r["per_family"].get(k, {}).get("together", 0) > 0]
    return {
        **r,
        "testable": testable,
        "recovered": rec,
        "rate": round(len(rec) / len(testable), 3) if testable else None,
    }


def recovery(mined: dict[str, Any], seed_families: list[dict[str, Any]]) -> dict[str, Any]:
    """With the seeds masked from the miner, how well do the mined families group each seed family's exemplars?
    `same` = share of exemplar pairs of one seed family that land in one mined family; `cross` = the same share for
    pairs from two different seed families (the chance level of the clustering)."""
    where = {m.split(".")[-1]: f["family"] for f in mined["families"] for m in f["members"]}
    ex = [
        (fam["id"], e.split(".")[-1])
        for fam in seed_families
        for e in fam.get("exemplars", [])
        if e.split(".")[-1] in where
    ]
    same = cross = s_tot = c_tot = 0
    per: dict[str, dict[str, Any]] = {}
    for i in range(len(ex)):
        for j in range(i + 1, len(ex)):
            (fa, a), (fb, b) = ex[i], ex[j]
            hit = where[a] == where[b]
            if fa == fb:
                s_tot += 1
                same += hit
                d = per.setdefault(fa, {"pairs": 0, "together": 0})
                d["pairs"] += 1
                d["together"] += hit
            else:
                c_tot += 1
                cross += hit
    rec = {k: v for k, v in per.items() if v["together"] > 0}
    return {
        "exemplars_found": len(ex),
        "same_rate": round(same / s_tot, 3) if s_tot else None,
        "cross_rate": round(cross / c_tot, 3) if c_tot else None,
        "per_family": per,
        "recovered_families": sorted(rec),
    }


def retrieve(query: list[str], mined: dict[str, Any], k: int = 5) -> list[dict[str, Any]]:
    """Bridges ranked by the overlap of their own tokens with the query; each hit carries its mined family."""
    q = set()
    for s in query:
        q |= set(toks(s))
    out = []
    for f in mined["families"]:
        for name, tk in f.get("member_tokens", {}).items():
            sc = len(q & set(tk))
            if sc:
                out.append(
                    {
                        "family": f["family"],
                        "name": f["name"],
                        "score": sc,
                        "members": [name],
                        "family_members": f["members"][:6],
                    }
                )
    out.sort(key=lambda x: (-x["score"], x["members"][0]))
    return out[:k]


# ---- failure → new move (Lakatos: lemma incorporation)


def from_failure(cert: dict[str, Any], leaf_value_key: str = "eps_l_A") -> dict[str, Any]:
    """The parameters of the certificate's models that determine the leaf functionally (by their ℓ-adic square class
    when numeric). Each becomes a candidate new leaf bound to the old one."""
    models = cert.get("all_models") or []
    if len(models) < 2:
        return {"candidates": []}
    l = cert.get("l")
    from gaimua.attack import localinv as LI  # noqa: PLC0415

    def cls(x: Any) -> str:
        try:
            from fractions import Fraction as F  # noqa: PLC0415

            q = F(x)
            v, n, d = 0, q.numerator, q.denominator
            while l and n % l == 0:
                n //= l
                v += 1
            while l and d % l == 0:
                d //= l
                v -= 1
            u = n * pow(d, -1, l) % l if l else n
            return f"v{v % 2}·{LI.legendre(u, l) if l else u}"
        except (ValueError, TypeError, ZeroDivisionError):
            return str(x)

    keys: list[tuple[str, Any]] = []
    for k in models[0]:
        if k == leaf_value_key:
            continue
        if isinstance(models[0][k], list) and all(isinstance(x, (int, float)) for x in models[0][k]):
            keys += [(f"{k}[{i}]", (lambda m, k=k, i=i: m[k][i])) for i in range(len(models[0][k]))]
        else:
            keys.append((k, (lambda m, k=k: m[k])))

    def dep(getters: list[tuple[str, Any]]) -> dict[str, Any] | None:
        table: dict[str, set[Any]] = {}
        for m in models:
            table.setdefault("|".join(cls(g(m)) for _, g in getters), set()).add(m[leaf_value_key])
        if len(table) >= 2 and all(len(v) == 1 for v in table.values()):
            return {"parameter": "+".join(n for n, _ in getters), "map": {k: next(iter(v)) for k, v in table.items()}}
        return None

    def varies(name: str, get: Any) -> bool:
        return len({cls(get(m)) for m in models}) > 1

    live = [(n, g) for n, g in keys if varies(n, g)]
    cands = [c for c in (dep([kg]) for kg in live) if c]
    if not cands:  # joint dependencies on two parameters (Lakatos: the hidden lemma has two conditions)
        for i in range(len(live)):
            for j in range(i + 1, len(live)):
                c = dep([live[i], live[j]])
                if c:
                    cands.append(c)
    cands.sort(key=lambda c: (c["parameter"].count("+"), len(c["map"])))
    return {"l": l, "candidates": cands[:6]}


# ---- abstraction of traces


def compress(traces: list[list[str]], min_support: int = 2, max_len: int = 4) -> list[dict[str, Any]]:
    """Recurring contiguous operation sequences across traces (support = number of traces containing them)."""
    count: dict[tuple[str, ...], int] = {}
    for tr in traces:
        seen = set()
        for n in range(2, max_len + 1):
            for i in range(len(tr) - n + 1):
                seen.add(tuple(tr[i : i + n]))
        for s in seen:
            count[s] = count.get(s, 0) + 1
    macros = [{"macro": list(s), "support": c, "gain": c * (len(s) - 1)} for s, c in count.items() if c >= min_support]
    macros.sort(key=lambda m: -m["gain"])
    return macros[:10]


def save(obj: dict[str, Any]) -> None:
    STORE.parent.mkdir(parents=True, exist_ok=True)
    old = json.loads(STORE.read_text("utf-8")) if STORE.exists() else {}
    old.update(obj)
    STORE.write_bytes((json.dumps(old, ensure_ascii=False, indent=1) + "\n").encode("utf-8"))


__all__ = [
    "SHAPES",
    "compress",
    "corpus",
    "from_failure",
    "mine",
    "mine_graph",
    "mine_v2",
    "role_features",
    "profile",
    "recovery",
    "recovery_v2",
    "retrieve",
    "save",
    "split_statement",
]
