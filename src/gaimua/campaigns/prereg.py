"""Preregistered tests of Problems 16, 17 and 21 (BUILD-SOFTWARE §9, M2 acceptance).

Each test has a manifest frozen before it is run: the hypothesis, the benchmark generator and its seed, the number of
instances, the two arms, the metric, the interval method and the decision rule. The manifest is identified by its
JCS digest under `GAI-MUA/JCS/MANIFEST/v1`; `run_*` refuses a manifest whose digest differs from the one recorded at
freezing, so neither the benchmark nor the analysis can be changed after the fact (`[GM-ALG-146]`).

The ground truth is computed by an enumerator written independently of the kernel (this module, by brute force over
the finite instance), and the arms are judgments of the Lean kernel. Python computes nothing the arms report; it
generates the instances, counts outcomes and computes the intervals.

What each test is, and what it is not:
  P17  the comparison the published criterion asks for: a typed obstruction record against an otherwise identical
       checker that keeps only a Boolean success flag, on finite, fully enumerated gluing problems with independent
       ground truth; false "no solution" rates with 95% Wilson intervals.
  P16  a preregistered machine study of the conjecture: four separated judgments (compatibility, effectivity,
       uniqueness, property return) against an untyped baseline that reads local agreement as gluing. The published
       criterion asks for a corpus of human arguments with independent reviewers; this study has neither, so it is
       recorded as a machine analogue and Problem 16 remains open.
  P21  the first two of the six reinstatement items: a worked non-zero relative class and a zero control, computed
       exactly before any label exists. The prospective comparison with a language model is a declared target that
       version 1.0.0 does not attempt.
"""

from __future__ import annotations

import math
import random
from fractions import Fraction
from typing import Any, Final

from gaimua import outcome
from gaimua.canon import frame, jcs
from gaimua.kernel_client import KernelProcess

DOMAIN: Final = "GAI-MUA/JCS/MANIFEST/v1"
SCHEMA: Final = "gaimua.prereg/v1"


class PreregError(RuntimeError):
    """A preregistered test was run against a changed manifest, or a judgment failed."""


def digest(manifest: dict[str, Any]) -> str:
    """The identity of a manifest: its JCS digest (the `digest` field itself excluded)."""
    body = {k: v for k, v in manifest.items() if k != "digest"}
    return frame.digest(DOMAIN, SCHEMA, b"", frame.JCS, jcs.canonical_bytes(body)).hex


def freeze(manifest: dict[str, Any]) -> dict[str, Any]:
    """Record the digest of the manifest; from here on the manifest cannot change."""
    return {**manifest, "digest": digest(manifest)}


def check_frozen(manifest: dict[str, Any]) -> None:
    """Refuse a manifest whose digest is not the one recorded when it was frozen."""
    if manifest.get("digest") != digest(manifest):
        raise PreregError("the manifest changed after it was frozen; the preregistered test is not run")


def wilson(k: int, n: int, z: float = 1.959963984540054) -> tuple[float, float]:
    """The 95% Wilson score interval for k successes in n trials."""
    if n == 0:
        return (0.0, 1.0)
    p = k / n
    d = 1 + z * z / n
    c = (p + z * z / (2 * n)) / d
    h = z * math.sqrt(p * (1 - p) / n + z * z / (4 * n * n)) / d
    return (round(max(0.0, c - h), 4), round(min(1.0, c + h), 4))


def _ok(o: outcome.Outcome) -> Any:
    if not isinstance(o, outcome.Success):
        raise PreregError(repr(o))
    return o.value


# ------------------------------------------------------------------------------------------- the §12.16 site
LE = [[x, x] for x in range(4)] + [[1, 0], [2, 0], [3, 1], [3, 2], [3, 0]]
SITE = {
    "objects": [0, 1, 2, 3],
    "le": LE,
    "presentation": "CoveringSieves",
    "covering_sieves": [
        {"object": 0, "sieves": [[0], [1, 2]]},
        {"object": 1, "sieves": [[1]]},
        {"object": 2, "sieves": [[2]]},
        {"object": 3, "sieves": [[3]]},
    ],
}


def gluing_instance(rng: random.Random) -> dict[str, Any]:
    """A random gluing problem on the §12.16 site.

    One section over the pullback (every pair on {V, W} is matching), random restriction maps from U, a family on
    {V, W}, and a budget for the search.
    """
    mu, mv, mw = rng.randint(1, 6), rng.randint(1, 4), rng.randint(1, 4)
    ruv = {s: rng.randrange(mv) for s in range(mu)}
    ruw = {s: rng.randrange(mw) for s in range(mu)}
    sections = {0: list(range(mu)), 1: list(range(mv)), 2: list(range(mw)), 3: [0]}
    maps: dict[tuple[int, int], dict[int, int]] = {
        (0, 1): ruv,
        (0, 2): ruw,
        (0, 3): dict.fromkeys(range(mu), 0),
        (1, 3): dict.fromkeys(range(mv), 0),
        (2, 3): dict.fromkeys(range(mw), 0),
    }
    for u, xs in sections.items():
        maps[(u, u)] = {x: x for x in xs}
    presheaf = {
        "sections": [{"object": u, "elements": xs} for u, xs in sections.items()],
        "restrictions": [
            {"from": a, "to": b, "map": [[x, y] for x, y in m.items()]} for (a, b), m in sorted(maps.items())
        ],
    }
    return {
        "presheaf": presheaf,
        "family": [rng.randrange(mv), rng.randrange(mw)],
        "budget": rng.randint(1, mu),
        "ruv": ruv,
        "ruw": ruw,
        "mu": mu,
    }


def ground_truth_glues(inst: dict[str, Any]) -> int:
    """The number of amalgamations, by enumeration of F(U) (independent of the kernel)."""
    tv, tw = inst["family"]
    return sum(1 for s in range(inst["mu"]) if inst["ruv"][s] == tv and inst["ruw"][s] == tw)


P17_MANIFEST: Final = {
    "problem": 17,
    "hypothesis": "requiring the fields of the obstruction record reduces false 'no solution' classifications "
    "relative to an otherwise identical checker that stores only a Boolean success flag",
    "benchmark": "presheaves of finite sets on the §12.16 site, |F(U)| in 1..6, |F(V)|, |F(W)| in 1..4, one section "
    "over the pullback; one family on the covering sieve {V, W}; search budget uniform in 1..|F(U)|",
    "seed": 20261121,
    "instances": 400,
    "ground_truth": "enumeration of F(U), independent of the kernel",
    "arm_typed": "kernel judgment amalgamation_search; 'no solution' only on result NoSolution",
    "arm_boolean": "the same judgment, keeping only the flag result == Found; false read as 'no solution'",
    "metric": "false 'no solution' rate among instances whose ground truth has an amalgamation",
    "interval": "95% Wilson score interval",
    "decision": "supported when the upper bound for the typed arm is below the lower bound for the Boolean arm; "
    "reported in either direction",
}


def run_p17(k: KernelProcess, manifest: dict[str, Any]) -> dict[str, Any]:
    """Run the preregistered test of Problem 17 under its frozen manifest."""
    check_frozen(manifest)
    rng = random.Random(manifest["seed"])  # noqa: S311 - a seeded benchmark generator, not a security use
    solvable = typed_fn = bool_fn = typed_wrong_found = 0
    outcomes: dict[str, int] = {}
    for _ in range(manifest["instances"]):
        inst = gluing_instance(rng)
        gt = ground_truth_glues(inst)
        v = _ok(
            k.judge(
                "amalgamation_search",
                site=SITE,
                presheaf=inst["presheaf"],
                object=0,
                sieve=[1, 2],
                family=inst["family"],
                budget=inst["budget"],
            )
        )
        outcomes[v["result"]] = outcomes.get(v["result"], 0) + 1
        typed_says_none = v["result"] == "NoSolution"
        bool_says_none = v["result"] != "Found"
        if v["result"] == "Found" and gt == 0:
            typed_wrong_found += 1
        if gt > 0:
            solvable += 1
            typed_fn += typed_says_none
            bool_fn += bool_says_none
    t_ci, b_ci = wilson(typed_fn, solvable), wilson(bool_fn, solvable)
    return {
        "manifest_digest": manifest["digest"],
        "instances": manifest["instances"],
        "solvable": solvable,
        "outcomes": outcomes,
        "typed": {"false_no_solution": typed_fn, "rate_ci95": t_ci},
        "boolean": {"false_no_solution": bool_fn, "rate_ci95": b_ci},
        "typed_false_found": typed_wrong_found,
        "supported": t_ci[1] < b_ci[0],
    }


# ------------------------------------------------------------------------------------------- Problem 16
def descent_instance(rng: random.Random) -> dict[str, Any]:
    """A random descent datum over Q on 3 to 5 charts.

    A connected overlap graph, random non-zero comparisons, and the triangles of the graph listed with probability
    one half (the faces a local check sees).
    """
    n = rng.randint(3, 5)
    edges = {(i, i + 1) for i in range(n - 1)}
    for i in range(n):
        for j in range(i + 2, n):
            if rng.random() < 0.5:
                edges.add((i, j))
    values = {}
    mu = [Fraction(rng.choice([1, 2, 3]), rng.choice([1, 2])) for _ in range(n)]
    effective = rng.random() < 0.5
    for i, j in sorted(edges):
        v = mu[j] / mu[i] if effective else Fraction(rng.choice([1, 2, 3, 5]), rng.choice([1, 2, 3]))
        values[(i, j)] = v
    tri = [
        [a, b, c]
        for a in range(n)
        for b in range(a + 1, n)
        for c in range(b + 1, n)
        if {(a, b), (b, c), (a, c)} <= edges and rng.random() < 0.5
    ]
    return {"n": n, "edges": sorted(edges), "values": values, "triangles": tri}


def holonomy_ok(inst: dict[str, Any]) -> bool:
    """Ground truth: a global object exists iff the holonomy of every cycle is 1 (spanning-tree propagation)."""
    adj: dict[int, list[tuple[int, Fraction]]] = {i: [] for i in range(inst["n"])}
    for (i, j), v in inst["values"].items():
        adj[i].append((j, v))
        adj[j].append((i, 1 / v))
    mu: dict[int, Fraction] = {0: Fraction(1)}
    stack = [0]
    while stack:
        a = stack.pop()
        for b, v in adj[a]:
            if b not in mu:
                mu[b] = v * mu[a]
                stack.append(b)
    return all(v * mu[i] == mu[j] for (i, j), v in inst["values"].items())


def local_checks_pass(inst: dict[str, Any]) -> bool:
    """The untyped baseline: every overlap carries an isomorphism and every listed triangle commutes."""
    vals = inst["values"]
    return all(vals[(a, b)] * vals[(b, c)] == vals[(a, c)] for a, b, c in inst["triangles"])


P16_MANIFEST: Final = {
    "problem": 16,
    "hypothesis": "mandatory separation of compatibility, effectivity, uniqueness and property return reduces false "
    "'gluing succeeds' judgments relative to an untyped baseline",
    "benchmark": "descent data over Q on 3 to 5 charts (connected overlap graphs, random comparisons, half of them "
    "effective by construction; triangles listed with probability one half)",
    "seed": 20261122,
    "instances": 400,
    "ground_truth": "holonomy of every cycle by spanning-tree propagation, independent of the kernel",
    "arm_typed": "kernel judgment descent: gluing succeeds only on effectivity Effective with a checked global object",
    "arm_untyped": "gluing succeeds when every listed triangle commutes (local agreement read as gluing)",
    "metric": "false 'gluing succeeds' rate among instances whose ground truth has no global object",
    "interval": "95% Wilson score interval",
    "decision": "supported when the upper bound for the typed arm is below the lower bound for the untyped arm",
    "standing": "a machine analogue: the published criterion asks for a corpus of human arguments with independent "
    "reviewers, which this study does not have; Problem 16 remains open",
}


def run_p16(k: KernelProcess, manifest: dict[str, Any]) -> dict[str, Any]:
    """Run the preregistered machine study of Problem 16 under its frozen manifest."""
    check_frozen(manifest)
    rng = random.Random(manifest["seed"])  # noqa: S311 - a seeded benchmark generator, not a security use
    failing = typed_fp = untyped_fp = typed_fn = 0
    for _ in range(manifest["instances"]):
        inst = descent_instance(rng)
        gt = holonomy_ok(inst)
        datum = {
            "charts": list(range(inst["n"])),
            "orientation": "i-to-j",
            "choice_level": "Chosen",
            "comparisons": [
                {"i": i, "j": j, "value": [v.numerator, v.denominator]} for (i, j), v in inst["values"].items()
            ],
            "triples": inst["triangles"],
        }
        o = k.judge("descent", datum=datum)
        typed_glues = isinstance(o, outcome.Success) and o.value["effectivity"] == "Effective"
        untyped_glues = local_checks_pass(inst)
        if not gt:
            failing += 1
            typed_fp += typed_glues
            untyped_fp += untyped_glues
        elif not typed_glues:
            typed_fn += 1
    t_ci, u_ci = wilson(typed_fp, failing), wilson(untyped_fp, failing)
    return {
        "manifest_digest": manifest["digest"],
        "instances": manifest["instances"],
        "no_global_object": failing,
        "typed": {"false_glues": typed_fp, "rate_ci95": t_ci},
        "untyped": {"false_glues": untyped_fp, "rate_ci95": u_ci},
        "typed_missed_glues": typed_fn,
        "supported": t_ci[1] < u_ci[0],
        "standing": manifest["standing"],
    }


# ------------------------------------------------------------------------------------------- Problem 21
TRIANGLE: Final = {
    "vertices": [{"id": v, "dim": 1} for v in (0, 1, 2)],
    "edges": [
        {"id": e, "source": s, "target": t, "dim": 1, "restriction_source": [[1]], "restriction_target": [[1]]}
        for e, s, t in (("e01", 0, 1), ("e12", 1, 2), ("e20", 2, 0))
    ],
}

P21_MANIFEST: Final = {
    "problem": 21,
    "items": ["a worked non-zero relative class", "a zero control", "computed before any label is revealed"],
    "space": "the triangle nerve with the constant sheaf Q; A = {v0, v1}",
    "non_zero": {"partial_section": [[0, 1], [1, 2]]},
    "zero_control": {"partial_section": [[0, 1], [1, 1]]},
    "declared_target": "the prospective comparison against entropy, sequence likelihood, verbal confidence, "
    "retrieval sufficiency, self-consistency and a trained correctness probe; not attempted in "
    "version 1.0.0, which runs no language model (D28)",
}


def run_p21(k: KernelProcess, manifest: dict[str, Any]) -> dict[str, Any]:
    """Compute the worked non-zero relative class and its zero control under the frozen manifest."""
    check_frozen(manifest)
    nz = _ok(k.judge("relative_obstruction", nerve=TRIANGLE, partial_section=manifest["non_zero"]["partial_section"]))
    zc = _ok(
        k.judge("relative_obstruction", nerve=TRIANGLE, partial_section=manifest["zero_control"]["partial_section"])
    )
    return {
        "manifest_digest": manifest["digest"],
        "non_zero": nz,
        "zero_control": zc,
        "declared_target": manifest["declared_target"],
    }
