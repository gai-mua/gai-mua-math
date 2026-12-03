"""From obstructions to conjectures: mining, proposal, falsification, value, recursion, report (M4-5; §1.13 C1–C6).

The pipeline is the same for every kind of obstruction; this module implements it for the kind of the arithmetic
summit, the *not-separated* obstruction (local data that do not decide the signature of a form over ℚ), and passes
every judgment of Chapter 75 (`judge cjg_*`, `GaiMua.Conjecture`):

* **C1, mining** — the engine collects certified not-separated pairs across spaces of forms (`localinv.search`, each
  pair accepted by `local_invariant_obstruction`); each pair is an obstruction of kind
  `counterexample-in-model-class` with force `refutes-claim-in-scope` against the locked target "the local data at
  the places of the entries decide the signature", validated by `cjg_obstruction`. The pattern is the ranks at which
  pairs occur and the greatest common divisor `q` of their differences `s₋ − s₋'`;
* **C2, proposal** — a pattern with `q > 1` gives two candidates by registered transformations, screened by
  `cjg_candidate`: the *determination* candidate (weaken the conclusion: equal local data force `s₋ ≡ s₋' (mod q)`)
  and the *boundary* candidate (restrict the class: the signature is decided below rank `q`). Both are scoped to the
  authorised context and carry their formal statements;
* **C3, falsification first** — the falsifiers (small-model search on spaces beyond those the pattern came from;
  boundary mutation of the modulus) are compiled by `cjg_falsifiers`. Each run is one of the six outcomes of
  §75.3.1: a certified counterexample replayed by the kernel is a `replayed-refutation` and removes the candidate; a
  space on which the kernel decides that the statement holds is `no-refutation-within-bound` for the candidate — and,
  separately, a *proved lemma* about that finite space (`determinesMod_sound`); a refused judgment is `unknown`. The
  standing is the kernel's (`cjg_outcomes`): absences of refutation never accumulate into support;
* **C4, value** — an investigation order only (§75.3.2): survival, conditional efficacy (the Lean implication
  `GaiMua.Discover.mod_determines`: under the candidate, every rank below `q` is decided), target relevance,
  generality, simplicity. It changes no status;
* **C5, recursion** — the general statement needs the product formula; its sub-conjecture (Hilbert reciprocity for
  the symbol ring R1 computes) is tested by its own falsifier (`judge hilbert_reciprocity`); the reduction is recorded
  as proposed, not proved;
* **C6, report** — the sealed package (`cjg_seal`): research-candidate status, a null proof receipt, no promotion
  eligibility, with every candidate's sources, falsifier outcomes, lemmas, value, standing and place in the DAG.
"""

from __future__ import annotations

import hashlib
import json
from collections.abc import Callable
from dataclasses import dataclass, field
from math import gcd
from typing import Any, Final, Literal, cast

from gaimua.attack.localinv import Space, search
from gaimua.attack.obstruction import ObstructionLedger
from gaimua.discover import promote
from gaimua.store.eventlog import EventLog, EventReceipt
from gaimua.trace import implements

Call = Callable[[str, dict[str, Any]], dict[str, Any]]
Standing = Literal["live", "removed", "screened-out"]
TARGET = "M5 arithmetic summit: the sign of an intersection form decided by local data (Hodge type, characteristic p)"
LOCKED = "the local data at 2 and at the odd primes dividing the entries decide the signature of a diagonal form over Q"
AUTHORISED = ["diagonal-forms-over-Q", "nonzero-integer-entries", "finite-spaces-of-entries", "ranks-up-to-6"]
STATUS = "research-candidate"


class Chapter75Refusal(ValueError):
    """A judgment of Chapter 75 refused a step of the pipeline."""

    def __init__(self, code: str, detail: str) -> None:
        super().__init__(f"{code}: {detail}")
        self.code = code


def _outcome(rep: dict[str, Any]) -> dict[str, Any]:
    return cast(dict[str, Any], rep.get("outcome") or {})


def _value(rep: dict[str, Any]) -> dict[str, Any]:
    return cast(dict[str, Any], _outcome(rep).get("value") or {})


def _require(call: Call, params: dict[str, Any]) -> dict[str, Any]:
    out = _outcome(call("judge", params))
    if out.get("tag") != "Success":
        raise Chapter75Refusal(str(out.get("code")), str(out.get("detail")))
    return cast(dict[str, Any], out.get("value") or {})


def odd_primes(entries: tuple[int, ...]) -> list[int]:
    """The odd primes dividing an entry."""
    out: set[int] = set()
    for e in entries:
        m, p = abs(e), 3
        while m > 1 and p <= m:
            while m % p == 0:
                out.add(p)
                m //= p
            p += 2
        while m % 2 == 0 and m > 1:
            m //= 2
    return sorted(out)


def places(entries: tuple[int, ...]) -> list[int]:
    """2 and the odd primes dividing the entries (the places R-1 found)."""
    return [2, *odd_primes(entries)]


@dataclass(slots=True)
class Pattern:
    """What C1 read off the certified pairs."""

    pairs: list[dict[str, Any]] = field(default_factory=list[dict[str, Any]])
    differences: list[int] = field(default_factory=list[int])
    ranks: list[int] = field(default_factory=list[int])
    obstructions: list[str] = field(default_factory=list[str])

    @property
    def modulus(self) -> int:
        """The greatest common divisor of the differences."""
        q = 0
        for d in self.differences:
            q = gcd(q, d)
        return q


@dataclass(slots=True)
class Conjecture:
    """A candidate: statement, scope, falsifiers, the outcomes it met, the lemmas proved on the way, its standing."""

    id: str
    kind: str
    statement: str
    scope: dict[str, Any]
    falsifier: str
    sources: list[str]
    transform: str = ""
    status: str = STATUS
    standing: Standing = "live"
    outcomes: list[str] = field(default_factory=list[str])
    evidence: list[dict[str, Any]] = field(default_factory=list[dict[str, Any]])
    lemmas: list[dict[str, Any]] = field(default_factory=list[dict[str, Any]])
    value: dict[str, Any] = field(default_factory=dict[str, Any])
    parents: list[str] = field(default_factory=list[str])
    children: list[str] = field(default_factory=list[str])
    reductions: list[dict[str, Any]] = field(default_factory=list[dict[str, Any]])


@implements("GM-TGD-006")
class ConjectureLedger:
    """Append-only; one event per standing of a candidate; counted by standing, apart from the Aha events."""

    KIND = "discover.conjecture"

    def __init__(self, log: EventLog) -> None:
        self.log = log

    def record(self, c: Conjecture) -> EventReceipt:
        """Record the candidate in its current standing."""
        payload = {
            "id": c.id,
            "kind": c.kind,
            "statement": c.statement,
            "scope": c.scope,
            "falsifier": c.falsifier,
            "sources": c.sources,
            "status": c.status,
            "standing": c.standing,
            "outcomes": c.outcomes,
            "evidence": c.evidence,
            "lemmas": c.lemmas,
            "value": c.value,
            "parents": c.parents,
            "children": c.children,
            "reductions": c.reductions,
        }
        key = f"{c.id}:{c.standing}:{len(c.outcomes)}"
        return self.log.append(self.KIND, payload, idempotency_scope=self.KIND, idempotency_key=key)

    def counts(self) -> dict[str, int]:
        """The latest standing of each candidate, counted."""
        last: dict[str, str] = {}
        for e in self.log.events():
            if e["kind"] == self.KIND:
                last[str(e["payload"]["id"])] = str(e["payload"]["standing"])
        out: dict[str, int] = {}
        for s in last.values():
            out[s] = out.get(s, 0) + 1
        return out


@implements("GM-RMD-033", "GM-RMD-034")
def mine(call: Call, spaces: list[tuple[tuple[int, ...], int]], ledger: ObstructionLedger) -> Pattern:
    """C1: certified not-separated pairs on every space, each validated as an obstruction against the locked target."""
    pat = Pattern()
    for entries, rank in spaces:
        res = search(Space(rank, places(entries), list(entries)), call, ledger=ledger)
        for c in res.certified:
            _require(
                call,
                {
                    "judgment": "cjg_obstruction",
                    "locked_target": LOCKED,
                    "obstruction": {
                        "target": LOCKED,
                        "operation": "judge local_invariant_obstruction",
                        "objects": [str(c["form"]), str(c["other"])],
                        "environment": "gaimua-kernel, GaiMua.Attack.checkLocalInvariant",
                        "witness": str(c["obstruction"]),
                        "kind": "counterexample-in-model-class",
                        "force": "refutes-claim-in-scope",
                        "faithful": True,
                        "semantics_digest": LOCKED,
                    },
                },
            )
            pat.pairs.append(
                {"rank": rank, "entries": list(entries), **{k: c[k] for k in ("form", "other", "signatures")}}
            )
            pat.differences.append(int(c["negative_difference"]))
            pat.obstructions.append(str(c["obstruction"]))
            if rank not in pat.ranks:
                pat.ranks.append(rank)
    return pat


def _screen(call: Call, c: Conjecture) -> None:
    _require(
        call,
        {
            "judgment": "cjg_candidate",
            "authorised": AUTHORISED,
            "candidate": {
                "derivation": "grammatical",
                "reported_supported": False,
                "completeness": False,
                "implications": [],
                "transform": c.transform,
                "scope": AUTHORISED[:3],
                "formal": c.statement,
                "obligation": "",
                "dispatched": False,
            },
        },
    )


FALSIFIERS = [
    {
        "class": "small-model-search",
        "bound": "the declared finite spaces of entries and ranks",
        "checker": "gaimua-kernel",
        "faithfulness": "exact: the local data and signatures of R1",
        "semantics": "a certified pair is a replayed refutation",
    },
    {
        "class": "boundary-mutation",
        "bound": "the modulus doubled",
        "checker": "gaimua-kernel",
        "faithfulness": "exact",
        "semantics": "a certified pair refutes the mutated candidate only",
    },
]


@implements("GM-RMD-035", "GM-RMD-036", "GM-RMD-037", "GM-RMD-038", "GM-RMD-039")
def propose(call: Call, pat: Pattern) -> list[Conjecture]:
    """C2: the determination candidate of a pattern and its boundary, each screened and with its falsifiers."""
    q = pat.modulus
    scope = {"forms": "diagonal over Q, nonzero integer entries", "places": "2 and the odd primes dividing the entries"}
    main = Conjecture(
        f"C-det-mod-{q}",
        "determination",
        f"equal local data at the places of the entries force s₋ ≡ s₋' (mod {q})",
        {**scope, "modulus": q},
        "judge determines_mod",
        pat.obstructions,
        "weaken-conclusion",
    )
    if q <= 1 or not pat.differences:
        main.standing = "screened-out"
        return [main]
    boundary = Conjecture(
        f"C-det-boundary-{q}",
        "boundary",
        f"the local data at the places of the entries decide the signature exactly for ranks below {q}",
        {**scope, "below_rank": q},
        "judge determines (rank < q) and judge determines_mod (rank ≥ q, a certified pair)",
        pat.obstructions,
        "restrict-class",
        parents=[main.id],
    )
    main.children.append(boundary.id)
    for c in (main, boundary):
        _screen(call, c)
        _require(call, {"judgment": "cjg_falsifiers", "applicable": ["small-model-search"], "falsifiers": FALSIFIERS})
    return [main, boundary]


def _standing(call: Call, c: Conjecture) -> None:
    v = _require(call, {"judgment": "cjg_outcomes", "outcomes": c.outcomes, "rank": 0, "reading": "investigation"})
    c.standing = "live" if v["standing"] == "live" else "removed"


def judge_standing(call: Call, c: Conjecture) -> None:
    """The standing of `c` from its outcomes, judged by the kernel (`cjg_outcomes`)."""
    _standing(call, c)


@implements("GM-RMD-077", "GM-RMD-078")
def certify_counterexample(call: Call, c: Conjecture, req: dict[str, Any], v: dict[str, Any]) -> dict[str, Any]:
    """Chapter 78: the refuting pair as a counterexample certificate (`cex_certify`).

    The pair is found and evaluated by one kernel judgment (`determines_mod`), so the evaluator shares the producer's
    path and the certificate is declared non-independent; the witness is the quantified pair and the false body
    (equal local data, `s₋` apart modulo q).
    """
    evidence = {
        "backend_found": True,
        "decodes_in_class": True,
        "claim_falsified": True,
        "evaluator_shares_solver": True,
        "declared_non_independent": True,
        "witness": {"shape": "universal", "location": ["quantified-values", "false-body"]},
        "target_binding": f"{c.id}: {c.statement}",
        "environment_binding": "gaimua-kernel judge determines_mod (GaiMua.Discover.determinesMod_sound)",
        "fragment": "diagonal forms over Q with nonzero integer entries",
    }
    digest = hashlib.sha256(
        json.dumps({"request": req, "form": v.get("form"), "other": v.get("other")}, sort_keys=True).encode()
    ).hexdigest()
    return _require(call, {"judgment": "cex_certify", "evidence": evidence, "digest": digest})


@implements("GM-RMD-040")
def falsify(call: Call, c: Conjecture, spaces: list[tuple[tuple[int, ...], int]]) -> Conjecture:
    """C3: the falsifier on every space; a replayed refutation removes the candidate, nothing else changes it."""
    q = int(c.scope["modulus"])
    for entries, rank in spaces:
        req = {"judgment": "determines_mod", "entries": list(entries), "rank": rank, "primes": places(entries),
               "modulus": q}  # fmt: skip
        v = _value(call("judge", req))
        cls = v.get("class")
        c.evidence.append({"entries": list(entries), "rank": rank, "class": cls})
        if cls == "counterexample":
            c.outcomes.append("replayed-refutation")
            c.evidence[-1].update(form=v.get("form"), other=v.get("other"))
            c.evidence[-1]["certificate"] = certify_counterexample(call, c, req, v)
            break
        if cls == "holds":
            c.outcomes.append("no-refutation-within-bound")
            c.evidence[-1]["bounded"] = _require(
                call,
                {
                    "judgment": "cex_unknown",
                    "completed": True,
                    "coverage": f"every form of rank {rank} with entries {list(entries)}",
                    "relabelled": "",
                },
            )
            c.lemmas.append({"statement": f"on the forms of rank {rank} with entries {list(entries)}, equal local data "
                             f"at {places(entries)} force s₋ ≡ s₋' (mod {q})", "theorem": "GaiMua.Discover."
                             "determinesMod_sound", "judgment": req})  # fmt: skip
        else:
            c.outcomes.append("unknown")
    _standing(call, c)
    return c


@implements("GM-RMD-040")
def check_boundary(call: Call, c: Conjecture, spaces: list[tuple[tuple[int, ...], int]]) -> Conjecture:
    """C3 for the boundary: determined below the rank, a certified undecided pair at the rank."""
    q = int(c.scope["below_rank"])
    for entries, rank in spaces:
        req = {"judgment": "determines", "entries": list(entries), "rank": rank, "primes": places(entries)}
        v = _value(call("judge", req))
        cls = v.get("class")
        c.evidence.append({"entries": list(entries), "rank": rank, "class": cls})
        if cls not in ("determined", "local-invariant-obstruction"):
            c.outcomes.append("unknown")
            continue
        if (cls == "determined") != (rank < q):
            c.outcomes.append("replayed-refutation")
            break
        c.outcomes.append("no-refutation-within-bound")
        what = "the local data decide the signature" if rank < q else "a certified pair is not decided"
        c.lemmas.append({"statement": f"rank {rank}, entries {list(entries)}: {what}", "judgment": req})
    _standing(call, c)
    return c


@implements("GM-RMD-041")
def value(c: Conjecture, pat: Pattern) -> dict[str, Any]:
    """C4: an investigation order, never a status (§75.3.2)."""
    q = int(c.scope.get("modulus") or c.scope.get("below_rank") or 1)
    explained = sum(1 for d in pat.differences if d % q == 0)
    return {
        "reading": "investigation order only; changes no status or proof field",
        "survived": c.standing == "live",
        "conditional_efficacy": {
            "implication": "GaiMua.Discover.mod_determines: under the candidate, every rank below q is decided",
            "obstructions_explained": explained,
            "obstructions_total": len(pat.differences),
        },
        "target_relevance": TARGET,
        "generality": {"spaces": len(c.evidence), "ranks": sorted({int(e["rank"]) for e in c.evidence})},
        "simplicity": len(c.statement),
    }


# the classes of a kernel-decided space: `determines` (decided, or a certified undecided pair), `determines_mod`
# (holds)
DECIDED: Final = ("determined", "local-invariant-obstruction", "holds")


def implications(c: Conjecture) -> list[dict[str, str]]:
    """The implications behind a candidate's conditional efficacy, with the kernel's outcome.

    One per finite space the kernel decided under the candidate (a `determines` or `determines_mod` judgment of ring
    R1).
    """
    return [
        {
            "implication": f"{c.id} ⇒ rank {e['rank']}, entries {e['entries']}: {e['class']}",
            "outcome": "Success" if e.get("class") in DECIDED else "Unknown",
        }
        for e in c.evidence
        if "rank" in e and "entries" in e
    ]


@implements("GM-TGD-009")
def rank(call: Call, cs: list[Conjecture], targets: dict[str, int] | None = None) -> list[str]:
    """C4 through the kernel (`prm_order`): the investigation order of the portfolio, never a status.

    Survival is the standing; conditional efficacy counts only kernel-decided implications; target relevance is the
    weight of the targets and candidates reachable over the declared implication DAG (a candidate supports its
    parents, every top candidate its target); unity is the number of distinct spaces of entries; depth the number of
    falsifier runs survived; novelty is 0, since every candidate here is a rediscovery and no level is claimed;
    simplicity is the statement's length.
    """
    weights = targets if targets is not None else {TARGET: 10}
    edges = [(c.id, p) for c in cs for p in c.parents] + [(c.id, TARGET) for c in cs if not c.parents]
    keys = [
        promote.ValueKey(
            c.id,
            c.standing == "live",
            implications(c),
            promote.relevance(call, edges, weights, c.id),
            len({tuple(e["entries"]) for e in c.evidence if "entries" in e}),
            sum(1 for o in c.outcomes if o == "no-refutation-within-bound"),
            0,
            len(c.statement),
        )
        for c in cs
    ]
    return promote.order(call, keys)


@implements("GM-TGD-004")
def recurse(call: Call, c: Conjecture, bound: int = 12) -> Conjecture:
    """C5: the sub-conjecture the general statement needs (the product formula), with its falsifier."""
    sub = Conjecture(
        "C-hilbert-reciprocity",
        "sub-conjecture",
        "the product of the Hilbert symbols (a, b)_v over the places v dividing 2ab and the real place is 1",
        {"a, b": f"nonzero integers of absolute value at most {bound}", "symbol": "GaiMua.Attack.hilbert"},
        "judge hilbert_reciprocity",
        [],
        "intermediate-lemma",
        parents=[c.id],
    )
    v = _value(call("judge", {"judgment": "hilbert_reciprocity", "bound": bound}))
    sub.evidence.append({"bound": bound, "class": v.get("class"), "pairs": v.get("pairs")})
    sub.outcomes.append("replayed-refutation" if v.get("class") == "counterexample" else "no-refutation-within-bound")
    _standing(call, sub)
    c.children.append(sub.id)
    c.reductions.append(
        {
            "claim": f"{c.id} ⇐ {sub.id} ∧ (the square class at every finite place determines the discriminant)",
            "status": "proposed, not proved",
            "reading": "the product formula determines the real Hasse invariant (-1)^(s₋(s₋-1)/2) from the finite "
            "ones; with the sign of the discriminant this gives s₋ modulo 4",
        }
    )
    return sub


PATH = [
    "SCHEMA_VALIDATED", "TARGET_LOCKED", "CORPUS_SNAPSHOTS_VALIDATED", "BUDGET_VALIDATED", "OBSTRUCTIONS_REPLAYED",
    "SIGNATURES_NORMALIZED", "CANDIDATES_GENERATED", "SCOPE_SCREENED", "ELABORATION_SCREENED", "FALSIFIERS_COMPILED",
    "CHEAP_FALSIFIERS_RUN", "DUPLICATES_ANALYSED", "RANKED_FOR_INVESTIGATION", "PACKAGE_SEALED",
]  # fmt: skip


@implements("GM-RMD-042", "GM-RMD-043", "GM-RMD-045")
def seal(call: Call, cs: list[Conjecture]) -> dict[str, Any]:
    """C6: the path through `SM-CONJECTURE-GENERATION`, the novelty outcome and the sealed package."""
    _require(call, {"judgment": "cjg_path", "path": PATH})
    nov = _require(call, {"judgment": "cjg_novelty", "coverage_complete": False, "claim_new": False})
    pkg = _require(
        call,
        {
            "judgment": "cjg_seal",
            "exhausted": False,
            "exhausted_stage": "",
            "partial_outcomes": [o for c in cs for o in c.outcomes],
        },
    )
    status = _require(call, {"judgment": "nov_status", "status": "novelty-unresolved", "labels": 7, "metric": ""})
    _require(call, {"judgment": "nov_publish", "form": PUBLISHED, "coverage": COVERAGE})
    return {
        **pkg,
        "novelty": nov["novelty"],
        "analyzer_status": status["analyzer_status"],
        "published": {"form": PUBLISHED, "coverage": COVERAGE},
        "candidates": [c.id for c in cs],
    }


PUBLISHED: Final = "novelty-unresolved-pending-review"
COVERAGE: Final = "the declared finite spaces of entries and ranks; no literature search (external status Q)"
CATEGORIES: Final = ["live", "removed", "screened-out"]
RECORD: Final = ["question", "snapshots", "graph", "judgments", "interventions", "exit"]
EDGE: Final = ["contracts", "authority", "capability", "freshness", "idempotency", "failure"]


@implements("GM-RMD-089", "GM-RMD-090")
def freeze_campaign(call: Call, run: str) -> dict[str, Any]:
    """Chapter 79: the campaign record frozen before any node runs (`cmp_freeze`), its six epochs distinct."""
    epochs = [f"{e}:{run}" for e in ("world", "language", "target", "treaty", "environment", "campaign")]
    _require(
        call,
        {
            "judgment": "cmp_freeze",
            "parts": RECORD,
            "frozen_before_run": True,
            "edges": [EDGE],
            "epoch_ids": epochs,
        },
    )
    return {"run": run, "record": RECORD, "epochs": epochs}


@implements("GM-RMD-100")
def close_campaign(call: Call, cs: list[Conjecture]) -> dict[str, Any]:
    """Chapter 79: the closure ledger counted by standing, zeros included (`cmp_ledger`).

    The disposition is `CLOSED_PARTIAL` while a candidate stays live and none is proved: the manifest decides it, and
    a closed campaign is not a mathematical result.
    """
    counts = [(k, sum(1 for c in cs if c.standing == k)) for k in CATEGORIES]
    _require(
        call,
        {
            "judgment": "cmp_ledger",
            "categories": CATEGORIES,
            "reported": [{"category": k, "count": n} for k, n in counts],
            "disposition": "CLOSED_PARTIAL",
            "decided_by_manifest": True,
            "reported_as_theorem": False,
        },
    )
    return {"disposition": "CLOSED_PARTIAL", "counts": dict(counts)}
