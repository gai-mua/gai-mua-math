"""The invention loop: from the engine's own receipts to a new operator (M4-6; M4-PLAN §1.6, ALG-115).

1. **Anti-unification.** The resolving terms of accepted campaigns (the generators that carried a nonzero coefficient
   in a combination `checkB` accepted) are generalized pairwise by typed anti-unification (`lgg`): equal structure is
   kept, a disagreement becomes a hole whose sort is the join of the sorts of the two subterms — `P1` (a class pulled
   back by `pr₁`, a monomial in the `pr₁*` atoms), `P2`, `F` (a monomial in the pulled-back factor diagonals), `K` (any
   class). A template is kept when its holes are of the sorts `P1`, `P2`, `F` (an operator whose arguments are
   algebraic classes of a definite kind, not the whole language) and it generalizes resolving terms of at least two
   worlds.
2. **Forging.** A template becomes a Lean definition, `def name (x₁ … : KTerm) : CTerm`, with the obligation that it
   preserves algebraicity, `∀ w (A : Algebraicity w) x₁ …, A.algC (evalC w (name x₁ …))`. The obligation is proved by
   the engine's own local attack (`gaimua.attack.search` with a GAI-MUA proposer — the premise index, the symbolic
   portfolio or the local model); the definition and the theorem are admitted as a Lean-carried world
   (`world.admit`, `GaiMua.Discover.admit_sound`).
3. **Promotion.** An admitted operator with a proved obligation and support in two worlds is promoted into the
   operator registry only through the kernel's gate (`gaimua.discover.promote`, `GaiMua.Discover.Promote.gate`:
   novelty vector, reward record, robust non-domination, the exact head; append-only, with its lineage and
   rollback); from then on it is a candidate source of the generation search
   (`operator_source`), ahead of the language. A removal whose resolving term comes from a promoted operator is an
   *invented* Aha event (`gaimua.discover.aha`).

Nothing here is trusted: the definition and its theorem are the kernel's, and an operator only proposes candidates
the kernel then judges.
"""

from __future__ import annotations

from collections.abc import Callable, Iterator
from dataclasses import dataclass, field
from itertools import product as iproduct
from typing import Any, cast

from gaimua.attack.search import Attempt, Budget, Engine, search
from gaimua.discover import corr
from gaimua.discover.aha import Aha, AhaLedger
from gaimua.discover.corr import Term, World
from gaimua.discover.promote import Decision, Entry, Registry
from gaimua.discover.worlds import Admission, Decl, Witness, WorldSpec, admit
from gaimua.store.eventlog import EventLog, EventReceipt
from gaimua.trace import implements

Call = Callable[[str, dict[str, Any]], dict[str, Any]]
SORTS = ("P1", "P2", "F")

# ----------------------------------------------------------------------------------------- anti-unification


def sort_of(t: Term) -> str:
    """The sort of a class term: `P1`, `P2`, `F` when it is a cup monomial of one kind of atom, else `K`."""
    if t[0] == "pull1":
        return "P1"
    if t[0] == "pull2":
        return "P2"
    if t[0] == "fdiag":
        return "F"
    if t[0] == "cup":
        a, b = sort_of(t[1]), sort_of(t[2])
        return a if a == b else "K"
    if t[0] == "hole":
        return str(t[1])
    return "K"


def _join(a: str, b: str) -> str:
    return a if a == b else "K"


def lgg(s: Term, t: Term) -> Term:
    """The least general generalization of two terms, holes typed by the join of the sorts they replace."""
    if s == t:
        return s
    if s[0] == t[0] and s[0] in ("act",):
        return ("act", lgg(s[1], t[1]))
    if s[0] == t[0] and s[0] in ("cup", "add", "comp"):
        return (s[0], lgg(s[1], t[1]), lgg(s[2], t[2]))
    if s[0] in ("act", "comp") or t[0] in ("act", "comp"):
        return ("hole", "C")
    return ("hole", _join(sort_of(s), sort_of(t)))


def holes(t: Term) -> list[str]:
    """The sorts of the holes, left to right."""
    if t[0] == "hole":
        return [str(t[1])]
    return [h for c in t[1:] if isinstance(c, tuple) for h in holes(cast(Term, c))]


def matches(tpl: Term, t: Term) -> bool:
    """Whether `t` is an instance of `tpl` (a hole of sort `σ` takes a term of sort `σ`)."""
    if tpl[0] == "hole":
        return tpl[1] in ("K", "C") or sort_of(t) == tpl[1]
    if tpl[0] != t[0] or len(tpl) != len(t):
        return False
    return all(
        matches(cast(Term, a), cast(Term, b)) if isinstance(a, tuple) else a == b
        for a, b in zip(tpl[1:], t[1:], strict=True)
    )


@dataclass(frozen=True, slots=True)
class Receipt:
    """A resolving term of an accepted campaign, with its world and the source that proposed it."""

    world: str
    term: Term
    origin: str = "language"


@dataclass(slots=True)
class Template:
    """A mined operator: the template, the receipts it generalizes, the worlds they come from."""

    term: Term
    support: list[Receipt] = field(default_factory=list[Receipt])

    @property
    def worlds(self) -> set[str]:
        """The worlds of the support."""
        return {r.world for r in self.support}


def mine(receipts: list[Receipt], min_worlds: int = 2) -> list[Template]:
    """The templates of typed holes generalizing receipts of at least `min_worlds` worlds, most supported first."""
    found: dict[Term, Template] = {}
    for i, a in enumerate(receipts):
        for b in receipts[i + 1 :]:
            if a.world == b.world:
                continue
            g = lgg(a.term, b.term)
            hs = holes(g)
            if not hs or any(h not in SORTS for h in hs) or g[0] != "act":
                continue
            if g not in found:
                found[g] = Template(g, [r for r in receipts if matches(g, r.term)])
    out = [t for t in found.values() if len(t.worlds) >= min_worlds]
    return sorted(out, key=lambda t: (-len(t.worlds), -len(t.support), corr.size(t.term)))


# ------------------------------------------------------------------------------------------ instantiation


def monomials(w: World, sort: str, cups: int) -> list[Term]:
    """The cup monomials of one kind of atom, up to `cups` cups, one per value."""
    if sort == "P1":
        base = [corr.pull1(a) for a in range(len(w.classes))]
    elif sort == "P2":
        base = [corr.pull2(a) for a in range(len(w.classes))]
    else:
        base = [corr.fdiag(s) for s in range(len(w.fdiags))]
    seen: set[Any] = set()
    level: list[tuple[Term, corr.Sparse]] = []
    for t in base:
        v = corr.eval_k(w, t)
        if v and corr.value_key(v) not in seen:
            seen.add(corr.value_key(v))
            level.append((t, v))
    out = [t for t, _ in level]
    for _ in range(cups):
        nxt: list[tuple[Term, corr.Sparse]] = []
        for t, v in level:
            for a in base:
                u = corr.cup2(w, v, corr.eval_k(w, a))
                if u and corr.value_key(u) not in seen:
                    seen.add(corr.value_key(u))
                    nxt.append((corr.cup(t, a), u))
        out.extend(t for t, _ in nxt)
        level = nxt
    return out


def fill(tpl: Term, args: list[Term]) -> Term:
    """The template with its holes filled left to right."""
    it = iter(args)

    def go(t: Term) -> Term:
        if t[0] == "hole":
            return next(it)
        return (t[0], *(go(cast(Term, c)) if isinstance(c, tuple) else c for c in t[1:]))

    return go(tpl)


@dataclass(frozen=True, slots=True)
class Operator:
    """A promoted operator: its name, template, and the world digest of its admission."""

    name: str
    template: Term
    world: str

    def source(self, cups: int) -> corr.Source:
        """The operator as a candidate source of the generation search."""

        def gen(w: World) -> Iterator[tuple[Term, str]]:
            choices = [monomials(w, s, cups) for s in holes(self.template)]
            for args in iproduct(*choices):
                yield fill(self.template, list(args)), self.name

        return gen


# ----------------------------------------------------------------------------------------------- forging

NS = "GaiMua.Discover"


def lean_of(t: Term, names: list[str]) -> str:
    """The template as a Lean term, its holes named by `names` left to right."""
    it = iter(names)

    def go(u: Term) -> str:
        op = u[0]
        if op == "hole":
            return next(it)
        if op == "diag":
            return f"{NS}.KTerm.diag"
        if op == "fdiag":
            return f"({NS}.KTerm.fdiag {u[1]})"
        if op == "pull1":
            return f"({NS}.KTerm.pull₁ {u[1]})"
        if op == "pull2":
            return f"({NS}.KTerm.pull₂ {u[1]})"
        if op in ("cup", "add"):
            return f"({NS}.KTerm.{op} {go(u[1])} {go(u[2])})"
        if op == "act":
            return f"({NS}.CTerm.act {go(u[1])})"
        return f"({NS}.CTerm.comp {go(u[1])} {go(u[2])})"

    return go(t)


def obligation(tpl: Term, body: str | None = None) -> str:
    """`∀ w (A : Algebraicity w) x₁ …, A.algC (evalC w body)`."""
    xs = [f"x{i}" for i in range(len(holes(tpl)))]
    binders = f" ({' '.join(xs)} : {NS}.KTerm)" if xs else ""
    term = body if body is not None else lean_of(tpl, xs)
    return f"∀ (w : {NS}.KWorld) (A : {NS}.Algebraicity w){binders}, A.algC ({NS}.evalC w {term})"


@dataclass(slots=True)
class Forging:
    """The result of forging one template: the proof search of its obligation and the world admission."""

    name: str
    template: Term
    attempt: Attempt
    admission: Admission | None = None
    spec: WorldSpec | None = None
    sealed: dict[str, Any] = field(default_factory=dict[str, Any])


@implements("GM-TGD-001", "GM-TGD-005", "GM-RMD-059")
def forge(call: Call, tpl: Term, name: str, engine: Engine, budget: Budget) -> Forging:
    """Prove the template's obligation with the engine's local attack, then admit the operator as a world.

    The proof the search found is sealed as a producer candidate (Chapter 77, `prf_seal`): no open goal, sealed from
    the elaborator's state, checked by the kernel; it carries no proof status and no promotion eligibility of its own,
    which only the world admission and the promotion gate give.
    """
    xs = [f"x{i}" for i in range(len(holes(tpl)))]
    stmt = obligation(tpl)
    att = search(stmt, engine, budget, start=(f"intro w A {' '.join(xs)}".strip(),))
    f = Forging(name, tpl, att)
    if att.outcome != "Success":
        return f
    candidate = {
        "residual_goals": 0,
        "holes": 0,
        "sealed_from": "elaborator-state",
        "external_answers": [],
        "evidence": ["kernel-check"],
        "verified_by": "kernel",
    }
    sealed = cast(dict[str, Any], call("judge", {"judgment": "prf_seal", "candidate": candidate}).get("outcome") or {})
    f.sealed = cast(dict[str, Any], sealed.get("value") or {"refusal": sealed})
    args = " ".join(f"({x} : {NS}.KTerm)" for x in xs)
    applied = f"({name} {' '.join(xs)})" if xs else name
    decls = (
        Decl(name, "definition", f"def {name} {args} : {NS}.CTerm :=\n  {lean_of(tpl, xs)}"),
        Decl(
            f"{name}_algebraic",
            "theorem",
            f"theorem {name}_algebraic : {obligation(tpl, applied)} :=\n  {att.proof}",
        ),
    )
    witness = f"{name} {' '.join(f'{NS}.KTerm.diag' for _ in xs)}".strip()
    spec = WorldSpec(f"operator-{name}", decls, (Witness(f"{NS}.CTerm", witness),))
    f.spec = spec
    f.admission = admit(call, spec)
    return f


@implements("GM-TGD-006", "GM-TGD-008")
class OperatorRegistry:
    """The promoted operators: entries of kind `operator` of the gated registry (`gaimua.discover.promote`).

    An operator is promoted only through the kernel's gate: its obligation proved by the kernel, its world admitted,
    receipts of two worlds, its novelty level N2 kept from evidence (template, worlds, preservation theorem,
    admission), its reward record, robust non-domination by the active operators of the same template, the current
    head; its parents are the promoted operators whose terms its support contains.
    """

    KIND = "operator"

    def __init__(self, log: EventLog, call: Call) -> None:
        self.registry = Registry(log, call)
        self.decisions: list[Decision] = []

    def entry(self, t: Template, f: Forging) -> Entry:
        """The registry entry of a forged template."""
        admitted = f.admission is not None and f.admission.admitted
        world = f.admission.world if f.admission is not None else ""
        parents = sorted({r.origin for r in t.support if r.origin not in ("language", "seed")})
        return Entry(
            f.name,
            self.KIND,
            corr.show(t.term),
            f.attempt.outcome,
            admitted,
            sorted(t.worlds),
            ["N2"],
            {
                "template": corr.show(t.term),
                "worlds": len(t.worlds),
                "preservation_theorem": f"GaiMuaWorld.{f.name}_algebraic" if f.attempt.outcome == "Success" else "",
                "admission": admitted,
            },
            f.attempt.kernel_calls,
            parents,
            {
                "name": f.name,
                "template": corr.show(t.term),
                "holes": holes(t.term),
                "world": world,
                "obligation": obligation(t.term),
                "proof": f.attempt.proof,
                "support": sorted({f"{r.world}: {corr.show(r.term)}" for r in t.support}),
                "worlds": sorted(t.worlds),
            },
        )

    def promote(self, t: Template, f: Forging) -> EventReceipt | None:
        """Judge the forged operator at the gate; the registry receipt, or None when the kernel refused it."""
        d = self.registry.promote(self.entry(t, f))
        self.decisions.append(d)
        return d.receipt if d.admitted else None

    def operators(self, templates: dict[str, Term]) -> list[Operator]:
        """The active operators, in promotion order (`templates` maps a name to its template term)."""
        return [
            Operator(str(r["entry"]["name"]), templates[str(r["entry"]["name"])], str(r["entry"]["world"]))
            for r in self.registry.active(self.KIND)
            if str(r["entry"]["name"]) in templates
        ]


@implements("GM-TGD-006")
def record_invention(aha: AhaLedger, run: str, gap: corr.Campaign, ops: corr.Campaign) -> dict[str, Any] | None:
    """The invented Aha event of a world, or None.

    It is recorded when the language alone ended in a certified language gap and the same search with the promoted
    operators reached `Λ` through terms of those operators.
    """
    if gap.world != ops.world or gap.outcome != "language-gap" or not gap.gap or ops.outcome != "B":
        return None
    by_ops = [g for g in ops.resolving if ops.origins.get(g, "language") not in ("language", "seed")]
    if not by_ops:
        return None
    names = sorted({ops.origins[g] for g in by_ops})
    a = Aha(
        "invented",
        run,
        len(ops.rounds) - 1,
        gap.gap,
        "language-gap",
        "forgeDefinition",
        "; ".join(corr.show(g) for g in by_ops),
        "GaiMua.Discover.b_sound; " + ", ".join(f"GaiMuaWorld.{n}_algebraic" for n in names),
        ops.final_reply,
        ",".join(names),
        attribution="invention-loop",
        layer=1,
        gap_certificate=gap.gap,
        claimed=("N3",),
        evidence={"language_gap": gap.gap, "acceptance": ops.final_reply.get("tag") == "Success"},
    )
    rec = aha.admit(a)
    return {
        "type": "invented",
        "world": ops.world,
        "gap": gap.gap,
        "resolving": a.resolving_object,
        "operators": names,
        "event": rec.event_id,
    }
