"""The demonstration campaigns of M3.5 (M3.5-PLAN §3, M3.5-5; acceptance C5).

**D1, local to global.** The statement `∀ n : ℤ, n³ ≡ 0, 1 or 8 (mod 9)` is attacked on the cover of ℤ by the three
residue classes mod 3. Each cover member is a local task (its goal frozen by digest) proved by the local attack
engine; the cover itself is a local task; the global proof is assembled from the three local receipts and the cover
by the local-to-global rule for a property (sections of a presheaf of propositions agree on overlaps by proof
irrelevance, so the cover and the local proofs are all the gluing needs), and only the kernel's `check` of the
assembled statement makes it a theorem.

**D2, a certified obstruction changes the tool.** The finite shape of Lefschetz's conjecture B: on `H = ℚ³` with the
operator `L` (the companion matrix of `(x − 1)(x − 2)(x − 3)`), is `L⁻¹` a ℚ-combination of the known
correspondences `{1, L}`? Round 1: the span route of ring R1 certifies that it is not (`span_sound`), and the
obstruction enters the ledger. The registered remedy of a span obstruction is to add a new generator — here the
composite `L ∘ L` of known correspondences. Round 2: the span route finds the coefficients of `L⁻¹` in `{1, L, L²}`,
and the identity `L · (c₀ + c₁ L + c₂ L²) = 1` is proved by the attack engine and checked by the kernel.

Both campaigns are toy-scale demonstrations of the mechanism, not mathematical results; everything they record is a
kernel judgment or a ring-R1 certificate.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass, field
from fractions import Fraction
from typing import Any, cast

from gaimua.attack.obstruction import CertifiedObstruction, ObstructionLedger, certify
from gaimua.attack.search import Attempt, Budget, Engine, search
from gaimua.attack.tasks import LocalTask
from gaimua.proposers.protocol import sha256_text

Call = Callable[[str, dict[str, Any]], dict[str, Any]]
EngineFor = Callable[[LocalTask], Engine]


@dataclass(slots=True)
class DemoRecord:
    """What a demonstration did, step by step, with the digests that make it replayable."""

    name: str
    steps: list[dict[str, Any]] = field(default_factory=list[dict[str, Any]])
    outcome: str = "Unknown"

    def add(self, step: str, **data: Any) -> None:
        """Record one step."""
        self.steps.append({"step": step, **data})


def attack(task: LocalTask, engine_for: EngineFor) -> Attempt:
    """Run the local attack engine on one task; the proof is accepted only if it proves the frozen goal."""
    att = search(task.statement, engine_for(task), task.budget, task.intro)
    task.require_goal(att.statement)
    return att


def indent(proof: str, by: int) -> str:
    """Indent every line after the first, so a `by` block can sit inside a `have`."""
    lines = proof.split("\n")
    return "\n".join([lines[0], *[" " * by + ln for ln in lines[1:]]])


# ---------------------------------------------------------------------------------------------------- D1

D1_P = "n ^ 3 % 9 = 0 ∨ n ^ 3 % 9 = 1 ∨ n ^ 3 % 9 = 8"
D1_GLOBAL = f"∀ n : ℤ, {D1_P}"
COVERS = (3, 9)


def d1_tasks(m: int, budget: Budget) -> tuple[list[LocalTask], LocalTask]:
    """The local tasks of the cover of ℤ by the residue classes mod m, and the cover task."""
    local = [
        LocalTask(
            "Z",
            f"n ≡ {r} (mod {m})",
            f"∀ n : ℤ, n % {m} = {r} → {D1_P}",
            intro=("intro n h",),
            budget=budget,
            source=f"D1 cover member mod {m}",
        )
        for r in range(m)
    ]
    cases = " ∨ ".join(f"n % {m} = {r}" for r in range(m))
    cover = LocalTask(
        "Z", f"cover mod {m}", f"∀ n : ℤ, {cases}", intro=("intro n",), budget=budget, source=f"D1 cover mod {m}"
    )
    return local, cover


def d1_assemble(m: int, local_proofs: list[str], cover_proof: str, cover_statement: str) -> str:
    """The global proof from the local receipts and the cover, by cases on the cover."""
    lines = ["by"]
    for r, pr in enumerate(local_proofs):
        lines.append(f"  have L{r} : ∀ n : ℤ, n % {m} = {r} → {D1_P} := {indent(pr, 4)}")
    lines.append(f"  have C : {cover_statement} := {indent(cover_proof, 4)}")
    pattern = " | ".join(["h"] * m)
    lines += [
        "  intro n",
        f"  rcases C n with {pattern}",
        "  exacts [" + ", ".join(f"L{r} n h" for r in range(m)) + "]",
    ]
    return "\n".join(lines)


def run_d1(engine_for: EngineFor, check: Callable[[str, str], dict[str, Any]], budget: Budget) -> DemoRecord:
    """D1: local attacks on the members of a cover, glued by the kernel's check.

    A local task the engine cannot prove within its budget leaves a diagnostic; the change of tool for a local
    failure is to refine the cover (mod 3, then mod 9), and the earlier round stays in the record.
    """
    rec = DemoRecord("D1-local-to-global")
    for m in COVERS:
        local, cover = d1_tasks(m, budget)
        proofs: list[str] = []
        failed = ""
        for task in [*local, cover]:
            att = attack(task, engine_for)
            rec.add(
                "local-attack",
                cover=m,
                context=task.context,
                goal_sha256=task.goal_sha256,
                outcome=att.outcome,
                proof=att.proof,
                expansions=att.expansions,
                kernel_calls=att.kernel_calls,
                seconds=round(att.seconds, 2),
            )
            if att.outcome != "Success":
                failed = task.context
                break
            proofs.append(att.proof)
        if failed:
            rec.add(
                "diagnostic",
                cover=m,
                context=failed,
                reading="the local task was not proved within its budget",
                change_of_tool="refine the cover" if m != COVERS[-1] else "none left",
            )
            continue
        glued = d1_assemble(m, proofs[:m], proofs[m], cover.statement)
        verdict = check(D1_GLOBAL, glued)
        rec.add(
            "glue",
            cover=m,
            statement=D1_GLOBAL,
            statement_sha256=sha256_text(D1_GLOBAL),
            proof=glued,
            kernel=verdict.get("tag"),
            axioms=cast(dict[str, Any], verdict.get("value") or {}).get("axioms"),
        )
        rec.outcome = "Success" if verdict.get("tag") == "Success" else "glue refused"
        return rec
    rec.outcome = "no cover was proved"
    return rec


# ---------------------------------------------------------------------------------------------------- D2

Matrix = list[list[Fraction]]
L_D2: Matrix = [[Fraction(x) for x in row] for row in ((0, 0, 6), (1, 0, -11), (0, 1, 6))]


def mat_mul(a: Matrix, b: Matrix) -> Matrix:
    """The product of two square matrices over ℚ."""
    n = len(a)
    return [[sum((a[i][k] * b[k][j] for k in range(n)), Fraction(0)) for j in range(n)] for i in range(n)]


def identity(n: int) -> Matrix:
    """The identity matrix of size n."""
    return [[Fraction(int(i == j)) for j in range(n)] for i in range(n)]


def inverse(a: Matrix) -> Matrix:
    """Gauss–Jordan over ℚ (the operator is invertible: its eigenvalues are 1, 2, 3)."""
    n = len(a)
    m = [[*row, *identity(n)[i]] for i, row in enumerate(a)]
    for c in range(n):
        p = next(r for r in range(c, n) if m[r][c] != 0)
        m[c], m[p] = m[p], m[c]
        m[c] = [x / m[c][c] for x in m[c]]
        for r in range(n):
            if r != c and m[r][c] != 0:
                f = m[r][c]
                m[r] = [x - f * y for x, y in zip(m[r], m[c], strict=True)]
    return [row[n:] for row in m]


def flat(a: Matrix) -> list[list[int]]:
    """A matrix as a vector of ℚ in the kernel's wire form `[num, den]`."""
    return [[x.numerator, x.denominator] for row in a for x in row]


def lean_matrix(a: Matrix) -> str:
    """The matrix in Lean's `!![…]` notation, entries as rationals."""

    def q(x: Fraction) -> str:
        return str(x.numerator) if x.denominator == 1 else f"({x.numerator} / {x.denominator} : ℚ)"

    return "!![" + "; ".join(", ".join(q(x) for x in row) for row in a) + "]"


def run_d2(call: Call, ledger: ObstructionLedger, engine_for: EngineFor, budget: Budget) -> DemoRecord:
    """D2: round 1 certifies the span obstruction; the remedy adds L²; round 2 proves the inverse identity."""
    rec = DemoRecord("D2-obstruction-changes-tool")
    target = inverse(L_D2)
    gens = {"1": identity(3), "L": L_D2}
    req = {"judgment": "span_obstruction", "generators": [flat(g) for g in gens.values()], "target": flat(target)}
    rep = call("judge", req)
    ob = certify(req, rep)
    rec.add(
        "round-1",
        generators=list(gens),
        reply_class=cast(dict[str, Any], rep["outcome"].get("value") or {}).get("class"),
        certified=isinstance(ob, CertifiedObstruction),
    )
    if ob is None:
        rec.outcome = "round 1 did not certify an obstruction"
        return rec
    receipt = ledger.admit(ob)
    rec.add("ledger", event_id=receipt.event_id, obstruction=ob.digest, theorem=ob.theorem)
    # the registered remedy of a span obstruction: close the generators under composition (a new cycle, L ∘ L)
    gens["L²"] = mat_mul(L_D2, L_D2)
    rec.add("change-of-tool", remedy="add the composite of known correspondences", new_generator="L²")
    req2 = {"judgment": "span_obstruction", "generators": [flat(g) for g in gens.values()], "target": flat(target)}
    rep2 = call("judge", req2)
    v2 = cast(dict[str, Any], rep2["outcome"].get("value") or {})
    if v2.get("class") != "in-span":
        rec.add("round-2", reply_class=v2.get("class"))
        rec.outcome = "round 2 found no coefficients"
        return rec
    coeffs = [Fraction(int(n), int(d)) for n, d in cast(list[list[int]], v2["coefficients"])]
    rec.add("round-2", reply_class="in-span", coefficients=[str(c) for c in coeffs])
    a = lean_matrix(L_D2)
    comb = " + ".join(
        f"({c.numerator} / {c.denominator} : ℚ) • {m}"
        for c, m in zip(coeffs, ["(1 : Matrix (Fin 3) (Fin 3) ℚ)", a, f"({a} * {a})"], strict=True)
    )
    stmt = f"({a} : Matrix (Fin 3) (Fin 3) ℚ) * ({comb}) = 1"
    task = LocalTask("Q^3", "Lefschetz inverse", stmt, budget=budget, source="D2 round 2")
    att = attack(task, engine_for)
    rec.add(
        "identity",
        statement=stmt,
        goal_sha256=task.goal_sha256,
        outcome=att.outcome,
        proof=att.proof,
        expansions=att.expansions,
        kernel_calls=att.kernel_calls,
        seconds=round(att.seconds, 2),
    )
    rec.outcome = "Success" if att.outcome == "Success" else "identity not proved"
    return rec
