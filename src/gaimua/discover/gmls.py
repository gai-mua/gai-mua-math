"""GMLS as the definition forge: an invented operator's language package, returned through the coupled cycle.

M4-6 (M4-PLAN §1.5; `[GM-TGD-010]`). An operator the invention loop forged (`gaimua.discover.invent.forge`: its
definition admitted as a Lean-carried world, its algebraicity proved by the engine's own local attack) becomes a
language package of four parts, each the kernel's:

1. **definition** — the admitted world (`world.admit`, `GaiMua.Discover.admit_sound`);
2. **notation** — a binary operator symbol whose precedence table the notation forge (ALG-097, `notation_forge`)
   finds and under which every application in the support prints and reads back (`not_print`, `not_parse`);
3. **documentation** — the documented statement "for every world w and class terms x₀, x₁, the correspondence
   op x₀ x₁ is algebraic in w", certified faithful to its Lean form under the declared library (Problem 5,
   `fid_certify`); the Lean form is proved on the forged world from the engine's theorem `op_algebraic` and replayed
   by the kernel (`world.admit` obligations), and the receipt binds to the certificate's seal (`fid_bind`);
4. **the package judgment** — `prm_package` (`GaiMua.Discover.Promote.package`): all three present, the fidelity seal
   equal to the receipt's, no meaning from the name.

The package is then returned to the universe system as an instance of Chapter 55 (`couple`): the coupling manifest
frozen before the first transfer (`cyc_manifest`), its rank witness (`cyc_rank`), the forward envelope of the world
snapshot (`cyc_envelope`, `cyc_evidence`), the deficit judged independently as a language-design defect — either a
certified language gap (the world holds a target the language cannot state) or the receipts the operator compresses
(the language states the pattern only term by term) (`cyc_causal`) — the return
transfer with its own disposition (`cyc_return`), the probe the class does not support refused (`cyc_probe`), an
acceptance that would activate refused (`cyc_fragment`), and the exit with forward closure (`cyc_exit`). The terminal
is a candidate generator, never activated by the cycle: it becomes a generator of the search only through the
promotion gate (`gaimua.discover.promote`).
"""

from __future__ import annotations

import hashlib
import json
from collections.abc import Callable
from dataclasses import dataclass, field
from typing import Any, Final, cast

from gaimua.discover import corr
from gaimua.discover.invent import Forging, holes
from gaimua.discover.worlds import Obligation, WorldSpec, admit
from gaimua.trace import implements

Call = Callable[[str, dict[str, Any]], dict[str, Any]]
NS: Final = "GaiMua.Discover"


class CouplingError(RuntimeError):
    """A judgment of the coupled cycle did not return what the record requires."""


def digest(v: Any) -> str:
    """The SHA-256 of a value's canonical JSON (keys sorted, no spaces): a replay address."""
    return hashlib.sha256(json.dumps(v, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode()).hexdigest()


@dataclass(slots=True)
class Trace:
    """The causal record of the package and the cycle: every request digest and outcome tag, in order."""

    call: Call
    entries: list[dict[str, Any]] = field(default_factory=list[dict[str, Any]])

    def _record(self, stage: str, name: str, params: dict[str, Any], out: dict[str, Any]) -> None:
        self.entries.append(
            {
                "stage": stage,
                "judgment": name,
                "request_digest": digest({"method": name, **params}),
                "tag": out.get("tag"),
                "code": out.get("code", ""),
            }
        )

    def judge(self, stage: str, judgment: str, **params: Any) -> dict[str, Any]:
        """One judgment that must succeed; its value."""
        out = cast(dict[str, Any], self.call("judge", {"judgment": judgment, **params}).get("outcome") or {})
        self._record(stage, judgment, params, out)
        if out.get("tag") != "Success":
            raise CouplingError(f"{stage}/{judgment}: {out}")
        return cast(dict[str, Any], out.get("value") or {})

    def refused(self, stage: str, judgment: str, code: str, **params: Any) -> str:
        """One judgment that must be refused with `code`."""
        out = cast(dict[str, Any], self.call("judge", {"judgment": judgment, **params}).get("outcome") or {})
        self._record(stage, judgment, params, out)
        if out.get("tag") == "Success" or out.get("code") != code:
            raise CouplingError(f"{stage}/{judgment}: expected {code}, got {out}")
        return code


# ------------------------------------------------------------------------------------------------ the package


def library(name: str, arity: int) -> list[dict[str, Any]]:
    """The declared library of the documented statement."""
    return [
        {"word": "world", "const": f"{NS}.KWorld", "kind": "sort", "arity": 0},
        {"word": "class term", "const": f"{NS}.KTerm", "kind": "sort", "arity": 0},
        {"word": name, "const": f"GaiMuaWorld.{name}", "kind": "function", "arity": arity},
        {"word": "algebraic in", "const": f"{NS}.AlgebraicIn", "kind": "relation", "arity": 2},
    ]


def certificate(name: str, arity: int) -> dict[str, Any]:
    """The fidelity certificate of the documented statement of an operator of arity 1 or 2."""
    xs = [f"x{i}" for i in range(arity)]
    quants = [{"q": "forall", "var": "w", "sort": "world"}] + [
        {"q": "forall", "var": x, "sort": "class term"} for x in xs
    ]
    applied_s = {"f": name, "args": [{"v": x} for x in xs]}
    applied_t = {"c": f"GaiMuaWorld.{name}", "args": [{"v": x} for x in xs]}
    body: dict[str, Any] = {"pred": f"{NS}.AlgebraicIn", "args": [{"v": "w"}, applied_t]}
    for x in reversed(xs):
        body = {"all": {"x": x, "ty": f"{NS}.KTerm", "body": body}}
    target = {"all": {"x": "w", "ty": f"{NS}.KWorld", "body": body}}
    words = ", ".join(xs)
    return {
        "source": {
            "locator": f"documentation of {name}: for every world w and class terms {words}, the correspondence "
            f"{name} {' '.join(xs)} is algebraic in w",
            "quantifiers": quants,
            "hypotheses": [],
            "conclusion": {"word": "algebraic in", "args": [{"v": "w"}, applied_s]},
        },
        "target": target,
        "map": [{"word": e["word"], "const": e["const"]} for e in library(name, arity)],
        "relation": "exact-canonicalisation",
    }


@dataclass(slots=True)
class Package:
    """A forged language package and the kernel's judgments of it."""

    name: str
    world: str
    template: str
    arity: int
    notation: dict[str, Any] | None = None
    documentation: str = ""
    lean_statement: str = ""
    fidelity_seal: str = ""
    receipt_seal: str = ""
    axioms: list[str] = field(default_factory=list[str])
    judgment: dict[str, Any] = field(default_factory=dict[str, Any])
    refusal: str = ""

    @property
    def complete(self) -> bool:
        """Whether `prm_package` accepted it."""
        return bool(self.judgment) and not self.refusal

    def record(self) -> dict[str, Any]:
        """The package as recorded with its registry entry."""
        return {
            "name": self.name,
            "world": self.world,
            "template": self.template,
            "arity": self.arity,
            "notation": self.notation,
            "documentation": self.documentation,
            "lean_statement": self.lean_statement,
            "fidelity_seal": self.fidelity_seal,
            "receipt_seal": self.receipt_seal,
            "axioms": self.axioms,
            "judgment": self.judgment,
            "refusal": self.refusal,
        }


def _notation(tr: Trace, name: str) -> dict[str, Any] | None:
    """ALG-097 over the applications of the operator; the forged table, every tree printed and read back."""
    sym = f"⊠{name}"
    corpus = [
        {"op": sym, "lhs": {"atom": "a"}, "rhs": {"atom": "b"}},
        {"op": sym, "lhs": {"atom": "b"}, "rhs": {"atom": "a"}},
    ]
    forged = tr.judge("notation", "notation_forge", operators=[sym], levels=[1], corpus=corpus, budget=4)
    cands = cast(list[dict[str, Any]], forged.get("candidates") or [])
    if not cands:
        return None
    table = cast(dict[str, Any], cands[0]["candidate"])["table"]
    for tree in corpus:
        printed = tr.judge("notation", "not_print", profile=table, tree=tree)
        parsed = tr.judge("notation", "not_parse", profile=table, tokens=printed["tokens"])
        if not printed.get("syntax_round_trip") or parsed.get("tree") != tree:
            return None
    return {"symbol": sym, "table": table, "expands_to": f"GaiMuaWorld.{name} x0 x1"}


@implements("GM-TGD-010")
def forge_package(call: Call, f: Forging, tr: Trace | None = None) -> Package:
    """The language package of a forged operator, every part judged by the kernel (`prm_package` last)."""
    tr = tr or Trace(call)
    arity = len(holes(f.template))
    pkg = Package(f.name, f.admission.world if f.admission else "", corr.show(f.template), arity)
    if f.admission is None or not f.admission.admitted or f.spec is None or f.attempt.outcome != "Success":
        pkg.refusal = "the operator was not proved and admitted"
        return pkg
    pkg.notation = _notation(tr, f.name) if arity == 2 else None
    if arity in (1, 2):
        lib, cert = library(f.name, arity), certificate(f.name, arity)
        fid = tr.judge("documentation", "fid_certify", library=lib, certificate=cert)
        pkg.documentation = str(cert["source"]["locator"])
        pkg.lean_statement = str(fid["lean_statement"])
        pkg.fidelity_seal = str(fid["seal"])
        xs = " ".join(f"x{i}" for i in range(arity))
        proof = f"fun w {xs} A => GaiMuaWorld.{f.name}_algebraic w A {xs}"
        documented = Obligation("documented", pkg.lean_statement, proof)
        spec = WorldSpec(f.spec.name, f.spec.decls, f.spec.witnesses, (documented,))
        adm = admit(call, spec)
        obls = cast(list[dict[str, Any]], adm.evidence.get("obligations") or [])
        obl: dict[str, Any] = obls[0] if obls else {}
        tr.entries.append({"stage": "documentation", "judgment": "world.admit", "request_digest": digest(spec.params()),
                           "tag": "Success" if adm.admitted else "Rejection", "code": adm.code})  # fmt: skip
        if adm.admitted and obl.get("status") == "proved":
            pkg.receipt_seal = str(obl.get("statement_sha256", ""))
            pkg.axioms = [str(a) for a in cast(list[Any], obl.get("axioms") or [])]
            tr.judge("documentation", "fid_bind", certificate=cert, outcome="Success",
                     statement_sha256=pkg.receipt_seal, axioms=pkg.axioms)  # fmt: skip
    out = cast(
        dict[str, Any],
        call(
            "judge",
            {
                "judgment": "prm_package",
                "definition": True,
                "notation": pkg.notation is not None,
                "documentation": bool(pkg.documentation),
                "fidelity_seal": pkg.fidelity_seal,
                "receipt_seal": pkg.receipt_seal,
                "meaning_from_name": False,
            },
        ).get("outcome")
        or {},
    )
    tr.entries.append({"stage": "package", "judgment": "prm_package", "request_digest": digest(pkg.record()),
                       "tag": out.get("tag"), "code": out.get("code", "")})  # fmt: skip
    if out.get("tag") == "Success":
        pkg.judgment = cast(dict[str, Any], out.get("value") or {})
    else:
        pkg.refusal = str(out.get("code"))
    return pkg


# ------------------------------------------------------------------------------------------------ the coupling

RANK: Final = {
    "world_producer": 0, "language_producer": 0, "boundary_validator": 1, "semantic_validator": 1,
    "use_activation": 2, "producer": 0, "proof_receipt_issuer": 1, "status_authority": 2,
    "publication_authority": 3, "coordination_detector": 0, "freeze_requester": 1, "freeze_authoriser": 2,
    "freeze_executor": 3,
}  # fmt: skip
FIELDS: Final = [
    "world_snapshot", "language_snapshot", "objective", "protected_residuals", "budget", "admitted_treaties",
    "authority_assignments", "rank_function", "semantic_projection", "budget_projection", "stop_conditions",
]  # fmt: skip


def envelope(eid: str, direction: str, world: str, language: str, run: str) -> dict[str, Any]:
    """A transfer envelope between the world and the language of the coupling."""
    w, lang = {"world": world}, {"language": language}
    producer, consumer = (w, lang) if direction == "WorldToLanguage" else (lang, w)
    return {
        "id": eid,
        "direction": direction,
        "producer": producer,
        "consumer": consumer,
        "epochs_fresh": True,
        "closure": f"closure:{run}",
        "idempotency": f"key:{eid}",
        "manifest": f"manifest:{run}",
    }


@implements("GM-TGD-010")
def couple(call: Call, pkg: Package, deficit: str, run: str, tr: Trace | None = None) -> dict[str, Any]:
    """Return a complete package to the universe system through the coupled cycle of Chapter 55.

    `deficit` is the evidence of the language-design defect: `language-gap:<digest>` for a certified language gap the
    operator closes, or `receipts-compressed:<digest>` for the receipts of two or more worlds it generalizes. The
    terminal is a language successor proposed, never activated; the promotion gate decides its use.
    """
    if not deficit.startswith(("language-gap:", "receipts-compressed:")):
        raise CouplingError(f"the deficit evidence is neither a language gap nor compressed receipts: {deficit}")
    tr = tr or Trace(call)
    if not pkg.complete:
        raise CouplingError(f"the package of {pkg.name} is not complete: {pkg.refusal}")
    world, lang = f"W:{pkg.world[:16]}", f"L:{run}@k"
    tr.judge("manifest", "cyc_manifest", frozen_at=1, first_transfer=2, fields=FIELDS)
    edges = [
        {"src": "language_producer", "tgt": "semantic_validator"},
        {"src": "semantic_validator", "tgt": "use_activation"},
    ]
    tr.judge("manifest", "cyc_rank", rank=RANK, edges=edges)
    fwd = envelope(f"{run}:t1", "WorldToLanguage", world, lang, run)
    tr.judge("forward", "cyc_envelope", envelope=fwd, disposition_concerns="transfer_eligibility")
    tr.judge("forward", "cyc_evidence", envelope=fwd)
    judgment = {
        "class": "LanguageDesignDefect",
        "evidence": [deficit, f"prm_package:{pkg.name}", f"fid_bind:{pkg.receipt_seal}"],
        "excluded": ["validator_outage"],
        "confounders": [],
        "effect": "language_successor",
        "reviewer_principal": "principal:kernel",
        "proposer_principal": "principal:invention-loop",
    }
    tr.judge("deficit", "cyc_causal", causal=judgment)
    ret = envelope(f"{run}:t2", "LanguageToWorld", world, lang, run)
    tr.judge("return", "cyc_return", forward=fwd, disposition_for=f"{run}:t2", **{"return": ret})
    chain = {
        "deficit": {"id": f"deficit:{run}", "judgment": judgment},
        "return_envelope": ret,
        "disposition": {"for": f"{run}:t2", "state": "eligible", "fresh": True},
        "feedback": f"deficit:{run}",
        "target": f"T:{run}",
        "current_target": f"T:{run}",
    }
    tr.refused("return", "cyc_probe", "F-CYC-PROBE-UNTHREADED", **chain)
    tr.refused("return", "cyc_fragment", "F-CYC-ACCEPTANCE-AS-ACTIVATION", accepted=True, activates=True)
    stages = [e["request_digest"] for e in tr.entries]
    exit_record = {
        "question": f"a language successor that states what the world holds: {pkg.template}",
        "stages": stages,
        "open_descendants": [],
        "forward_closure": True,
        "replay_address": digest(stages),
        "exit": f"exit:{run}",
        "premises": [{"from": f"exit:{run}", "to": "prm_package"}, {"from": "prm_package", "to": "fid_bind"}],
    }
    tr.judge("exit", "cyc_exit", campaign=exit_record)
    return {
        "terminal": "LANGUAGE_SUCCESSOR_PROPOSED",
        "status": "R",
        "package": pkg.record(),
        "returned_to": "GMUS as a candidate generator; activated only through the promotion gate",
        "replay_address": digest(stages),
        "trace": tr.entries,
    }
