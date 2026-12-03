"""End-to-end campaign C2 (M3-PLAN §M3-7): a language-gap campaign returned to GMUS through the coupled cycle.

The gap: the predecessor language `L:notation@1` has a notation for `+` and none for `*`, while the world's corpus holds
both (`(a + b) * c`, `a + b * c`): its table cannot read the corpus back under the reference parser and the second
parser — the language cannot state what the world holds. The campaign forges a candidate language package, checks
it, and returns it to the universe system as an instance of Chapter 55:

  1  manifest   the coupling manifest frozen before the first transfer (`cyc_manifest`), its rank witness
                (`cyc_rank`)
  2  forward    the world snapshot exported in a forward envelope (`cyc_envelope`, `cyc_evidence`)
  3  forge      the notation forge (ALG-097, `notation_forge`): tables that round-trip the corpus under both parsers,
                ranked by parentheses; the grammar synthesiser (ALG-098) over the lexicon
  4  check      every corpus tree printed and read back by both parsers (`not_print`, `not_parse`), the controls
                scan (`not_controls`);
                the fidelity of a statement through the package (`fid_certify`, Problem 5)
  5  deficit    the deficit judged independently as a language-design defect (`cyc_causal`): the world already holds
                the structure, the language did not expose it; the deficit authorises no world pressure
  6  return     the return flow is a new transfer with its own disposition (`cyc_return`); a probe is refused, since
                the causal class does not support world pressure (`cyc_probe`)
  7  exit       the campaign exits with forward closure and no open descendant (`cyc_exit`)

The terminal is `LANGUAGE_SUCCESSOR_PROPOSED`: a candidate package, never activated, at status R.
"""

from __future__ import annotations

import json
from pathlib import Path
from typing import Any

from gaimua.campaigns.c1 import CampaignError, Ledger, digest
from gaimua.kernel_client import KernelProcess

SUITE = Path(__file__).resolve().parents[4] / "work" / "m3" / "fidelity-suite-v1.json"


def app(op: str, lhs: Any, rhs: Any) -> dict[str, Any]:
    """A tree of the notation's typed syntax."""
    return {"op": op, "lhs": lhs, "rhs": rhs}


A, B, C = {"atom": "a"}, {"atom": "b"}, {"atom": "c"}
CORPUS = [
    app("*", app("+", A, B), C),
    app("+", A, app("*", B, C)),
    app("+", C, app("*", A, B)),
    app("+", app("+", A, B), C),
]
RANK = {
    "world_producer": 0,
    "language_producer": 0,
    "boundary_validator": 1,
    "semantic_validator": 1,
    "use_activation": 2,
    "producer": 0,
    "proof_receipt_issuer": 1,
    "status_authority": 2,
    "publication_authority": 3,
    "coordination_detector": 0,
    "freeze_requester": 1,
    "freeze_authoriser": 2,
    "freeze_executor": 3,
}
FIELDS = [
    "world_snapshot",
    "language_snapshot",
    "objective",
    "protected_residuals",
    "budget",
    "admitted_treaties",
    "authority_assignments",
    "rank_function",
    "semantic_projection",
    "budget_projection",
    "stop_conditions",
]


def envelope(eid: str, direction: str) -> dict[str, Any]:
    """A transfer envelope between the world and the language of the campaign."""
    world, language = {"world": "W:arith"}, {"language": "L:notation@1"}
    producer, consumer = (world, language) if direction == "WorldToLanguage" else (language, world)
    return {
        "id": eid,
        "direction": direction,
        "producer": producer,
        "consumer": consumer,
        "epochs_fresh": True,
        "closure": "closure:c2",
        "idempotency": f"key:{eid}",
        "manifest": "manifest:c2",
    }


def run(kernel: KernelProcess) -> dict[str, Any]:
    """Run C2 and return its record."""
    led = Ledger(kernel)
    rec: dict[str, Any] = {"question": "a notation for + and * that reads the corpus back under both parsers"}

    # 1 the manifest, frozen before the first transfer; the rank witness
    led.judge("manifest", "cyc_manifest", frozen_at=1, first_transfer=2, fields=FIELDS)
    edges = [
        {"src": "language_producer", "tgt": "semantic_validator"},
        {"src": "semantic_validator", "tgt": "use_activation"},
    ]
    led.judge("manifest", "cyc_rank", rank=RANK, edges=edges)

    # 2 the forward transfer
    fwd = envelope("c2:t1", "WorldToLanguage")
    led.judge("forward", "cyc_envelope", envelope=fwd, disposition_concerns="transfer_eligibility")
    led.judge("forward", "cyc_evidence", envelope=fwd)

    # the gap: the predecessor's table has no notation for *, and the corpus does not round-trip under it
    old = [{"op": "+", "precedence": 1, "assoc": "left"}]
    gap = led.judge(
        "forge", "notation_forge", operators=["+", "*"], levels=[1], corpus=CORPUS, budget=4, proposed=[old]
    )
    if gap["rejected_proposals"] != [old]:
        raise CampaignError("the predecessor's table was not rejected")
    rec["gap"] = {"table": old, "reading": "rejected: the corpus does not round-trip under both parsers"}

    # 3 forge: a table that round-trips the corpus, then the grammar over the lexicon
    forged = led.judge("forge", "notation_forge", operators=["+", "*"], levels=[1, 2], corpus=CORPUS, budget=50)
    best = forged["candidates"][0]["candidate"]
    rec["notation"] = best
    lexemes: list[dict[str, Any]] = [
        {"name": "plus", "arg_sorts": ["Nat", "Nat"], "result": "Nat"},
        {"name": "times", "arg_sorts": ["Nat", "Nat"], "result": "Nat"},
        {"name": "a", "arg_sorts": [], "result": "Nat"},
    ]
    a_: dict[str, Any] = {"con": "a", "args": []}
    examples: list[dict[str, Any]] = [
        {"term": {"con": "plus", "args": [{"binders": [], "body": a_}, {"binders": [], "body": a_}]}, "sort": "Nat"}
    ]
    grammar = led.judge(
        "forge", "grammar_synthesizer", version="L:notation@2", lexemes=lexemes, examples=examples, budget=10
    )
    rec["grammar"] = grammar["candidates"][0]["candidate"]

    # 4 check: round trip of every tree under the forged table, controls, the fidelity of one statement
    for tree in CORPUS:
        printed = led.judge("check", "not_print", profile=best["table"], tree=tree)
        if not printed["syntax_round_trip"]:
            raise CampaignError(f"{tree} does not round-trip")
        parsed = led.judge("check", "not_parse", profile=best["table"], tokens=printed["tokens"])
        if parsed["tree"] != tree:
            raise CampaignError(f"{tree} is read back as {parsed['tree']}")
    led.judge("check", "not_controls", surface="(a + b) * c")
    suite = json.loads(SUITE.read_text(encoding="utf-8"))
    pair = next(q for q in suite["pairs"] if q["faithful"])
    fid = led.judge("check", "fid_certify", library=suite["library"], certificate=pair["certificate"])
    rec["fidelity"] = {"pair": pair["id"], "lean_statement": fid["lean_statement"], "seal": fid["seal"]}

    # 5 the deficit, judged independently: a language-design defect
    judgment = {
        "class": "LanguageDesignDefect",
        "evidence": ["notation_forge:flat-rejected", "notation_forge:forged"],
        "excluded": ["validator_outage"],
        "confounders": [],
        "effect": "language_successor",
        "reviewer_principal": "principal:validator",
        "proposer_principal": "principal:forge",
    }
    led.judge("deficit", "cyc_causal", causal=judgment)

    # 6 the return flow, and the probe the class does not support
    ret = envelope("c2:t2", "LanguageToWorld")
    led.judge("return", "cyc_return", forward=fwd, disposition_for="c2:t2", **{"return": ret})
    chain = {
        "deficit": {"id": "deficit:c2", "judgment": judgment},
        "return_envelope": ret,
        "disposition": {"for": "c2:t2", "state": "eligible", "fresh": True},
        "feedback": "deficit:c2",
        "target": "T:c2",
        "current_target": "T:c2",
    }
    led.refused("return", "cyc_probe", "F-CYC-PROBE-UNTHREADED", **chain)
    led.refused("return", "cyc_fragment", "F-CYC-ACCEPTANCE-AS-ACTIVATION", accepted=True, activates=True)

    # 7 the exit
    stages = [e["request_digest"] for e in led.entries]
    exit_record = {
        "question": rec["question"],
        "stages": stages,
        "open_descendants": [],
        "forward_closure": True,
        "replay_address": digest(stages),
        "exit": "exit:c2",
        "premises": [{"from": "exit:c2", "to": "notation_forge"}, {"from": "notation_forge", "to": "corpus"}],
    }
    led.judge("exit", "cyc_exit", campaign=exit_record)
    rec["terminal"] = {
        "kind": "LANGUAGE_SUCCESSOR_PROPOSED",
        "status": "R",
        "package": "L:notation@2 (candidate; not activated)",
        "returned_to": "GMUS as a language successor proposal; no world pressure",
    }
    rec["ledger"] = led.entries
    rec["replay_address"] = digest(stages)
    return rec
