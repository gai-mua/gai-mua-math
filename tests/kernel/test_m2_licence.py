"""Parts II, IV and VII: the licence gate with discharge by receipt (D31), and the record shapes.

The rules, shapes and the obligation registry are read from work/m2/licences.json, written by
`tools/licence_codegen.py` beside the Lean tables. A prohibition is refused whatever is supplied; a licensed move is
refused while any hypothesis lacks a checked receipt and admitted when every hypothesis has one; a receipt is refused
when its identity, rule, target, epoch, class or evidence is wrong; naming a hypothesis discharges nothing.
"""

from __future__ import annotations

import copy
import json
from pathlib import Path
from typing import Any

import pytest
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
from m2_fixtures import PULLBACK_SQUARE, presheaf, sieves_site
from session_keys import AUTHORITY

from gaimua import outcome, receipts
from gaimua.kernel_client import KernelProcess

pytestmark = pytest.mark.lean
PROJECT = Path(__file__).resolve().parents[2]
MANIFEST: dict[str, Any] = json.loads((PROJECT / "work" / "m2" / "licences.json").read_text(encoding="utf-8"))
REGISTRY: dict[str, dict[str, Any]] = {o["name"]: o for o in MANIFEST["obligations"]}
EPOCH = "GAI-MUA-2026-08-07"
OTHER = Ed25519PrivateKey.generate()  # not pinned


def target_of(rule: str) -> str:
    return receipts.sha256_text(f"claim:{rule}")


def refused(o: outcome.Outcome, code: str) -> outcome.Rejection:
    assert isinstance(o, outcome.Rejection), o
    assert o.code == code, o
    return o


def payload(kind: str, h: str, subject: str, target: str, key: Ed25519PrivateKey = AUTHORITY) -> dict[str, Any]:
    """A payload of `kind` discharging `h`, signed (where a signature is needed) with `key`."""
    if kind == "record":
        return {"record": {h.replace("-", "_"): "recorded"}}
    if kind == "proof":
        st = "True"
        return {
            "statement": st,
            "proof": "trivial",
            "heartbeats": 100000,
            "fidelity": receipts.signature(key, receipts.fidelity_message(h, st, target, EPOCH)),
        }
    if kind == "authority":
        return {"decision": receipts.signature(key, receipts.decision_message(subject, h, target, EPOCH))}
    if kind == "citation":
        card = {
            "normalised_statement": "every finite group of prime order is cyclic",
            "hypotheses": ["prime-order"],
            "ambient_world": "finite groups",
            "binders": ["G"],
            "quantifiers": ["forall"],
            "conclusion": "cyclic",
            "source_locator": "[S01, Vol. I, Ch. 1, p. 1]",
        }
        sub = receipts.make(
            "authority",
            "prime-order",
            receipts.Use(subject, target, EPOCH),
            payload("authority", "prime-order", subject, target, key),
        )
        return {
            "card": card,
            "registry_signature": receipts.signature(key, receipts.card_message(card)),
            "hypothesis_receipts": [sub],
        }
    raise ValueError(kind)


def kind_for(h: str) -> str:
    """The first class of the obligation other than `certificate` (certificates are tested on their checkers)."""
    return next(k for k in REGISTRY[h]["classes"] if k != "certificate")


def receipt(h: str, rule: str, kind: str | None = None, **over: Any) -> dict[str, Any]:
    k = kind or kind_for(h)
    subject, target = over.get("subject", rule), over.get("target", target_of(rule))
    body = over.get("payload", payload(k, h, subject, target, over.get("key", AUTHORITY)))
    return receipts.make(k, h, receipts.Use(subject, target, over.get("epoch", EPOCH)), body)


def licence(kernel: KernelProcess, rule: str, rs: list[dict[str, Any]]) -> outcome.Outcome:
    return kernel.judge("licence", rule=rule, target=target_of(rule), epoch=EPOCH, receipts=rs)


def rule_by(rid: str) -> dict[str, Any]:
    return next(r for r in MANIFEST["rules"] if r["id"] == rid)


def _rule_params() -> list[Any]:
    return [
        pytest.param(r, id=r["id"], marks=pytest.mark.requirement(*r["bound"]) if r["bound"] else ())
        for r in MANIFEST["rules"]
    ]


@pytest.mark.parametrize("rule", _rule_params())
def test_licence_rule(kernel: KernelProcess, rule: dict[str, Any]) -> None:
    rid, code, req = rule["id"], rule["code"], rule["requires"]
    refused(kernel.judge("licence", rule=rid, target=target_of(rid), epoch=EPOCH, discharged=req), code)
    if rule["never"]:
        refused(licence(kernel, rid, [receipt("theorem-cited", rid)]), code)
        return
    full = [receipt(h, rid) for h in req]
    o = licence(kernel, rid, full)
    assert isinstance(o, outcome.Success), o
    for i in range(len(req)):
        refused(licence(kernel, rid, full[:i] + full[i + 1 :]), code)


TAMPER_RULE = "SIT-004.topos-presentation-transfer"  # comparison-hypotheses-discharged: citation or proof


@pytest.mark.requirement("GM-ART-037")
def test_receipt_binding(kernel: KernelProcess) -> None:
    rule = rule_by(TAMPER_RULE)
    h, code = rule["requires"][0], rule["code"]
    good = receipt(h, TAMPER_RULE, "proof")
    assert isinstance(licence(kernel, TAMPER_RULE, [good]), outcome.Success)
    tampered = copy.deepcopy(good)
    tampered["payload"]["heartbeats"] = 99999
    o = refused(licence(kernel, TAMPER_RULE, [tampered]), code)
    assert "F-RCP-IDENTIFIER-INEXACT" in o.detail
    for over in ({"subject": "SIT-006.classical-internally"}, {"epoch": "another"}, {"target": "0" * 64}):
        o = refused(licence(kernel, TAMPER_RULE, [receipt(h, TAMPER_RULE, "proof", **over)]), code)
        assert "F-RCP-USE-WITHOUT-BINDING" in o.detail
    o = refused(licence(kernel, TAMPER_RULE, [receipt(h, TAMPER_RULE, "record")]), code)
    assert "does not discharge" in o.detail


@pytest.mark.requirement("GM-ART-036", "GM-PRM-002")
def test_receipt_evidence(kernel: KernelProcess) -> None:
    rid = TAMPER_RULE
    code = rule_by(rid)["code"]
    h = rule_by(rid)["requires"][0]
    t = target_of(rid)
    bad = payload("proof", h, rid, t)
    bad["statement"], bad["proof"] = "1 = 2", "rfl"
    bad["fidelity"] = receipts.signature(AUTHORITY, receipts.fidelity_message(h, "1 = 2", t, EPOCH))
    o = refused(licence(kernel, rid, [receipt(h, rid, "proof", payload=bad)]), code)
    assert "not re-checked" in o.detail
    refused(licence(kernel, rid, [receipt(h, rid, "proof", key=OTHER)]), code)
    cit = payload("citation", h, rid, t)
    unsigned = {**cit, "registry_signature": receipts.signature(OTHER, receipts.card_message(cit["card"]))}
    refused(licence(kernel, rid, [receipt(h, rid, "citation", payload=unsigned)]), code)
    refused(licence(kernel, rid, [receipt(h, rid, "citation", payload={**cit, "hypothesis_receipts": []})]), code)
    assert isinstance(licence(kernel, rid, [receipt(h, rid, "citation")]), outcome.Success)
    arule = next(
        r for r in MANIFEST["rules"] if r["requires"] and REGISTRY[r["requires"][0]]["classes"] == ["authority"]
    )
    aid, ah = arule["id"], arule["requires"][0]
    rs = [receipt(x, aid) for x in arule["requires"]]
    assert isinstance(licence(kernel, aid, rs), outcome.Success)
    refused(licence(kernel, aid, [receipt(ah, aid, key=OTHER), *rs[1:]]), arule["code"])
    wrong = receipts.make(
        "authority", ah, receipts.Use(aid, target_of(aid), EPOCH), payload("authority", "other", aid, target_of(aid))
    )
    refused(licence(kernel, aid, [wrong, *rs[1:]]), arule["code"])


DIAG = {
    "vertices": {"a": 1, "b": 1, "c": 1},
    "edges": [
        {"id": "f", "source": "a", "target": "b"},
        {"id": "g", "source": "b", "target": "c"},
        {"id": "h", "source": "a", "target": "c"},
    ],
    "relations": [{"from": "a", "left": ["f", "g"], "right": ["h"]}],
}
EXPR = {
    "categories": [
        {"id": "DX", "geometry": "X", "coefficient": "Z/l", "universe": "U0", "derived_level": "D+"},
        {"id": "DY", "geometry": "Y", "coefficient": "Z/l", "universe": "U0", "derived_level": "D+"},
    ],
    "morphisms": [{"id": "f", "source": "X", "target": "Y", "available_operations": ["pullback", "pushforward"]}],
    "objects": [{"id": "K", "category": "DY"}],
    "nodes": [
        {"id": "n1", "op": "object", "object": "K"},
        {"id": "n2", "op": "pullback", "morphism": "f", "args": ["n1"]},
    ],
    "roots": ["n2"],
}


def cov(rho: list[int]) -> list[list[list[int]]]:
    m = [[[1, 1] if j == k else [0, 1] for k in range(4)] for j in range(4)]
    m[0][1] = m[1][0] = rho
    return m


RLOO = {"rloo": [[0, 1], [1, 3], [1, 3], [1, 3]]}
CLOSURE = {
    "closure_id": "c",
    "root_record_refs": ["r"],
    "registry_epoch_refs": [],
    "nodes": [],
    "typed_dependency_edges": [],
    "typed_provenance_edges": [],
    "source_snapshot_refs": [],
    "strongly_connected_components": [],
    "external_roots": [],
    "traversal_policy_ref": "p",
    "bounds_ref": "b",
    "unresolved_refs": [],
    "cycle_disposition": "scc",
    "closure_digest": "a" * 64,
    "trace_header": {
        "architecture_id": "a",
        "foundation_refs": [],
        "transformation_ref_disposition": None,
        "source_lineage": [],
        "formal_meaning": {},
        "scope_and_bound": {"scope_kind": "Instance"},
        "preservation_profile": {"preserved": [], "lost": [], "unknown": []},
        "epistemic_status": "R",
        "proof_or_failure_refs": [],
    },
}
POINT = sieves_site({0: [[0], []]}, le=[[0, 0]])
CERTS: dict[str, tuple[dict[str, Any], dict[str, Any]]] = {
    # judgment: (parameters on which the checker succeeds, parameters it refuses)
    "msc_verify": (
        {"target": [0, 1, 2, 3], "bank": [[0, 1], [2, 3], [0]], "family": [0, 1]},
        {"target": [0, 1, 2, 3], "bank": [[0, 1], [2, 3], [0]], "family": [0, 1, 2]},
    ),
    "baseline_variance": (
        {"covariance": cov([0, 1]), "rollout": 0, "chart_assignment": {"0": "a"}, "weights": RLOO},
        {"covariance": cov([4, 5]), "rollout": 0, "chart_assignment": {"0": "a"}, "weights": RLOO},
    ),
    "realisation": (
        {"diagram": DIAG, "realisation": {"f": [[2]], "g": [[3]], "h": [[6]]}},
        {"diagram": DIAG, "realisation": {"f": [[2]], "g": [[3]], "h": [[5]]}},
    ),
    "diagram": (
        {"diagram": DIAG, "max_vertices": 4, "max_edges": 4},
        {"diagram": DIAG, "max_vertices": 1, "max_edges": 1},
    ),
    "six_type": ({"expression": EXPR}, {"expression": {**EXPR, "roots": []}}),
    "sheaf": (
        {"site": POINT, "presheaf": presheaf({0: [0]}, {}), "criterion": "Sieve"},
        {"site": POINT, "presheaf": presheaf({0: [0, 1]}, {}), "criterion": "Sieve"},
    ),
    "alignment": (
        {"old": [0, 1], "new": [10, 12], "alignment": [[10, [0]], [12, [1]]]},
        {"old": [0, 1], "new": [10], "alignment": [[10, [0, 1]]]},
    ),
    "dependency_closure": ({"subject": CLOSURE}, {"subject": {**CLOSURE, "unresolved_refs": ["x"]}}),
    "record": ({"shape": "FiniteCategory", "subject": PULLBACK_SQUARE}, {"shape": "FiniteCategory", "subject": {}}),
}


def _cert_params() -> list[Any]:
    return [
        pytest.param(name, c["judgment"], id=f"{name}:{c['judgment']}")
        for name, o in REGISTRY.items()
        for c in o.get("certificates", [])
    ]


@pytest.mark.requirement("GM-ART-036")
@pytest.mark.parametrize(("obligation", "judgment"), _cert_params())
def test_certificate(kernel: KernelProcess, obligation: str, judgment: str) -> None:
    rule = next(r for r in MANIFEST["rules"] if obligation in r["requires"])
    rid = rule["id"]
    use = receipts.Use(rid, target_of(rid), EPOCH)
    good, bad = CERTS[judgment]
    others = [receipt(x, rid) for x in rule["requires"] if x != obligation]
    cert = receipts.make("certificate", obligation, use, {"judgment": judgment, "params": good})
    assert isinstance(licence(kernel, rid, [cert, *others]), outcome.Success)
    failing = receipts.make("certificate", obligation, use, {"judgment": judgment, "params": bad})
    refused(licence(kernel, rid, [failing, *others]), rule["code"])
    unlisted = receipts.make(
        "certificate",
        obligation,
        use,
        {"judgment": "poset", "params": {"subject": {"objects": [0], "le": [[0, 0]]}}},
    )
    refused(licence(kernel, rid, [unlisted, *others]), rule["code"])


def test_registry_covers_every_hypothesis() -> None:
    assert {h for r in MANIFEST["rules"] for h in r["requires"]} == set(REGISTRY)


# ------------------------------------------------------------------------------------------------- record shapes
GOOD: dict[str, Any] = {
    "str": "x",
    "nonnull": "x",
    "arr": [],
    "nonemptyArr": ["x"],
    "arrOrNull": None,
    "digest": "a" * 64,
    "nat": 1,
    "bool": True,
    "obj": {},
}
BAD: dict[str, Any] = {
    "str": "",
    "nonnull": None,
    "arr": "x",
    "nonemptyArr": [],
    "arrOrNull": "x",
    "digest": "abc",
    "nat": -1,
    "bool": "x",
    "obj": [],
}


def good(rule: str) -> Any:
    return rule[6:].split(",", maxsplit=1)[0] if rule.startswith("oneOf:") else GOOD[rule]


def bad(rule: str) -> Any:
    return "not-a-member" if rule.startswith("oneOf:") else BAD[rule]


def _shape_params() -> list[Any]:
    return [
        pytest.param(s, id=s["name"], marks=pytest.mark.requirement(*s["bound"]) if s["bound"] else ())
        for s in MANIFEST["shapes"]
    ]


@pytest.mark.parametrize("shape", _shape_params())
def test_record_shape(kernel: KernelProcess, shape: dict[str, Any]) -> None:
    name, fields = shape["name"], shape["fields"]
    full = {f: good(r) for f, r in fields}
    o = kernel.judge("record", shape=name, subject=full)
    assert isinstance(o, outcome.Success), o
    for f, r in fields:
        rest = {k: v for k, v in full.items() if k != f}
        assert refused(kernel.judge("record", shape=name, subject=rest), shape["absent"]).field == f
        wrong = {**full, f: bad(r)}
        assert refused(kernel.judge("record", shape=name, subject=wrong), shape["form"]).field == f


def test_unknown_rule_and_shape(kernel: KernelProcess) -> None:
    refused(kernel.judge("licence", rule="no-such-rule", receipts=[]), "F-KER-OP-NOT-PERMITTED")
    refused(kernel.judge("record", shape="NoSuchRecord", subject={}), "F-KER-OP-NOT-PERMITTED")
