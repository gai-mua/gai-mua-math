"""End-to-end campaign C1 (M3-PLAN §M3-7): a world-extension campaign from the role gap of M2.6.

The gap: the positivity skeleton (`positivity.binary-form`) has no stand-in for its role `positive-form` in the world
`number-field-Q` (M2.6, registry). The campaign runs it through the whole coupled system, every step a kernel
judgment, every kernel step carrying its layer and the kernel's consistency hash:

  1  gap        `method.gap` reports the missing role and its frozen rising-sea manifest (Chapter 74, `rs_freeze`)
  2  intake     TNCA intake of the pressure (`tnc_intake`), its request (`tnc_request`)
  3  minimal    the minimal extension on the Horn world of the gap (`tnc_minimal`, Problem 4): a comparison bridge
                from a world that has the role, and the transfer of the role along it
  4  candidate  operator selection over the registered foundation and transformation operators (`tnc_select`), the
                sandbox (`tnc_sandbox`), the dossier (`tnc_dossier`), adjudication by the admission authority
                (`tnc_adjudicate`) and the admission for exploration (`tnc_admission`)
  5  execute    TNRA in the candidate world: compile (`tnr_compile`), plan (`tnr_plan`), the kernel steps of the
                plan with their layers (`tre_steps`: gluing at L4 and change of base at L7), assessment
                (`tnr_assess`)
  6  transport  the computed result back to the source world (`tnr_transport`), which keeps its predecessor and
                adds an obligation, not a theorem
  7  ledger     the campaign fold (`tre_run`) and its ledger (`tre_ledger`); the authority graph is acyclic
                (`tre_authority`); the exit is a typed terminal with forward closure (`cyc_exit`)

The terminal is `CONDITIONAL`: the extension names what a successor world would have to supply — a comparison of
`number-field-Q` with a world that has the role, and the transfer of the role along it — at status O. Nothing here is
a mathematical result about number fields; the scope is the finite Horn world of the gap.
"""

from __future__ import annotations

import hashlib
import json
from typing import Any

from gaimua import outcome
from gaimua.campaigns import p4
from gaimua.canon import jcs
from gaimua.kernel_client import KernelProcess

SKELETON = "positivity.binary-form"
WORLD = "number-field-Q"
ROLE = "positive-form"


class CampaignError(RuntimeError):
    """A judgment of the campaign did not return what the record requires."""


def digest(v: Any) -> str:
    """The SHA-256 of a value's canonical JSON: the replay address of a record."""
    return hashlib.sha256(jcs.canonical(v).encode("utf-8")).hexdigest()


class Ledger:
    """The causal record: every request, its outcome and the kernel's consistency hash, in order.

    A request is addressed by the digest of its method and parameters (the kernel's own request digest also covers the
    JSON-RPC identifier, which differs between runs, and so is not a replay address).
    """

    def __init__(self, kernel: KernelProcess) -> None:
        self.kernel = kernel
        self.entries: list[dict[str, Any]] = []

    def judge(self, stage: str, judgment: str, **params: Any) -> Any:
        """One judgment that must succeed; its value."""
        r = self.kernel.call("judge", {"judgment": judgment, **params})
        o = r.outcome
        self.entries.append(
            {
                "stage": stage,
                "judgment": judgment,
                "request_digest": digest({"method": "judge", "judgment": judgment, **params}),
                "consistency_hash": r.consistency_hash,
                "tag": type(o).__name__,
            }
        )
        if not isinstance(o, outcome.Success):
            raise CampaignError(f"{stage}/{judgment}: {o}")
        return o.value

    def method(self, stage: str, name: str, **params: Any) -> Any:
        """One kernel method that must succeed; its value."""
        r = self.kernel.call(name, params)
        self.entries.append(
            {
                "stage": stage,
                "judgment": name,
                "request_digest": digest({"method": name, **params}),
                "consistency_hash": r.consistency_hash,
                "tag": type(r.outcome).__name__,
            }
        )
        if not isinstance(r.outcome, outcome.Success):
            raise CampaignError(f"{stage}/{name}: {r.outcome}")
        return r.outcome.value

    def refused(self, stage: str, judgment: str, code: str, **params: Any) -> str:
        """One judgment that must be refused with `code`."""
        r = self.kernel.call("judge", {"judgment": judgment, **params})
        o = r.outcome
        self.entries.append(
            {
                "stage": stage,
                "judgment": judgment,
                "request_digest": digest({"method": "judge", "judgment": judgment, **params}),
                "consistency_hash": r.consistency_hash,
                "tag": type(o).__name__,
                "code": getattr(o, "code", ""),
            }
        )
        if not (isinstance(o, outcome.Rejection) and o.code == code):
            raise CampaignError(f"{stage}/{judgment}: expected {code}, got {o}")
        return code


def run(kernel: KernelProcess) -> dict[str, Any]:  # noqa: PLR0915 - one statement per step of the record
    """Run C1 and return its record."""
    led = Ledger(kernel)
    kh = kernel.call("info").consistency_hash
    rec: dict[str, Any] = {"question": f"a stand-in for role {ROLE} of {SKELETON} in {WORLD}"}

    # 1 the gap and its frozen manifest
    gap = led.method("gap", "method.gap", skeleton=SKELETON, world=WORLD)
    (g,) = [x for x in gap["gaps"] if x["role"] == ROLE]
    rec["gap"] = {"role": g["role"], "world": g["world"], "interface": g["interface"]}
    manifest = g["rising_sea_manifest"]
    rec["manifest"] = led.judge("gap", "rs_freeze", manifest=manifest)

    # 2 intake
    pressure = {"kind": "expressivity-pressure", "target": "world", "triaged": True, "cause": "role-gap"}
    rec["intake"] = led.judge("intake", "tnc_intake", pressure=pressure)
    request = {
        "predecessors": [f"world:{WORLD}"],
        "pressures": [f"gap:{SKELETON}/{ROLE}@{WORLD}"],
        "bounds": 4,
        "prohibited_conclusions": ["a theorem about number fields", "the positivity of any form over Q"],
    }
    led.judge("intake", "tnc_request", request=request)

    # 3 the minimal extension (Problem 4)
    w, q, missing = p4.role_gap(SKELETON, WORLD)
    ext = led.judge("minimal", "tnc_minimal", **w.wire(q))["extension"]
    if ext is None:
        raise CampaignError("the pool holds no valid extension")
    rec["minimal_extension"] = {"missing_roles": missing, "extension": w.named(ext)}
    bridge = next(h for b, h in w.named(ext) if not b)

    # 4 the candidate world: selection, sandbox, dossier, adjudication, admission
    candidate = f"candidate:{WORLD}+{bridge.replace(' ', '_')}"
    audit = [
        {"entry": f"V1-FC-{i:03d}", "judgement": "NOT_APPLICABLE_WITH_REASON", "reason": "not the role required"}
        for i in range(1, 17)
    ] + [
        {"entry": f"V2-MT-{i:03d}", "judgement": "NOT_APPLICABLE_WITH_REASON", "reason": "not the role required"}
        for i in range(1, 13)
    ]
    audit[16 + 1] = {"entry": "V2-MT-002", "judgement": "APPLICABLE", "reason": ""}  # transfer along a comparison
    selection = {
        "source_world": f"world:{WORLD}@1",
        "target_world": f"worldspec:{candidate}@1",
        "registry_epoch": "GAI-MUA-2026-08-07",
        "audit": audit,
        "basis": "registry-audit",
        "properties": ["arithmetic-of-Q", "the-role-interface", "nonnegativity-of-forms", "rank"],
        "preserved": ["arithmetic-of-Q", "the-role-interface"],
        "lost": [],
        "unknown": ["nonnegativity-of-forms"],
        "forbidden": ["rank"],
    }
    rec["selection"] = led.judge("candidate", "tnc_select", selection=selection)
    led.judge("candidate", "tnc_sandbox", namespace=f"sandbox:{candidate}")
    dossier = {
        "checks": [
            {"check": "the extension derives the obligation", "scope": "the Horn world of the gap"},
            {"check": "no integrity constraint holds", "scope": "the Horn world of the gap"},
            {"check": "conservative on the predecessor vocabulary", "scope": "the Horn world of the gap"},
        ],
        "failures": [],
        "namespace_isolation": True,
        "serialisable_as": "DossierOnly",
    }
    led.judge("candidate", "tnc_dossier", dossier=dossier)
    led.judge("candidate", "tnc_adjudicate", adjudicated_by="admission-authority")
    admission = {"candidate": candidate, "operations": ["sandbox-run"], "decision": "accepted-for-exploration"}
    led.judge("candidate", "tnc_admission", admission=admission, candidate=candidate, operation="sandbox-run")

    # 5 TNRA in the candidate world; every kernel step with its layer and the kernel's consistency hash
    compiled = {
        "quantifiers": ["forall r s"],
        "hypotheses": [g["interface"]],
        "relation": "transfer",
        "ambiguous": False,
    }
    led.judge("execute", "tnr_compile", request=compiled, compiled=compiled)
    plan = {
        "nodes": [
            {"id": 0, "kind": "compile"},
            {"id": 1, "kind": "route"},
            {"id": 2, "kind": "execute"},
            {"id": 3, "kind": "check"},
            {"id": 4, "kind": "disposition"},
            {"id": 5, "kind": "transport"},
        ],
        "edges": [[0, 1], [1, 2], [2, 3], [3, 4], [4, 5]],
        "inputs": [],
    }
    led.judge("execute", "tnr_plan", plan=plan)
    steps = [
        {"op": "localization", "layer": "L0", "conformance_hash": kh},
        {"op": "gluing", "layer": "L4", "conformance_hash": kh},
        {"op": "change-of-base", "layer": "L7", "conformance_hash": kh},
    ]
    led.judge("execute", "tre_steps", steps=steps)
    rec["kernel_steps"] = steps
    led.refused(
        "execute",
        "tre_steps",
        "F-TRE-KERNEL-STEP-UNRECORDED",
        steps=[{"op": "gluing", "layer": "L9", "conformance_hash": kh}],
    )

    # 6 transport back to the source world
    source = {"id": "result:c1", "world": candidate, "disposition": "COMPUTED", "provenance": ["task:transfer"]}
    rec["transport"] = led.judge(
        "transport",
        "tnr_transport",
        source=source,
        map_directed=True,
        preservation="profile:role-transfer",
        target_world=WORLD,
        new_id="result:c1@Q",
    )

    # 7 the campaign fold, the ledger, the authority graph, the exit
    events = [
        {"kind": "spend", "amount": 1},
        {"kind": "obstruction", "ref": f"gap:{ROLE}@{WORLD}"},
        {"kind": "proposal", "ref": candidate},
        {"kind": "outcome", "task": "transfer", "outcome": "Success"},
        {"kind": "evidence", "ref": "receipt:tnc_minimal", "class": "computed"},
    ]
    rec["fold"] = led.judge("ledger", "tre_run", target=q, tasks=["transfer"], events=events)
    ledger = {
        "tasks": ["transfer"],
        "outcomes": [{"task": "transfer", "outcome": "Success"}],
        "obstructions": [f"gap:{ROLE}@{WORLD}"],
        "proposals": [candidate],
        "authority_effect": "None",
    }
    led.judge("ledger", "tre_ledger", ledger=ledger)
    edges = [
        {"src": "TNRA", "tgt": "TNCA", "kind": "data"},
        {"src": "TNCA", "tgt": "TNRA", "kind": "data"},
        {"src": "TNCA", "tgt": "admission-authority", "kind": "authority"},
    ]
    led.judge("ledger", "tre_authority", edges=edges)
    stages = [e["request_digest"] for e in led.entries]
    exit_record = {
        "question": rec["question"],
        "stages": stages,
        "open_descendants": [],
        "forward_closure": True,
        "replay_address": digest(stages),
        "exit": "exit:c1",
        "premises": [{"from": "exit:c1", "to": "tnc_minimal"}, {"from": "tnc_minimal", "to": "method.gap"}],
    }
    led.judge("exit", "cyc_exit", campaign=exit_record)
    rec["terminal"] = {
        "kind": "CONDITIONAL",
        "status": "O",
        "obligation": f"a successor of {WORLD} supplying {bridge} and the transfer of {ROLE}",
        "prohibited": request["prohibited_conclusions"],
    }
    rec["ledger"] = led.entries
    rec["replay_address"] = digest(json.loads(json.dumps(rec, ensure_ascii=False, default=str)))
    return rec
