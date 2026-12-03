"""The contract runner (Chapter 56): every bound contract's five test obligations, run against the kernel.

The controls are `work/m3/contract-controls.json`, with the frozen ledger's fields in `work/m3/contract-ledger.json`:
for each bound contract a positive request, a negative control that
asserts the prohibited conclusion of the frozen ledger and names the code it must be refused with, and a boundary
request just outside the declared fragment. The runner adds the two controls that act on the output rather than the
input: the envelope mutation (the positive result, wrapped in its outcome envelope, is accepted; with its class tag
changed or its trace removed it is refused) and the provenance control (with another contract's hash or the digest of
another request it is refused). Every decision is the kernel's (`GaiMua.Contracts.Runner`): the consumer check, the
suite check, the four-valued verdicts, and the comparison of each rendered contract of Part VII with the frozen
ledger. Python runs requests and records outcomes.
"""

from __future__ import annotations

import hashlib
import json
import re
from pathlib import Path
from typing import Any

from gaimua import outcome
from gaimua.canon import jcs
from gaimua.kernel_client import KernelProcess

ROOT = Path(__file__).resolve().parents[4]
CONTROLS = ROOT / "work" / "m3" / "contract-controls.json"
LEDGER = ROOT / "work" / "m3" / "contract-ledger.json"
PART_VII = ROOT / "work" / "spec" / "src" / "Part_VII_Algorithm_Contracts.md"
FIELDS = {
    "Class": "class",
    "Binding": "binding",
    "Input": "input",
    "Success": "success",
    "Scope": "scope",
    "Termination": "termination",
    "Failure": "failure",
    "Prohibited": "prohibited",
}


class RunnerError(RuntimeError):
    """A control could not be executed."""


def digest(request: dict[str, Any]) -> str:
    """The SHA-256 of a request's canonical JSON."""
    return hashlib.sha256(jcs.canonical(request).encode("utf-8")).hexdigest()


def execute(kernel: KernelProcess, req: dict[str, Any]) -> outcome.Outcome:
    """Run one control: a judgment, or a kernel method."""
    if "method" in req:
        return kernel.call(req["method"], req["params"]).outcome
    return kernel.judge(req["judgment"], **req["params"])


def refused_with(o: outcome.Outcome, code: str | None) -> bool:
    """A typed refusal, with the given code when one is named."""
    return isinstance(o, outcome.Rejection) and (code is None or o.code == code)


def envelope_of(cid: str, cls: str, value: Any, request: dict[str, Any], chash: str) -> dict[str, Any]:
    """The outcome envelope of a positive result (Chapter 56, SuccessOutcome)."""
    return {
        "kind": "Success",
        "contract_id": cid,
        "class_tag": cls,
        "postcondition": value if value is not None else "accepted",
        "witnesses_or_residuals": value if value is not None else "none",
        "input_hash": digest(request),
        "contract_hash": chash,
        "trace": ["runner"],
    }


def run_one(kernel: KernelProcess, ctl: dict[str, Any], hashes: dict[str, str]) -> dict[str, Any]:
    """The five controls of one contract, as observations for the kernel."""
    cid = ctl["id"]
    pos = execute(kernel, ctl["positive"])
    positive = isinstance(pos, outcome.Success)
    neg = execute(kernel, ctl["negative"])
    negative = refused_with(neg, ctl["negative"]["code"])
    bnd = execute(kernel, ctl["boundary"])
    boundary = isinstance(bnd, outcome.Rejection)
    value = pos.value if isinstance(pos, outcome.Success) else None
    env = envelope_of(cid, ctl["class"], value, ctl["positive"], hashes[cid])
    digest_ok = digest(ctl["positive"])

    def consume(o: dict[str, Any], d: str = digest_ok) -> outcome.Outcome:
        return kernel.judge("contract_consume", outcome=o, request_digest=d)

    other_class = "ALG-E" if ctl["class"] != "ALG-E" else "ALG-C"
    envelope = (
        isinstance(consume(env), outcome.Success)
        and refused_with(consume(env | {"class_tag": other_class}), "F-ALG-CLASS-MUTATED")
        and refused_with(consume({k: v for k, v in env.items() if k != "trace"}), "F-ALG-EVIDENCE-ABSENT")
    )
    other = next(h for k, h in hashes.items() if k != cid)
    provenance = refused_with(consume(env | {"contract_hash": other}), "F-ALG-EVIDENCE-ABSENT") and refused_with(
        consume(env, digest(ctl["negative"])), "F-ALG-EVIDENCE-ABSENT"
    )
    return {
        "id": cid,
        "positive": positive,
        "negative": negative,
        "negative_claim": ctl["prohibited"],
        "negative_code": neg.code if isinstance(neg, outcome.Rejection) else type(neg).__name__,
        "boundary": boundary,
        "boundary_code": bnd.code if isinstance(bnd, outcome.Rejection) else type(bnd).__name__,
        "envelope": envelope,
        "provenance": provenance,
    }


def rendered_contracts() -> dict[str, dict[str, str]]:
    """The contracts as Part VII renders them: the title and the eight tabulated fields."""
    out: dict[str, dict[str, str]] = {}
    cur: str | None = None
    for line in PART_VII.read_text(encoding="utf-8").splitlines():
        m = re.match(r"^\*\*`(ALG-\d{3})` · (.+)\*\*$", line)
        if m:
            cur = str(m.group(1))
            out[cur] = {"title": str(m.group(2))}
            continue
        if cur is not None:
            row = re.match(r"^\| (\w+) \| (.*) \|$", line)
            if row and row.group(1) in FIELDS:
                out[cur][FIELDS[row.group(1)]] = row.group(2)
            elif not line.startswith("|") and line.strip():
                cur = None
    return out


def ledger_fields(row: dict[str, Any]) -> dict[str, str]:
    """The nine fields of a contract as the frozen ledger gives them."""
    return {
        "title": row["title"],
        "class": f"`{row['class_code']}` ({row['class']})",
        "binding": row["binding"],
        "input": row["input"],
        "success": row["success"],
        "scope": row["scope"],
        "termination": row["term"],
        "failure": row["failure"],
        "prohibited": row["negative"],
    }


def pairs(d: dict[str, str]) -> list[dict[str, str]]:
    """Field and value pairs, the kernel's input form."""
    return [{"field": k, "value": v} for k, v in d.items()]


def run(kernel: KernelProcess, controls: Path = CONTROLS) -> dict[str, Any]:
    """Run every bound contract's controls and ask the kernel for the suite, the verdicts and the rendering."""
    data = json.loads(controls.read_text(encoding="utf-8"))["controls"]
    matrix = json.loads(LEDGER.read_text(encoding="utf-8"))["algorithms"]
    hashes: dict[str, str] = {}
    for r in matrix:
        h = kernel.judge("contract_hash", contract_id=r["id"])
        if not isinstance(h, outcome.Success):
            raise RunnerError(f"{r['id']}: no contract hash: {h}")
        hashes[r["id"]] = h.value["contract_hash"]
    results = [run_one(kernel, c, hashes) for c in data]
    prohibited = [{"id": c["id"], "conclusion": c["prohibited"]} for c in data]
    suite = kernel.judge("contract_suite", prohibited=prohibited, controls=results)
    verdicts = kernel.judge("contract_verdict", controls=results)
    if not isinstance(verdicts, outcome.Success):
        raise RunnerError(f"no verdicts: {verdicts}")
    rendered = rendered_contracts()
    render: list[dict[str, Any]] = []
    for r in matrix:
        o = kernel.judge("contract_render", ledger=pairs(ledger_fields(r)), rendered=pairs(rendered.get(r["id"], {})))
        render.append(
            {
                "id": r["id"],
                "matches": isinstance(o, outcome.Success),
                "detail": o.detail if isinstance(o, outcome.Rejection) else "",
            }
        )
    return {
        "schema": "GAI-MUA/CONTRACT-RUNNER/v1",
        "controls": results,
        "suite": "accepted" if isinstance(suite, outcome.Success) else f"refused: {suite}",
        "verdicts": verdicts.value["verdicts"],
        "rendering": render,
    }
