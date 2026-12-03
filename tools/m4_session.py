"""The emergence layer's session-model proposals: trigger, record, judge (M4-7; M4-PLAN §1.7; D44, D48; GM-TGD-012).

Run from work/engine:
  uv run --frozen python -B ../../tools/m4_session.py --rounds ROUNDS.json --k 3 \
      --kind operator --model MODEL --request REQUEST.txt --reply REPLY.json

1. **Trigger.** The rounds of the campaign (`ROUNDS.json`: a list of `{"generation_exhausted", "stand_ins_exhausted",
   "certified_obstruction", "reward_improved"}`) are judged by `aha_trigger`: the session model may be called only
   after `k` rounds in which both spaces were exhausted under a certified obstruction, or `k` rounds of stagnant
   reward. A refusal stops here and records nothing.
2. **Record.** The proposal is recorded before it is judged (GM-PRP-003): the kind, the model, the SHA-256 of the
   request bytes and of the reply bytes, and the reply itself, appended to `out/m4/session/proposals.jsonl`; the
   record is judged by `aha_proposal`.
3. **Judge.** The reply is a typed candidate: a world (`{"name", "declarations", "witnesses", "obligations"}`) for the
   kinds operator, stand-in, skeleton, stalk-invariant, topology and world, judged by `world.admit`; a scoped
   conjecture (`{"candidate": …, "authorised": […]}`) judged by `cjg_candidate`. The verdict is appended beside the
   proposal.

An object the session model proposed that later removes a certified obstruction is an Aha event of type `session`,
attributed to the session model, and never counted as the system's emergence (`GaiMua.Discover.Aha`, D48).
"""
from __future__ import annotations

import argparse
import hashlib
import json
import sys
from pathlib import Path
from typing import Any, cast

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "work" / "engine" / "src"))

from gaimua.kernel_client import KernelConfig, KernelProcess  # noqa: E402
from gaimua.store.eventlog import EventLog  # noqa: E402

OUT = ROOT / "out" / "m4" / "session"
KIND = "discover.session-proposal"
WORLD_KINDS = ("operator", "stand-in", "skeleton", "stalk-invariant", "topology", "world")


def sha(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def outcome(k: KernelProcess, method: str, params: dict[str, Any]) -> dict[str, Any]:
    return cast(dict[str, Any], k.call(method, params).result.get("outcome") or {})


def rounds_of(path: Path) -> list[dict[str, bool]]:
    raw = json.loads(path.read_text(encoding="utf-8"))
    return [{key: bool(r.get(key)) for key in ("generation_exhausted", "stand_ins_exhausted", "certified_obstruction",
                                               "reward_improved")} for r in raw]


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--rounds", type=Path, required=True)
    ap.add_argument("--k", type=int, required=True)
    ap.add_argument("--kind", required=True)
    ap.add_argument("--model", required=True)
    ap.add_argument("--request", type=Path, required=True)
    ap.add_argument("--reply", type=Path, required=True)
    a = ap.parse_args(argv)
    request, reply = a.request.read_bytes(), a.reply.read_bytes()
    with KernelProcess(KernelConfig(call_timeout_s=900)) as k:
        trig = outcome(k, "judge", {"judgment": "aha_trigger", "k": a.k, "rounds": rounds_of(a.rounds)})
        if trig.get("tag") != "Success":
            print("trigger refused:", trig.get("code"), trig.get("detail"))
            return 1
        record = {"kind": a.kind, "model": a.model, "request_sha256": sha(request), "reply_sha256": sha(reply),
                  "trigger": trig.get("value"), "layer": "session", "reply": reply.decode("utf-8")}
        OUT.mkdir(parents=True, exist_ok=True)
        log = EventLog(OUT / "proposals.jsonl")
        rec = log.append(KIND, record, idempotency_scope=KIND, idempotency_key=record["reply_sha256"])
        judged = outcome(k, "judge", {"judgment": "aha_proposal", "kind": a.kind, "model": a.model,
                                      "prompt_digest": record["request_sha256"],
                                      "reply_digest": record["reply_sha256"], "recorded_before_judgment": True,
                                      "judged_by_kernel": True})
        if judged.get("tag") != "Success":
            print("proposal refused:", judged.get("code"), judged.get("detail"))
            return 1
        body = json.loads(reply)
        if a.kind in WORLD_KINDS:
            verdict = outcome(k, "world.admit", {"declarations": body.get("declarations", []),
                                                 "witnesses": body.get("witnesses", []),
                                                 "obligations": body.get("obligations", []), "reopens": [],
                                                 "opens": body.get("opens", [])})
        else:
            verdict = outcome(k, "judge", {"judgment": "cjg_candidate", "authorised": body.get("authorised", []),
                                           "candidate": body.get("candidate", {})})
        log.append(f"{KIND}.verdict", {"proposal": rec.event_id, "verdict": verdict}, idempotency_scope=f"{KIND}.verdict",
                   idempotency_key=rec.event_id)
        print("recorded", rec.event_id, "verdict:", verdict.get("tag"), verdict.get("code", ""))
        print("type: session (attributed to the session model; not counted as the system's emergence, D48)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
