"""The hosted backend (M3.5-2; D40 layer two): a frontier model behind the official Anthropic SDK — reserved, off.

M3.5 writes this interface and its gates and calls no outside service (D40, D42). It is for M5, where the author
decides in a campaign manifest whether a hosted model may propose, which model, at what effort, and what may leave
the machine. Two switches must both be on before a request is sent: `HostedSettings.enabled` (from the manifest) and
the environment variable `GAIMUA_HOSTED=1` on the machine that runs the campaign. The key is never handled here: the
SDK reads it from the environment (`ANTHROPIC_API_KEY`, or a profile of `ant auth login`), so no key is in the source,
the manifest, the ledger or a log. No endpoint is written in this package either; the SDK's default is used.

A request carries the proof state, the accepted prefix, retrieved premises and the last diagnostic; the model answers
in a JSON schema (structured outputs): candidates of the four kinds of the protocol — one tactic, a whole proof, a
lemma with its proof, a proposal to extend a world (a new cycle, correspondence or generator, M5). Thinking is always
adaptive and effort is the control (on Claude Opus 5.5 thinking cannot be disabled and the default effort is
`medium`, so the effort is always sent). A refusal (`stop_reason == "refusal"`) yields no candidate and is recorded.
Nothing the model returns is a judgment: every candidate goes to the Lean kernel.
"""

from __future__ import annotations

import importlib
import json
import os
import time
from dataclasses import dataclass
from typing import Any, cast

from gaimua.proposers.protocol import (
    Candidate,
    Lemma,
    ModelIdentity,
    ProposalRecord,
    ProposalRequest,
    Tactic,
    WholeProof,
    WorldExtension,
    sha256_text,
)
from gaimua.trace import implements

SWITCH = "GAIMUA_HOSTED"
EFFORTS = ("low", "medium", "high", "xhigh", "max")

SYSTEM = (
    "You propose candidate steps for a Lean 4 proof (Lean v4.36.0-rc2, Mathlib b7fb16a940e9). Every candidate is "
    "checked by the Lean kernel; nothing you write is taken on trust, so propose boldly and precisely. Use names that "
    "exist in this Mathlib; the premises listed are known to exist. Kinds: `tactic` is one tactic for the current "
    "goals; `proof` is a complete tactic block for the whole statement; `lemma` is an auxiliary statement with its "
    "proof, to be checked on its own first; `world-extension` proposes a new mathematical object (an algebraic cycle, "
    "a correspondence, a generator) that, added to the world, would make the goal provable, with the reason."
)

SCHEMA: dict[str, Any] = {
    "type": "object",
    "properties": {
        "candidates": {
            "type": "array",
            "items": {
                "type": "object",
                "properties": {
                    "kind": {"type": "string", "enum": ["tactic", "proof", "lemma", "world-extension"]},
                    "text": {"type": "string"},
                    "statement": {"type": "string"},
                    "rationale": {"type": "string"},
                },
                "required": ["kind", "text", "statement", "rationale"],
                "additionalProperties": False,
            },
        }
    },
    "required": ["candidates"],
    "additionalProperties": False,
}


class HostedDisabledError(RuntimeError):
    """A hosted proposal was asked for while one of the two switches is off."""


@dataclass(frozen=True, slots=True)
class HostedSettings:
    """What a campaign manifest decides (D40): whether, which model, at what effort, with how much output."""

    enabled: bool = False
    model: str = "claude-opus-5-5"
    effort: str = "max"
    max_tokens: int = 64000
    manifest_sha256: str = ""

    def check(self) -> None:
        """Refuse unless both switches are on and the settings are well formed."""
        if not self.enabled or os.environ.get(SWITCH) != "1":
            raise HostedDisabledError(
                f"the hosted backend is off: it needs enabled in the campaign manifest and {SWITCH}=1"
            )
        if self.effort not in EFFORTS:
            raise ValueError(f"effort {self.effort!r} is not one of {EFFORTS}")
        if not self.manifest_sha256:
            raise ValueError("a hosted run names the digest of the campaign manifest that enabled it")


def prompt_of(request: ProposalRequest) -> str:
    """The user turn of a request: statement, prefix, goals, premises and the last diagnostic."""
    parts = [f"Statement:\n{request.statement}"]
    if request.prefix:
        parts.append("Accepted tactic prefix:\n" + "\n".join(request.prefix))
    parts.append("Current goals:\n" + ("\n\n".join(request.goals) or "(none)"))
    if request.premises:
        parts.append("Premises that exist in this library:\n" + "\n".join(request.premises))
    if request.diagnostic:
        parts.append(f"Lean's diagnostic of the previous attempt:\n{request.diagnostic}")
    parts.append(f"Propose up to {max(1, request.n)} candidates, best first.")
    return "\n\n".join(parts)


def candidates_of(text: str, n: int) -> tuple[Candidate, ...]:
    """The typed candidates of a JSON reply; a malformed reply yields none."""
    try:
        doc = json.loads(text)
    except json.JSONDecodeError:
        return ()
    if not isinstance(doc, dict):
        return ()
    rows = cast(list[dict[str, Any]], cast(dict[str, Any], doc).get("candidates") or [])
    out: list[Candidate] = []
    for i, r in enumerate(rows[: max(1, n)]):
        kind, body, score = str(r.get("kind")), str(r.get("text") or ""), -float(i)
        if not body:
            continue
        if kind == "tactic":
            out.append(Tactic(body, score))
        elif kind == "proof":
            out.append(WholeProof(body, score))
        elif kind == "lemma":
            out.append(Lemma(str(r.get("statement") or ""), body, score))
        elif kind == "world-extension":
            out.append(WorldExtension(body, str(r.get("rationale") or ""), score))
    return tuple(out)


def _default_client() -> Any:
    """The official SDK's client, which reads the credentials from the environment.

    The SDK is an optional dependency (group `hosted`), loaded only when a hosted run is enabled.
    """
    sdk: Any = importlib.import_module("anthropic")
    return sdk.Anthropic()


@implements("GM-PRP-001", "GM-PRP-002", "GM-PRP-003")
@dataclass(slots=True)
class HostedProposer:
    """Candidates from a hosted model; refuses to run unless both switches are on."""

    settings: HostedSettings
    client: Any = None

    @property
    def identity(self) -> ModelIdentity:
        """The model of the settings; a hosted model has no local weights to digest."""
        return ModelIdentity("hosted", self.settings.model, "provider", "", f"effort={self.settings.effort}")

    def propose(self, request: ProposalRequest) -> ProposalRecord:
        """One structured request; the record keeps the digests of the prompt and of the reply."""
        self.settings.check()
        client = self.client if self.client is not None else _default_client()
        prompt = prompt_of(request)
        t0 = time.monotonic()
        with client.messages.stream(
            model=self.settings.model,
            max_tokens=self.settings.max_tokens,
            system=SYSTEM,
            thinking={"type": "adaptive"},
            output_config={"effort": self.settings.effort, "format": {"type": "json_schema", "schema": SCHEMA}},
            messages=[{"role": "user", "content": prompt}],
        ) as stream:
            message = stream.get_final_message()
        stop = str(getattr(message, "stop_reason", ""))
        text = "".join(str(b.text) for b in message.content if getattr(b, "type", "") == "text")
        usage = getattr(message, "usage", None)
        return ProposalRecord(
            model=self.identity,
            decoding={"effort": self.settings.effort, "thinking": "adaptive", "max_tokens": self.settings.max_tokens},
            prompt_sha256=sha256_text(SYSTEM + "\u0000" + prompt),
            reply_sha256=sha256_text(text),
            reply=text,
            candidates=() if stop == "refusal" else candidates_of(text, request.n),
            seconds=time.monotonic() - t0,
            prompt_tokens=int(getattr(usage, "input_tokens", 0) or 0),
            completion_tokens=int(getattr(usage, "output_tokens", 0) or 0),
            extra={
                "stop_reason": stop,
                "request_id": str(getattr(message, "_request_id", "") or ""),
                "manifest_sha256": self.settings.manifest_sha256,
            },
        )
