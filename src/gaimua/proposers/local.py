"""The local backend (M3.5-2; D40 layer one): an open-weight prover served by llama.cpp on this machine.

The server is `llama-server` bound to 127.0.0.1; this client refuses any other host (gate G-HOST), so no proposal
leaves the machine. The step-level model (BFS-Prover-V2-7B, D42) reads `"{state}:::"` and continues with one tactic.
Decoding is deterministic by default — temperature 0, a fixed seed, one sequence. For a breadth of candidates the
search asks for `n` sequences with temperature above 0 and a recorded seed per sequence; the scores are the sums of
the token log-probabilities, used only to order the search.

`LlamaServer` starts and stops the server; it is a process manager and holds no capability of the engine.
"""

from __future__ import annotations

import json
import subprocess
import time
import urllib.error
import urllib.request
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path
from typing import Any, cast

from gaimua.proposers.protocol import ModelIdentity, ProposalRecord, ProposalRequest, Tactic, sha256_text
from gaimua.trace import implements

LOOPBACK = "127.0.0.1"
# every URL of this backend is built on this base: the address is loopback by construction (gate G-HOST)
BASE = "http://127.0.0.1"
SEP = ":::"


@dataclass(frozen=True, slots=True)
class ServerConfig:
    """How llama-server is started: the binary, the GGUF file, the context, the GPU layers and the port."""

    binary: Path
    model: Path
    port: int = 8765
    context: int = 16384
    gpu_layers: int = 999
    threads: int = 8
    parallel: int = 4
    extra: tuple[str, ...] = ()

    def argv(self) -> list[str]:
        """The command line of the server."""
        return [
            str(self.binary),
            "-m",
            str(self.model),
            "--host",
            LOOPBACK,
            "--port",
            str(self.port),
            "-c",
            str(self.context),
            "-ngl",
            str(self.gpu_layers),
            "-t",
            str(self.threads),
            "-np",
            str(self.parallel),
            "--no-webui",
            *self.extra,
        ]


class LlamaServer:
    """A llama-server process on the loopback interface."""

    def __init__(self, config: ServerConfig, log: Path | None = None) -> None:
        self.config = config
        self.log = log
        self._proc: subprocess.Popen[bytes] | None = None

    def start(self, timeout_s: float = 300.0) -> None:
        """Start the server and wait until it answers `/health`."""
        out = self.log.open("wb") if self.log else subprocess.DEVNULL
        self._proc = subprocess.Popen(self.config.argv(), stdout=out, stderr=subprocess.STDOUT)  # noqa: S603
        url = f"{BASE}:{self.config.port}/health"
        t0 = time.monotonic()
        while time.monotonic() - t0 < timeout_s:
            if self._proc.poll() is not None:
                raise RuntimeError(f"llama-server exited with {self._proc.returncode}")
            try:
                with urllib.request.urlopen(url, timeout=5) as r:  # noqa: S310 (a loopback http URL built on BASE)
                    if r.status == 200:
                        return
            except (urllib.error.URLError, OSError):
                pass
            time.sleep(1.0)
        self.stop()
        raise TimeoutError("llama-server did not become healthy")

    def stop(self) -> None:
        """Stop the server."""
        if self._proc is not None and self._proc.poll() is None:
            self._proc.terminate()
            try:
                self._proc.wait(timeout=30)
            except subprocess.TimeoutExpired:
                self._proc.kill()
        self._proc = None

    def __enter__(self) -> LlamaServer:
        self.start()
        return self

    def __exit__(self, *_: object) -> None:
        self.stop()


@implements("GM-PRP-001")
@dataclass(slots=True)
class StepProposer:
    """One tactic per sequence from a step-level model behind llama-server."""

    identity: ModelIdentity
    port: int = 8765
    host: str = LOOPBACK
    max_tokens: int = 256
    temperature: float = 0.0
    seed: int = 0
    timeout_s: float = 120.0
    state_layout: str = "plain"
    parallel: int = 4

    def __post_init__(self) -> None:
        if self.host != LOOPBACK:
            raise ValueError("the local backend connects to 127.0.0.1 only (G-HOST)")

    def prompt(self, state: str) -> str:
        """The prompt of a state: the state, then the separator `:::`."""
        if self.state_layout == "leandojo":
            state = "\n\n".join(line for line in state.split("\n"))
        return state + SEP

    def _complete(self, prompt: str, temperature: float, seed: int) -> dict[str, Any]:
        body = {
            "prompt": prompt,
            "n_predict": self.max_tokens,
            "temperature": temperature,
            "seed": seed,
            "top_k": 0 if temperature == 0 else 40,
            "top_p": 1.0,
            "min_p": 0.0,
            "n_probs": 1,
            "cache_prompt": True,
            "stop": ["<|endoftext|>", "\n\n\n"],
        }
        req = urllib.request.Request(  # noqa: S310 (a loopback http URL built on BASE)
            f"{BASE}:{self.port}/completion",
            data=json.dumps(body).encode(),
            headers={"Content-Type": "application/json"},
        )
        with urllib.request.urlopen(req, timeout=self.timeout_s) as r:  # noqa: S310 (loopback http only, checked in __post_init__)
            return cast(dict[str, Any], json.loads(r.read()))

    @staticmethod
    def _score(reply: dict[str, Any]) -> float:
        probs = cast(list[dict[str, Any]], reply.get("completion_probabilities") or [])
        return float(sum(float(p.get("logprob", 0.0)) for p in probs))

    def propose(self, request: ProposalRequest) -> ProposalRecord:
        """Ask for `request.n` tactics on the goals of `request`; duplicates keep their best score."""
        state = "\n\n".join(request.goals)
        prompt = self.prompt(state)
        t0 = time.monotonic()
        n = max(1, request.n)
        temp = self.temperature if n == 1 else max(self.temperature, 0.7)

        # the n sequences go to the server's parallel slots at once; each has its own recorded seed
        def one(i: int) -> dict[str, Any]:
            return self._complete(prompt, temp, self.seed + i)

        with ThreadPoolExecutor(max_workers=min(n, self.parallel)) as ex:
            replies = list(ex.map(one, range(n)))
        texts = [str(r.get("content", "")) for r in replies]
        seen: dict[str, Tactic] = {}
        for text, r in zip(texts, replies, strict=True):
            tac = text.split(SEP, 1)[-1].strip() if SEP in text else text.strip()
            if tac and (tac not in seen or seen[tac].score < self._score(r)):
                seen[tac] = Tactic(tac, self._score(r))
        cands = tuple(sorted(seen.values(), key=lambda c: -c.score))
        joined = "\u0000".join(texts)
        timings = [cast(dict[str, Any], r.get("timings") or {}) for r in replies]
        return ProposalRecord(
            model=self.identity,
            decoding={
                "temperature": self.temperature if n == 1 else max(self.temperature, 0.7),
                "seed": self.seed,
                "n": n,
                "max_tokens": self.max_tokens,
                "layout": self.state_layout,
            },
            prompt_sha256=sha256_text(prompt),
            reply_sha256=sha256_text(joined),
            reply=joined,
            candidates=cands,
            seconds=time.monotonic() - t0,
            prompt_tokens=sum(int(t.get("prompt_n", 0)) for t in timings),
            completion_tokens=sum(int(t.get("predicted_n", 0)) for t in timings),
        )
