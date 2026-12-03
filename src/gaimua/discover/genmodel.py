"""Local generators of the engine (plan v18 §3.1, D80): engine-general.

Two local models run behind llama-server on the loopback interface, one at a time on the GPU:
* G-proof — Goedel-Prover-V2-8B (whole Lean proofs with self-correction);
* G-code — Qwen2.5-Coder-7B-Instruct (code for new atoms and repairs, inside the atom DSL).

`Generator(name)` starts the server for the model, `chat(messages, n, temperature, max_tokens)` returns n completions
(the requests run in parallel slots), and the record of every call (model, digest of the prompt and of each reply,
seconds, tokens) is kept in `calls` for the provenance ledger. Nothing a generator returns is trusted: proofs go to
the kernel, code to the atom-DSL gate.
"""

from __future__ import annotations

import hashlib
import json
import time
import urllib.request
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Any

from gaimua import models as MD
from gaimua.proposers.local import BASE, LlamaServer, ServerConfig

ROOT = Path(__file__).resolve().parents[4]
MODELS = MD.models_dir()  # E6: the models directory of gaimua.models (GAIMUA_MODELS)
LLAMA = MD.llama_server()
SPECS = {
    "G-proof": {
        "file": "Goedel-Prover-V2-8B.Q4_K_M.gguf",
        "context": 32768,
        "parallel": 4,
        "extra": ("-fa", "on", "--cache-type-k", "q8_0", "--cache-type-v", "q8_0"),
    },
    "G-code": {
        "file": "Qwen2.5-Coder-7B-Instruct-Q4_K_M.gguf",
        "context": 16384,
        "parallel": 4,
        "extra": ("-fa", "on", "--cache-type-k", "q8_0", "--cache-type-v", "q8_0"),
    },
}


def _sha(s: str) -> str:
    return hashlib.sha256(s.encode("utf-8")).hexdigest()


def qwen_prompt(messages: list[dict[str, str]]) -> str:
    out = []
    for m in messages:
        out.append(f"<|im_start|>{m['role']}\n{m['content']}<|im_end|>\n")
    out.append("<|im_start|>assistant\n")
    return "".join(out)


class Generator:
    def __init__(self, name: str, port: int = 8790, parallel: int | None = None, context: int | None = None) -> None:
        sp = {
            **SPECS[name],
            **({"parallel": parallel} if parallel else {}),
            **({"context": context} if context else {}),
        }
        self.name = name
        self.port = port
        self.model = MODELS / sp["file"]
        self.server = LlamaServer(
            ServerConfig(
                binary=LLAMA,
                model=self.model,
                port=port,
                context=sp["context"],
                parallel=sp["parallel"],
                extra=tuple(sp["extra"]),
            ),
            log=ROOT / "out" / "m5" / "rsl" / f"llama-{name}.log",
        )
        self.calls: list[dict[str, Any]] = []
        self.parallel = sp["parallel"]

    def __enter__(self) -> Generator:
        self.server.start(timeout_s=600)
        return self

    def __exit__(self, *_: object) -> None:
        self.server.stop()

    def _one(self, prompt: str, temperature: float, max_tokens: int, seed: int) -> dict[str, Any]:
        body = {
            "prompt": prompt,
            "n_predict": max_tokens,
            "temperature": temperature,
            "seed": seed,
            "top_p": 0.95,
            "cache_prompt": True,
            "stop": ["<|im_end|>"],
        }
        req = urllib.request.Request(  # noqa: S310
            f"{BASE}:{self.port}/completion",
            data=json.dumps(body).encode(),
            headers={"Content-Type": "application/json"},
        )
        t0 = time.time()
        with urllib.request.urlopen(req, timeout=3600) as r:  # noqa: S310 (a loopback http URL built on BASE)
            res = json.loads(r.read().decode("utf-8"))
        text = res.get("content", "")
        return {
            "text": text,
            "seconds": round(time.time() - t0, 1),
            "tokens": res.get("tokens_predicted"),
            "reply_sha256": _sha(text),
        }

    def chat(
        self,
        messages: list[dict[str, str]],
        n: int = 1,
        temperature: float = 0.7,
        max_tokens: int = 4096,
        seed: int = 0,
        prefill: str = "",
    ) -> list[str]:
        """n completions; `prefill` starts the assistant's reply (returned with it)."""
        prompt = qwen_prompt(messages) + prefill
        with ThreadPoolExecutor(max_workers=min(n, self.parallel)) as ex:
            outs = list(ex.map(lambda i: self._one(prompt, temperature, max_tokens, seed + i), range(n)))
        self.calls.append(
            {
                "model": self.model.name,
                "prompt_sha256": _sha(prompt),
                "n": n,
                "replies": [{k: v for k, v in o.items() if k != "text"} for o in outs],
            }
        )
        return [prefill + o["text"] for o in outs]


__all__ = ["Generator", "MODELS", "SPECS", "qwen_prompt"]
