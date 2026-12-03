"""E7 (RELEASE-PLAN.md, D93): the results of GAI-MUA Math 1.0, computed once on the frozen baseline.

  (from work/engine, after `source ../../.toolchain/env.sh`)
  uv run --frozen python -u -B ../release/e7_run.py [CONFIG ...]   → work/release/e7/<config>.json

The task is the masked regeneration S4′ of the v19 cycle `v19-dev-s4` (six theorems of `RSLTheory`, each hidden from
the engine with everything after it, regenerated and checked by the kernel), with the arguments of that preregistered
spec. The four configurations of Topos-MoE differ only in which experts are on:

* `E0`        — the closers (no model; the step search runs without its model: premises and Lean's closers);
* `E0+E3`     — E0 and the step expert (BFS-Prover-V2-7B), no whole-proof expert;
* `E0+E2`     — E0 and the whole-proof expert (Goedel-Prover-V2-8B), the step search without its model;
* `full`      — E0, E2 and E3: the rerun of `v19-dev-s4` on the frozen code (the archived run is the comparison).

An expert is switched off from outside (the whole-proof generator answers nothing; the step search is opened without
its model); the code of the stage library is not changed. The model files are those of `gaimua.models` (GAIMUA_MODELS).
"""
from __future__ import annotations

import contextlib
import json
import sys
import time
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import m5_v19 as V19  # noqa: E402

from gaimua.discover import genmodel as GM  # noqa: E402
from gaimua.discover import proofsearch as PSE  # noqa: E402

OUT = HERE / "e7"
SPEC = json.loads((ROOT / "data" / "v19-dev-s4.json").read_text(encoding="utf-8"))
ARGS = SPEC["stages"][0]["args"]
CONFIGS = {"E0": (False, False), "E0+E3": (False, True), "E0+E2": (True, False), "full": (True, True)}


class _Silent:
    """The whole-proof generator switched off: it starts nothing and answers with no text."""

    def __init__(self, *_a: Any, **_k: Any) -> None:
        self.calls: list[dict[str, Any]] = []
        self.parallel = 1

    def __enter__(self) -> _Silent:
        return self

    def __exit__(self, *_: object) -> None:
        return None

    def chat(self, _msgs: Any, n: int = 1, **_k: Any) -> list[str]:
        return [""] * n


def run(name: str) -> dict[str, Any]:
    e2, e3 = CONFIGS[name]
    real_gen, real_session = GM.Generator, PSE.session

    @contextlib.contextmanager
    def session(*a: Any, **k: Any) -> Any:
        k["use_model"] = bool(k.get("use_model", True)) and e3
        with real_session(*a, **k) as s:
            yield s

    GM.Generator = real_gen if e2 else _Silent  # type: ignore[misc]
    PSE.session = session  # type: ignore[assignment]
    try:
        t0 = time.time()
        rec, ok = V19.s4_v4({}, **ARGS)
        rec = {"config": name, "experts": {"E0": True, "E2": e2, "E3": e3}, "stage_ok": ok,
               "seconds": round(time.time() - t0, 1), **rec}
    finally:
        GM.Generator, PSE.session = real_gen, real_session  # type: ignore[misc]
    OUT.mkdir(exist_ok=True)
    (OUT / f"{name.replace('+', '_')}.json").write_text(json.dumps(rec, ensure_ascii=False, indent=1) + "\n",
                                                         encoding="utf-8")
    proved = {t: (r.get("proved"), r.get("by")) for t, r in rec.get("results", {}).items()}
    print(name, rec.get("count"), rec["seconds"], proved, flush=True)
    return rec


def main() -> int:
    for name in sys.argv[1:] or list(CONFIGS):
        run(name)
    return 0


if __name__ == "__main__":
    sys.exit(main())
