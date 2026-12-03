"""E4 end-to-end smoke run of Topos-MoE with the models on (RELEASE-PLAN.md E4): a statement that no closer finishes.

  (from work/engine) uv run --frozen python -B ../release/e4_smoke.py   → work/release/E4-SMOKE.json
"""
from __future__ import annotations

import json
import sys
from pathlib import Path

from gaimua.discover import moe

OUT = Path(__file__).resolve().parents[1] / "out" / "software" / "recorded-run.json"
STATEMENTS = [
    "∀ n : ℕ, (∑ i ∈ Finset.range (n + 1), i) * 2 = n * (n + 1)",
]


def main() -> int:
    rows = []
    for s in STATEMENTS:
        r = moe.prove(s, opens=["Finset"], kernels=2)
        rows.append(r.as_json())
        print(s, "proved" if r.proved else f"open: {r.obstruction}", r.verdicts, flush=True)
    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(json.dumps(rows, ensure_ascii=False, indent=1) + "\n", encoding="utf-8")
    return 0


if __name__ == "__main__":
    sys.exit(main())
