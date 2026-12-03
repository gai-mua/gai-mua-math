"""Run the campaigns and write their records: `python -m gaimua.campaigns OUT_DIR`.

K2 (Problem 1), the end-to-end campaigns C1 and C2 of M3, the preregistered tests of Problems 16, 17 and 21, each with
its frozen manifest. Every judgment is
made by the Lean kernel; the records are written as JSON with the manifest digest they were run under.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

from gaimua.campaigns import c1, c2, k2, prereg
from gaimua.kernel_client import KernelConfig, KernelProcess


def main() -> int:
    """Run every M2 campaign through one kernel process and write the records."""
    out = Path(sys.argv[1])
    out.mkdir(parents=True, exist_ok=True)
    with KernelProcess(KernelConfig()) as k:
        records = {"K2-problem-01": k2.run(k), "C1-world-extension": c1.run(k), "C2-language-gap": c2.run(k)}
        for name, manifest, run in (
            ("P16", prereg.P16_MANIFEST, prereg.run_p16),
            ("P17", prereg.P17_MANIFEST, prereg.run_p17),
            ("P21", prereg.P21_MANIFEST, prereg.run_p21),
        ):
            frozen = prereg.freeze(dict(manifest))
            records[f"{name}-manifest"] = frozen
            records[f"{name}-result"] = run(k, frozen)
    for name, rec in records.items():
        (out / f"{name}.json").write_text(json.dumps(rec, ensure_ascii=False, indent=1) + "\n", encoding="utf-8")
    sys.stdout.write(f"campaigns: {len(records)} records written to {out}\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
