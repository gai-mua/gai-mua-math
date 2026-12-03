"""E7 (RELEASE-PLAN.md, D93): write RESULTS-v1.0.0.json from the runs of E7 and the archived records.

  (from work/engine) uv run --frozen python -B ../release/results.py   → work/release/RESULTS-v1.0.0.json

* the ablation: the four configurations of work/release/e7/*.json on the S4′ task of v19-dev-s4, each through
  `gaimua.eval.results.configuration` (every target listed, counts with their denominators, seconds and kernel
  calls), and the complete configuration compared with the archived run (out/m5/cycles/v19-dev-s4/B1-s4v4.json);
* the rerun of v19-steady-1 as v19-steady-1-r100 (out/m5/cycles/v19-steady-1-r100/), stage by stage against the
  archive, when it has been run;
* the archived results that are not recomputed (the meta-layer M1, M2 and G-code; the replays of AHM node 1, of the
  no-hard-coding scan R-9 and of the catalogue routing), each by its SHA-256 and its recorded success;
* the frozen baseline (work/BASELINE-v1.0.0.json) the runs were made on.
A configuration not yet run is listed as such; nothing is filled in by hand. The file is written once per run of this
script and is never edited.
"""
from __future__ import annotations

import hashlib
import json
import sys
from pathlib import Path
from typing import Any

from gaimua.eval import results as R

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
OUT = ROOT / "out" / "software" / "RESULTS-v1.0.0.json"
CONFIGS = [("E0", "E0.json"), ("E0+E3", "E0_E3.json"), ("E0+E2", "E0_E2.json"), ("full", "full.json")]
ARCHIVED = [
    ("M1 reflection: the meta layer writes the next cycle", "archive/cycles/v19-build/B12-meta.json"),
    ("M2 latent ranking on held-out files", "archive/cycles/v19-steady-1/B3-latent.json"),
    ("G-code repairs through the code gate", "archive/cycles/v19-build/B7-gcode.json"),
    ("AHM node 1: the fixed-point theorem (Lean)", "lean/GaiMua/Research/StandardConjectures/AlienHodgeNode1.lean"),
    ("R-9: no conclusion written into the engine-general modules", "archive/rsl/NOHARDCODE.json"),
    ("catalogue routing", "archive/router/SUMMARY.json"),
]
sys.stdout.reconfigure(encoding="utf-8", errors="replace")


def sha(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def load(p: Path) -> Any:
    return json.loads(p.read_text(encoding="utf-8"))


def main() -> int:
    prereg = load(ROOT / "data" / "v19-dev-s4.json")
    targets = prereg["stages"][0]["args"]["targets"]
    archived_s4 = load(ROOT / "out" / "m5" / "cycles" / "v19-dev-s4" / "B1-s4v4.json")
    ablation: list[dict[str, Any]] = []
    for name, f in CONFIGS:
        p = HERE / "e7" / f
        if not p.exists():
            ablation.append({"config": name, "status": "not run"})
            continue
        ablation.append(R.configuration(load(p), targets))
    full = next((c for c in ablation if c.get("config") == "full" and "outcomes" in c), None)
    rerun_dir = ROOT / "out" / "m5" / "cycles" / "v19-steady-1-r100"
    arch_dir = ROOT / "out" / "m5" / "cycles" / "v19-steady-1"
    rerun = []
    if rerun_dir.exists():
        for f in sorted(rerun_dir.glob("B*.json")):
            now = load(f)
            then = load(arch_dir / f.name) if (arch_dir / f.name).exists() else None
            row = {"stage": now["id"], "success": now["success"], "seconds": now["seconds"],
                   "archived_success": then["success"] if then else None,
                   "archived_seconds": then["seconds"] if then else None, "sha256": sha(f)}
            res = (now.get("record") or {}).get("results")
            if isinstance(res, dict) and "proved" in now["record"]:
                # a target taken from the proof cache is a replay of an earlier proof, not a proof of this run
                row["proved"] = {t: r.get("by") for t, r in res.items() if r.get("proved")}
                row["from_cache"] = sorted(t for t, by in row["proved"].items() if by == "cache")
            rerun.append(row)
    archived = []
    for what, rel in ARCHIVED:
        p = ROOT / rel
        rec: dict[str, Any] = {"what": what, "file": rel, "present": p.exists()}
        if p.exists():
            rec["sha256"] = sha(p)
            if p.suffix == ".json":
                d = load(p)
                rec["success"] = (d["success"] if "success" in d else d["pass"] if "pass" in d
                                  else all(d["rungs"].values()) if "rungs" in d else None)
        archived.append(rec)
    baseline = load(ROOT / "data" / "BASELINE-v1.0.0.json")
    doc = {
        "release": "GAI-MUA Math 1.0 (Topos-MoE)",
        "baseline": {"files": len(baseline.get("files", {})), "digest": baseline.get("digest")},
        "task": {"cycle": prereg["cycle"], "targets": targets, "args": prereg["stages"][0]["args"]},
        "ablation": ablation,
        "archived_run": {"file": "archive/cycles/v19-dev-s4/B1-s4v4.json",
                         "sha256": sha(ROOT / "out" / "m5" / "cycles" / "v19-dev-s4" / "B1-s4v4.json"),
                         "proved": archived_s4["record"]["proved"], "seconds": archived_s4["seconds"]},
        "full_vs_archived": R.compare(full, archived_s4["record"]["proved"], targets) if full else None,
        "rerun_v19_steady_1": rerun or "not run",
        "archived": archived,
    }
    OUT.write_bytes((json.dumps(doc, ensure_ascii=False, indent=1) + "\n").encode("utf-8"))
    for c in ablation:
        print(c["config"], c.get("proved", c.get("status")), c.get("seconds", ""))
    print("full vs archived:", doc["full_vs_archived"])
    print("archived:", [(a["what"][:24], a["present"], a.get("success")) for a in archived])
    return 0


if __name__ == "__main__":
    sys.exit(main())
