"""The traceability matrix of the frozen edition (Chapter 98; [GM-CNF-015], [GM-CNF-018]-[GM-CNF-024]).

  python tools/traceability.py            → out/software/traceability.json and TRACEABILITY.md
  python tools/traceability.py --check    → exit 1 if the matrix on disk differs, or a binding does not resolve

The matrix of the edition is frozen in `data/traceability.json` (one row per requirement, generated when the
specification was sealed). This script reproduces it and checks every binding against the code in this repository:
a Lean module must exist under `lean/` and contain its declaration; a Python module must exist under `src/` and
contain its symbol; every pytest receipt must name a test file that exists. A missing binding is an error.
"""
from __future__ import annotations

import json
import sys
from pathlib import Path

sys.dont_write_bytecode = True
PROJ = Path(__file__).resolve().parents[1]
DATA = PROJ / "data" / "traceability.json"
OUT = PROJ / "out" / "software"
sys.stdout.reconfigure(encoding="utf-8", errors="replace")


def lean_path(module: str) -> Path:
    return PROJ / "lean" / (module.replace(".", "/") + ".lean")


def python_path(module: str) -> Path:
    return PROJ / "src" / (module.replace(".", "/") + ".py")


def main() -> int:
    matrix = json.loads(DATA.read_text(encoding="utf-8"))
    rows = matrix["rows"]
    bad = []
    for r in rows:
        for m in r.get("implementing_modules", []):
            mod, sym = m["module"], m["symbol"].split(".")[-1]
            p = lean_path(mod) if m["lang"] == "lean" else python_path(mod)
            if not p.exists():
                bad.append(f"{r['clause_id']}: {m['lang']} module {mod} missing")
            elif sym and sym not in p.read_text(encoding="utf-8"):
                bad.append(f"{r['clause_id']}: {sym} not in {p.relative_to(PROJ).as_posix()}")
        for t in r.get("test_receipts", []):
            ref = t.get("ref", "")
            f = ref.split("::")[0]
            if f.startswith("tests/") and not (PROJ / f).exists():
                bad.append(f"{r['clause_id']}: test file {f} missing")
    OUT.mkdir(parents=True, exist_ok=True)
    out = OUT / "traceability.json"
    text = json.dumps(matrix, ensure_ascii=False, indent=1) + "\n"
    md = ["# Traceability matrix", "",
          f"- edition: {matrix.get('edition')}",
          f"- requirements: {matrix['summary']['requirements']}",
          f"- implemented: {matrix['summary']['implemented']}",
          "", "| requirement | part | chapter | status |", "|---|---|---|---|"]
    md += [f"| {r['clause_id']} | {r['part']} | {r.get('chapter')} | {r['status']} |" for r in rows]
    if "--check" in sys.argv:
        same = out.exists() and out.read_text(encoding="utf-8") == text
        print("traceability: bindings", "PASS" if not bad else f"{len(bad)} missing",
              "| matrix", "PASS" if same else "DIFF")
        for b in bad[:20]:
            print("  ", b)
        return 1 if bad or not same else 0
    out.write_text(text, encoding="utf-8", newline="\n")
    (OUT / "TRACEABILITY.md").write_text("\n".join(md) + "\n", encoding="utf-8", newline="\n")
    print(f"traceability: {len(rows)} rows, {len(bad)} unresolved bindings")
    for b in bad[:20]:
        print("  ", b)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
