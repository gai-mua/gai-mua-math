"""Gate L (Lean): the build and the axiom audit (BUILD-SOFTWARE §7, rows "Lean 构建" and "公理"; `[GM-FML-072]`).

  python -B tools/sw_axiom_gate.py          → PASS / FAIL, report in out/software/axiom-audit.json

L1  `lake build` succeeds with 0 errors and 0 warnings (replayed logs of cached modules included).
L2  `lake exe gaimua-audit` over `GaiMua`: 0 findings (axioms ⊆ {propext, Classical.choice, Quot.sound}; no sorryAx,
    ofReduceBool, ofReduceNat, trustCompiler; no unsafe, implemented_by, partial or extern on the trusted path;
    the gate's closure contains Lean's own collectAxioms on every theorem).
L3  source scan of the trusted path (GaiMua/Core, GaiMua/Records, GaiMua/Req.lean) with comments and strings removed:
    no `sorry`, `admit`, `native_decide`, `decide +native`, `ofReduceBool`, `implemented_by`, `extern`, `unsafe`,
    `partial`, `axiom`, `debug.skipKernelTC`; the scanner is run first on a counterexample and must flag it.
L4  negative controls: the audit of `AuditFixtures` flags every fixture of EXPECTED.json with its code, flags none of
    the clean declarations, and exits non-zero.
L5  preservation: every theorem of the frozen Appendix C (work/spec/data/lean-report.json) still exists under the same
    name, carries its clause in `@[gaimua_req]`, and has exactly the axioms the edition prints.
"""
from __future__ import annotations

import json
import re
import sys
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import swlib  # noqa: E402

FORBIDDEN_TOKENS = [r"\bsorry\b", r"\badmit\b", r"\bnative_decide\b", r"decide\s*\+native", r"\bofReduceBool\b",
                    r"\bofReduceNat\b", r"\bimplemented_by\b", r"@\[\s*extern\b", r"\bextern\b", r"\bunsafe\b",
                    r"\bpartial\b", r"^\s*(?:private\s+|protected\s+)?axiom\b", r"skipKernelTC", r"\btrustCompiler\b"]


def strip_lean(src: str) -> str:
    """Remove nested block comments, line comments and string literals, keeping line structure."""
    out: list[str] = []
    i, depth, n = 0, 0, len(src)
    while i < n:
        if src.startswith("/-", i):
            depth += 1
            i += 2
            continue
        if depth and src.startswith("-/", i):
            depth -= 1
            i += 2
            continue
        if depth:
            out.append("\n" if src[i] == "\n" else " ")
            i += 1
            continue
        if src.startswith("--", i):
            j = src.find("\n", i)
            i = n if j < 0 else j
            continue
        if src[i] == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            out.append('""')
            i = j + 1
            continue
        out.append(src[i])
        i += 1
    return "".join(out)


def scan(text: str) -> list[tuple[int, str]]:
    hits = []
    for ln, line in enumerate(strip_lean(text).split("\n"), 1):
        for pat in FORBIDDEN_TOKENS:
            if re.search(pat, line):
                hits.append((ln, pat))
    return hits


def trusted_sources() -> list[Path]:
    g = swlib.LEAN / "GaiMua"
    files = sorted((g / "Core").rglob("*.lean")) + sorted((g / "Records").rglob("*.lean")) + [g / "Req.lean"]
    files.append(g / "Core.lean")
    return [f for f in files if f.exists()]


def main() -> int:
    swlib.setup_stdout()
    fails: list[str] = []
    swlib.OUT.mkdir(parents=True, exist_ok=True)

    # L1
    b = swlib.lake(["build"])
    log = b.stdout + b.stderr
    warns = [ln for ln in log.splitlines() if re.search(r"\bwarning\b", ln, re.I)]
    errs = [ln for ln in log.splitlines() if re.search(r"\berror\b", ln, re.I)]
    if b.returncode != 0 or errs:
        fails.append(f"L1 lake build failed ({len(errs)} error lines)")
        print(log[-3000:])
    if warns:
        fails.append(f"L1 {len(warns)} warning line(s): " + "; ".join(w[:160] for w in warns[:5]))
    print(f"L1 lake build: exit {b.returncode}, {len(errs)} errors, {len(warns)} warnings")

    # L2
    report_path = swlib.OUT / "axiom-audit.json"
    a = swlib.lake(["exe", "gaimua-audit", "--json", str(report_path)])
    print("L2 " + a.stdout.strip().replace("\n", "\n   "))
    report = json.loads(report_path.read_text(encoding="utf-8")) if report_path.exists() else {"findings": ["missing"]}
    if a.returncode != 0 or report["findings"]:
        fails.append(f"L2 axiom audit: {len(report['findings'])} finding(s)")

    # L3: the scanner's own counterexample first
    probe = "theorem t : 1 = 1 := by native_decide\n-- sorry in a comment is fine\n/- unsafe in a block -/\n" \
            'def s := "partial in a string"\nunsafe def u := 0\n'
    ph = scan(probe)
    if sorted({p for _, p in ph}) != sorted({r"\bnative_decide\b", r"\bunsafe\b"}) or len(ph) != 2:
        fails.append(f"L3 scanner self-test failed: {ph}")
    hits = []
    for f in trusted_sources():
        for ln, pat in scan(f.read_text(encoding="utf-8")):
            hits.append(f"{f.relative_to(swlib.LEAN).as_posix()}:{ln} {pat}")
    if hits:
        fails.append(f"L3 {len(hits)} forbidden token(s): " + "; ".join(hits[:8]))
    print(f"L3 source scan: {len(trusted_sources())} trusted files, {len(hits)} hits; scanner self-test "
          f"{'PASS' if len(ph) == 2 else 'FAIL'}")

    # L4
    fb = swlib.lake(["build", "AuditFixtures"])
    if fb.returncode != 0:
        fails.append("L4 AuditFixtures do not build")
    fx_path = swlib.OUT / "axiom-audit-fixtures.json"
    fa = swlib.lake(["exe", "gaimua-audit", "--root", "AuditFixtures", "--trusted", "AuditFixtures",
                     "--json", str(fx_path)])
    fx = json.loads(fx_path.read_text(encoding="utf-8"))
    exp = json.loads((swlib.LEAN / "AuditFixtures" / "EXPECTED.json").read_text(encoding="utf-8"))
    flagged = {(f["decl"], f["code"]) for f in fx["findings"]}
    missed = []
    for m in exp["must_flag"]:
        ok = any(d == m["decl"] and (c == m["code"] or (m["code"].endswith("*") and c.startswith(m["code"][:-1])))
                 for d, c in flagged)
        if not ok:
            missed.append(f"{m['decl']} {m['code']}")
    false_pos = sorted({d for d, _ in flagged if d in exp["must_pass"]})
    if missed or false_pos or fa.returncode == 0:
        fails.append(f"L4 negative controls: missed {missed}, false positives {false_pos}, exit {fa.returncode}")
    print(f"L4 negative controls: {len(exp['must_flag'])} expected flags, {len(missed)} missed, "
          f"{len(false_pos)} false positives, exit {fa.returncode}")

    # L5
    frozen = json.loads((swlib.DATA / "lean-report.json").read_text(encoding="utf-8"))
    have = {t["name"]: t for t in report.get("theorems", [])}
    lost = []
    for t in frozen["theorems"]:
        h = have.get(t["name"])
        if h is None:
            lost.append(f"{t['name']} missing")
        elif sorted(h["axioms"]) != sorted(t["axioms"]):
            lost.append(f"{t['name']} axioms {h['axioms']} != {t['axioms']}")
        elif t["clause"] not in h["requirements"]:
            lost.append(f"{t['name']} not bound to {t['clause']}")
    if lost:
        fails.append("L5 Appendix C theorems: " + "; ".join(lost))
    print(f"L5 Appendix C preservation: {len(frozen['theorems'])} theorems, {len(lost)} lost or changed")

    if fails:
        print("AXIOM GATE FAIL\n  " + "\n  ".join(fails))
        return 1
    print("AXIOM GATE PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
