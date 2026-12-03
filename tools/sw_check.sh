#!/usr/bin/env bash
# The software gates of the repository in one command.
#
#   bash tools/sw_check.sh            all gates
#
# Gates: the tests; the Lean build and the axiom audit; Lean and Python on the shared vectors; the traceability matrix
# against the code. Every gate must PASS; the summary is written to out/software/GATES.md.
set -uo pipefail
P="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin:$PATH"
export PYTHONIOENCODING=utf-8 PYTHONDONTWRITEBYTECODE=1
OUT="$P/out/software"; mkdir -p "$OUT"
LOG="$OUT/gates.log"; : > "$LOG"
declare -a NAMES RESULTS
FAILED=0

gate() {  # gate NAME DIR COMMAND...
  local name="$1" dir="$2"; shift 2
  local t0=$SECONDS
  printf '== %s\n' "$name" >> "$LOG"
  (cd "$dir" && "$@") >> "$LOG" 2>&1
  local rc=$?
  NAMES+=("$name"); RESULTS+=("$([[ $rc -eq 0 ]] && echo PASS || echo FAIL) ($((SECONDS - t0)) s)")
  [[ $rc -eq 0 ]] || FAILED=1
  printf '%-42s %s\n' "$name" "${RESULTS[-1]}"
}

gate "tests"                    "$P" uv run --frozen pytest -q
gate "Lean build + axiom audit"  "$P" python -B tools/sw_axiom_gate.py
gate "Lean = shared vectors"     "$P/lean" lake exe gaimua-vectors ../vectors/canonical-v1.json ../vectors/records-v1.json "$OUT/vectors-lean.json"
gate "traceability"              "$P" python -B tools/traceability.py

{
  echo "# Software gates"
  echo
  echo "| gate | result |"
  echo "|---|---|"
  for i in "${!NAMES[@]}"; do echo "| ${NAMES[$i]} | ${RESULTS[$i]} |"; done
  echo
  echo "**$([[ $FAILED -eq 0 ]] && echo ALL PASS || echo FAIL)**"
} | tee "$OUT/GATES.md"
exit $FAILED
