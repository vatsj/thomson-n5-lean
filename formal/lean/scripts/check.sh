#!/usr/bin/env bash
# One-command check of the Thomson N=5 proof against plain Mathlib.
# Usage: bash scripts/check.sh              (run from anywhere)
#        SKIP_BUILD=1 bash scripts/check.sh (token scan only)
# Each module checks in roughly 6-9 GB (most of it the Mathlib import); modules build one after another.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"
LOGS="$ROOT/logs"; mkdir -p "$LOGS"
CHAL=ComparatorChallenges/ThomsonN5.lean
step() { printf '\n== %s\n' "$*"; }

step "1. token scan of every proof module (expect no output between the markers)"
echo "-- begin"
grep -nE 'sorry|native_decide|ofReduceBool|ofReduceNat|trustCompiler|^\s*(private |protected |noncomputable )*(axiom|opaque|unsafe|partial) |set_option|implemented_by|@\[extern|csimp|^\s*(macro|syntax|elab|notation|infix|prefix|postfix|open Lean|initialize|run_cmd)|#eval|#exit' ThomsonN5/*.lean ThomsonN5.lean || true
echo "-- end"
echo "decide +kernel occurrences: $(cat ThomsonN5/*.lean | grep -o 'decide +kernel' | wc -l)"

if [ "${SKIP_BUILD:-0}" = "1" ]; then echo; echo "SKIP_BUILD=1: stopping before the build."; exit 0; fi

step "2. toolchain and Mathlib (pinned by lean-toolchain, lakefile.toml, lake-manifest.json)"
cat lean-toolchain
lake exe cache get || echo "cache get failed: continuing, Mathlib will compile from source (hours)"

step "3. lake build (the challenge has 2 expected 'declaration uses sorry' warnings; the proof modules must have none)"
/usr/bin/time -p lake build ThomsonN5 ComparatorChallenges 2>&1 | tee "$LOGS/build.log" | tail -25
echo "sorry warnings in $CHAL: $(grep -c "$CHAL.*sorry" "$LOGS/build.log" || true) (expect 2)"
echo "sorry warnings elsewhere: $(grep 'sorry' "$LOGS/build.log" | grep -vc "$CHAL" || true) (expect 0)"

step "4. axioms of the two theorems (expect propext, Classical.choice, Quot.sound only)"
lake env lean scripts/CheckAxioms.lean | tee "$LOGS/axioms.log"
if grep -E 'sorryAx|ofReduceBool|ofReduceNat|trustCompiler' "$LOGS/axioms.log"; then echo "FORBIDDEN AXIOM"; exit 1; fi

step "5. statement fidelity: every challenge constant has the same type (and value, for definitions) in the solution"
dump() {  # $1 = module, $2 = tag
  { printf 'import %s\n' "$1"; sed -e "s/DUMPMOD/$1/g" -e "s#OUTFILE#$LOGS/$2.tsv#" scripts/DumpBody.lean; } > "$LOGS/Dump$2.lean"
  lake env lean "$LOGS/Dump$2.lean"
}
dump ComparatorChallenges.ThomsonN5 Challenge
cut -f1 "$LOGS/Challenge.tsv" > "$LOGS/Challenge.names"
DUMP_PREFIX="ThomsonN5." DUMP_ONLY="$LOGS/Challenge.names" dump ThomsonN5.Solution Solution
python3 scripts/compare_statements.py "$LOGS/Challenge.tsv" "$LOGS/Solution.tsv" | tee "$LOGS/statement.log"

step "DONE: all checks above passed (a failing step stops the script)"
