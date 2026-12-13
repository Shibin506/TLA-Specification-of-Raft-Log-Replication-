#!/usr/bin/env bash
# Run every model and check each one ends the way it should:
# the correct spec passes, and the two deliberately broken setups fail.
#   scripts/check-all.sh            all models
#   scripts/check-all.sh raft3 ...  only these
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
OUT="${OUT:-$ROOT/out}"
mkdir -p "$OUT"

# model:expected outcome (pass, or the line TLC must print)
EXPECT=(
  "raft3:pass"
  "raft5:pass"
  "raft3_refinement:pass"
  "live3:pass"
  "live5:pass"
  "raft3_buggy:Invariant StateMachineSafety is violated"
  "live3_naive:Temporal property EventuallyLeader was violated"
)

want=("$@")
status=0
for entry in "${EXPECT[@]}"; do
  model="${entry%%:*}"; expected="${entry#*:}"
  if [ ${#want[@]} -gt 0 ] && [[ ! " ${want[*]} " =~ " $model " ]]; then continue; fi
  log="$OUT/$model.log"
  start=$(date +%s)
  "$ROOT/scripts/tlc.sh" "$model" > "$log" 2>&1
  secs=$(( $(date +%s) - start ))
  states=$(grep -oE '[0-9,]+ distinct states found' "$log" | tail -1)
  if [ "$expected" = "pass" ]; then
    if grep -q "Model checking completed. No error has been found." "$log"; then
      echo "PASS  $model  (${states:-?}, ${secs}s)"
    else
      echo "FAIL  $model  expected no errors; see $log"; status=1
    fi
  else
    if grep -qF "$expected" "$log"; then
      echo "PASS  $model  (counterexample found as expected: \"$expected\", ${secs}s)"
    else
      echo "FAIL  $model  expected \"$expected\"; see $log"; status=1
    fi
  fi
done
exit $status
