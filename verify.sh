#!/usr/bin/env bash
# Verify the source, then replay its theorem dependencies in a fresh Mathlib environment.
set -euo pipefail
cd "$(dirname "$0")"
case "${1:-}" in
  "") lake update
      lake exe cache get
      exec lake env bash verify.sh --local ;;
  --local) ;;
  *) echo "Use bash verify.sh or bash verify.sh --local" >&2; exit 2 ;;
esac
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
lean --version
lean --version | grep -Fq 'version 4.19.0,' || { echo 'Expected Lean 4.19.0' >&2; exit 1; }
echo 'Checking V34.lean. This takes several minutes.'
lean -j6 -DwarningAsError=true -o V34.olean V34.lean >Check.log 2>&1 || { cat Check.log; exit 1; }
while IFS= read -r name; do
  grep -Fxq "'$name' depends on axioms: [propext, Classical.choice, Quot.sound]" Check.log || {
    echo "Missing or unexpected axiom list for $name" >&2
    exit 1
  }
done <Targets.txt
echo 'All axiom lists passed. Replaying proofs.'
lean --run Replay.lean | tee Replay.log
while IFS= read -r name; do
  grep -Fxq "Kernel accepted $name" Replay.log || exit 1
done <Targets.txt
grep -Fxq 'Replay completed.' Replay.log
