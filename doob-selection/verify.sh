#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p verification/final
for module in Selector Stream StreamExistence Finite Measure Partial Domination Theorem; do
  ./check-file.sh "DoobSelection/$module.lean" -o "DoobSelection/$module.olean" \
    > "verification/final/$module.log" 2>&1
  printf '%s: EXIT=0\n' "$module"
done
./check-file.sh DoobSelection.lean -o DoobSelection.olean > verification/final/Root.log 2>&1
printf 'Root: EXIT=0\n'
# The following two integration checks use the unchanged Agafonov core already
# included in check-file.sh's LEAN_PATH. They are not standalone dependencies.
./check-file.sh DoobSelection/CoreCompatibility.lean -o DoobSelection/CoreCompatibility.olean \
  > verification/final/CoreCompatibility.log 2>&1
printf 'CoreCompatibility: EXIT=0\n'
# The mixed non-module production/measure import uses the separately authorized
# 4 GiB ceiling; the isolated measure proof above remains at 3 GiB.
./check-integration.sh DoobSelection/AgafonovTheorem.lean -o DoobSelection/AgafonovTheorem.olean \
  > verification/final/AgafonovTheorem.log 2>&1
printf 'AgafonovTheorem: EXIT=0\n'
