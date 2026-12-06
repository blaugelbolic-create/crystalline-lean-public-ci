#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
test -d upstream/grh-compact/.lake
test "$#" -gt 0 || { echo "Usage: bash research/check-lean.sh New.Selmer.Module [Module...]"; exit 2; }
cp extensions/CrystallineDirectCap.lean extensions/CrystallineSplit*.lean upstream/grh-compact/src/New/Selmer/
cp extensions/columns/CrystallineSplitLocal.lean upstream/grh-compact/src/New/Columns/
export PATH="$HOME/.elan/bin:$PATH"
cd upstream/grh-compact
for module in "$@"; do
  timeout --signal=TERM --kill-after=15s 240s lake build "$module"
done
