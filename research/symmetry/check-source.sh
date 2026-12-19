#!/usr/bin/env bash
# Use a prepared checkout after the pinned V017 build. No copying over source.
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
cd "${1:?expected path to prepared upstream/grh-compact}"
test "$(git rev-parse HEAD)" = 72fead102f663d5c7a407964a13dc0cf9d977207
test -f .lake/build/lib/lean/New/Selmer/V017JointCuts.olean
cmp "$src/../v017/V017JointCuts.lean" src/New/Selmer/V017JointCuts.lean
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/New/Selmer"
lake env bash -euo pipefail -c '
  export LEAN_PATH="$1:$LEAN_PATH"
  for mod in V018Explicit V018ZeroCost; do
    cp "$2/$mod.lean" "$1/New/Selmer/"
    lean --root="$1" -o "$1/New/Selmer/$mod.olean" "$1/New/Selmer/$mod.lean" | tee "$1/$mod.log"
  done
  leanchecker -v New.Selmer.V018Explicit New.Selmer.V018ZeroCost
' _ "$work" "$src"
python3 - "$work" <<'PY'
import re,sys,pathlib
for m,expected in [('V018Explicit',{'exists_comparison_forms_explicit'}),
                   ('V018ZeroCost',{'V018.zero_leak','V018.all_label_heights_of_pairing'})]:
    s=(pathlib.Path(sys.argv[1])/(m+'.log')).read_text()
    rows=re.findall(r"^'([^']+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)$",s,re.M)
    if {n for n,_ in rows}!=expected or len(rows)!=len(expected): raise SystemExit('missing profiles')
    for n,ax in rows:
        if set(a.strip() for a in ax.split(',') if a.strip())-{'propext','Classical.choice','Quot.sound'}: raise SystemExit(n+' unexpected axiom')
PY
