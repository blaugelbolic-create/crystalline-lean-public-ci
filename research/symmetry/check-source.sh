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
# Keep the entire New module namespace in Lake. Lean resolves the first
# directory matching the root component before checking the rest of the path.
mkdir -p "$work/AuditV018"
cp "$src/V018Explicit.lean" "$work/AuditV018/"
sed 's/^import New[.]Selmer[.]V018Explicit$/import AuditV018.V018Explicit/' "$src/V018ZeroCost.lean" > "$work/AuditV018/V018ZeroCost.lean"
cp "$src/V019Transport.lean" "$work/AuditV018/"
lake env bash -euo pipefail -c '
  export LEAN_PATH="$1:$LEAN_PATH"
  for mod in V018Explicit V018ZeroCost V019Transport; do
    lean --tstack=400000 -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 -DmaxHeartbeats=4000000 --root="$1" -o "$1/AuditV018/$mod.olean" "$1/AuditV018/$mod.lean" | tee "$1/$mod.log"
  done
  leanchecker -v AuditV018.V018Explicit
  leanchecker -v AuditV018.V018ZeroCost
  leanchecker -v AuditV018.V019Transport
' _ "$work" "$src"
python3 - "$work" <<'PY'
import re,sys,pathlib
for m,expected in [('V018Explicit',{'exists_comparison_forms_explicit'}),
                   ('V018ZeroCost',{'V018.zero_leak','V018.all_label_heights_of_pairing'}),
                   ('V019Transport',{'V019.pairing_of_coordinates','V019.trace_datum','V019.delta_datum','V019.glue_test','V019.shift','V019.covariance','V019.pairing','V019.heights'})]:
    s=(pathlib.Path(sys.argv[1])/(m+'.log')).read_text()
    rows=re.findall(r"^'([^']+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)$",s,re.M)
    if {n for n,_ in rows}!=expected or len(rows)!=len(expected): raise SystemExit('missing profiles')
    for n,ax in rows:
        if set(a.strip() for a in ax.split(',') if a.strip())-{'propext','Classical.choice','Quot.sound'}: raise SystemExit(n+' unexpected axiom')
PY
