#!/usr/bin/env bash
# Fast independent check. Requires Lean 4.35.0, Python 3 and NumPy.
set -euo pipefail
cd "$(dirname "$0")"
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
lean --version | grep -F 'version 4.35.0,'
for module in Transfer Fiber; do
  lean -o "$dir/$module.olean" "$module.lean" | tee "$dir/$module.log"
done
python3 - "$dir" <<'PY'
from pathlib import Path
import sys,re
expected={"Transfer":{"gramCommutes","cutFixed","noLeak","sumCommutes","glueRank"},
          "Fiber":{"invert","transport","ontoFiber","oneToOne"}}
for mod,names in expected.items():
    data=(Path(sys.argv[1])/(mod+".log")).read_text()
    rows=re.findall(r"^'([^']+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)$",data,re.M)
    if {n for n,_ in rows}!={mod+"."+s for s in names} or len(rows)!=len(names): raise SystemExit("missing declaration")
    for n,ax in rows:
        if set(a.strip() for a in ax.split(",") if a.strip())-{"propext","Classical.choice","Quot.sound"}: raise SystemExit(n+" unexpected axiom")
PY
LEAN_PATH="$dir" leanchecker -v Transfer Fiber
python3 -c 'import sys; sys.exit(0 if __debug__ else 1)'
python3 check.py
