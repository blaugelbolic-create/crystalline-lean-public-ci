import json, re, sys, pathlib
old = json.loads(pathlib.Path(sys.argv[1]).read_text())
s = pathlib.Path(sys.argv[2]).read_text()
rows = re.findall(r"^'([^']+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)$", s, re.M)
new = {k: sorted(a.strip() for a in v.split(',') if a.strip()) for k,v in rows}
assert len(rows) == len(new) == len(old) == 65, (len(rows), len(new), len(old))
assert new == old, {k: (old.get(k), new.get(k)) for k in old.keys() | new.keys() if old.get(k) != new.get(k)}
print("All 65 exact baseline declaration names and axiom profiles reproduced.")
pathlib.Path("baseline-profiles.json").write_text(json.dumps(new, sort_keys=True, indent=2)+"\n")
