import json,sys
from pathlib import Path
import numpy as np
root=Path(sys.argv[1])
allfiles=[json.loads(f.read_text()) for f in root.rglob("result-*.json")]
assert len(allfiles)==8
rest=[json.loads(f.read_text()) for f in root.rglob("targeted-*.json")]
assert len(rest)==4
def stats(v):
    a=np.asarray(v,dtype=float)
    return {"n":len(a),"mean":float(a.mean()),"min":float(a.min()),"p01":float(np.quantile(a,.01)),"p10":float(np.quantile(a,.1)),"median":float(np.median(a)),"max":float(a.max())}
real=[];period=[]
for a in allfiles:
    if a["case"].startswith("zeros"):
        for mode,d in a["result"]["modes"].items():
            for r in d["rows"]:
                assert r["joint10"]+1e-10>=r["separate10"] and r["joint25"]+1e-10>=r["joint10"]
                real.append(dict(r,mode=mode,data=a["case"]))
    else:
        for i,m in enumerate(a["result"]["models"]):period.append(dict(m,case=a["case"],index=i))
merged=[r for r in real if r["mode"]!="original"]
assert len(real)==4480 and len(period)==40 and len(merged)==3840
report={"n_data_centers":len(real),"n_merged_centers":len(merged),"periodic_models":len(period)}
for label,p in [("all_merged",merged),("phase22_separated",[r for r in merged if r["phase_sep22"]]),("phase22_not_separated",[r for r in merged if not r["phase_sep22"]])]:
    if not p:continue
    report[label]={"joint25":stats([r["joint25"] for r in p]),
        "joint10_over_separate10":stats([r["joint10"]/r["separate10"] for r in p if r["separate10"]>1e-20]),
        "radius25_over_radius10":stats([r["joint25"]/r["joint10"] for r in p if r["joint10"]>1e-20])}
report["periodic_slack"]=stats([m["optimized"]["slack25_over_all_counted_zeros"] for m in period])
report["periodic_initial_slack"]=stats([m["initial"]["slack25_over_all_counted_zeros"] for m in period])
results=[]
for a in rest:
    for i,m in enumerate(a["models"]):
        for r in m["restored"]:
            results.append({k:v for k,v in dict(r,case=a["case"],index=i,mode=m["mode"]).items() if k not in ["positions","summary","rows"]})
report["restore_results"]=results
for full in (False,True):
    v=[r for r in results if r["full"]==full and r["feasible"]]
    report["restored_full" if full else "restored_bins"]={"feasible":len(v)}
    if v:
        report["restored_full" if full else "restored_bins"]["hard25"]=stats([r["restored_hard25"] for r in v])
        report["restored_full" if full else "restored_bins"]["smooth"]=stats([r["restored_smooth"] for r in v])
        report["restored_full" if full else "restored_bins"]["best"]=min(v,key=lambda r:r["restored_hard25"])
Path("final_campaign_analysis.json").write_text(json.dumps(report,indent=2)+"\n")
print(json.dumps(report,indent=2))
print("PASS cross-shard comparison")
