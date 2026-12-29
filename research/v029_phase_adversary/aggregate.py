import json,sys
from pathlib import Path
import numpy as np
p=Path(sys.argv[1])
allfile=[json.loads(f.read_text()) for f in p.glob("result-*.json")]
assert len(allfile)==8
out={"real":{},"periodic":[]}
for a in allfile:
    if a["case"].startswith("zeros"):
        r=a["result"];out["real"][a["case"]]={"source":r["dataset"],"modes":{}}
        for m,v in r["modes"].items():
            out["real"][a["case"]]["modes"][m]={"mean25":v["summary"]["joint25"]["mean"],"p01_25":v["summary"]["joint25"]["p01"],
                "mean10":v["summary"]["joint10"]["mean"],"mean_separate10":v["summary"]["separate10"]["mean"],
                "slack":v["summary"]["counterfactual_slack25_if_mean_representative"],
                "n":v["summary"]["count"],"phase":v["population_phase"],"trunc_energy":v["energy"]["truncated_pair"]}
    else:
        for i,m in enumerate(a["result"]["models"]):
            out["periodic"].append({"case":a["case"],"index":i,"mode":m["mode"],"loss":m["after_spectral_loss"],
                  "mean_slack":m["optimized"]["slack25_over_all_counted_zeros"],"initial_slack":m["initial"]["slack25_over_all_counted_zeros"],
                  "energy":m["pair_energy"]})
Path("campaign_summary.json").write_text(json.dumps(out,indent=2))
real=[(h,m,d) for h,e in out["real"].items() for m,d in e["modes"].items()]
ad=[d for h,m,d in real if m!="original"]
print("TOTAL_REAL",sum(e["source"]["count"] for e in out["real"].values()),"centers",sum(d["n"] for _,_,d in real))
print("REAL_MERGED_LOWER_MEAN_SLACK",min(d["slack"] for d in ad),"MAX",max(d["slack"] for d in ad))
print("REAL_MERGED_PHASE_MIN",min(d["phase"]["fraction_22_greedy_separated"] for d in ad),"MAX",max(d["phase"]["fraction_22_greedy_separated"] for d in ad),"eligible",sum(d["phase"]["eligible_centers"] for d in ad))
for m in ["original","smallest","largest","random","periodic","clustered","phase"]:
 ds=[d for h,k,d in real if k==m]
 print("MODE",m,"energy_alpha1", [round(d["trunc_energy"][-1],6) for d in ds],"mean_slack", [None if d["slack"] is None else round(d["slack"],8) for d in ds],"phase_min", min(d["phase"]["fraction_22_greedy_separated"] for d in ds),"p01_min",min(d["p01_25"] for d in ds))
q=out["periodic"]
print("PERIODIC",len(q),"min_slack",min(d["mean_slack"] for d in q),"max_slack",max(d["mean_slack"] for d in q),"worst_spectral_loss",max(d["loss"] for d in q))
print("PERIODIC_ENERGY_RANGES",np.min([d["energy"] for d in q],axis=0).tolist(),np.max([d["energy"] for d in q],axis=0).tolist())
print("PASS aggregate")
