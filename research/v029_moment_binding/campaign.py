"""Use frozen V9 adversarial positions, without retuning them to the new constraints."""
import json,sys,argparse
from pathlib import Path
import numpy as np
from scan import B,mat,complex_fit,realfit,sdpfit
p=argparse.ArgumentParser()
p.add_argument("--periodic",type=Path,required=True)
p.add_argument("--targeted",type=Path,required=True)
p.add_argument("--out",type=Path,required=True)
a=p.parse_args()
p1=json.loads(a.periodic.read_text())["result"]["models"]
p2=json.loads(a.targeted.read_text())["models"]
def evaluate(x,w,kind,idx):
    x=np.array(x);w=np.array(w);L=w.sum()
    rows=[]
    for i in np.flatnonzero(w==2):
        d=(x-x[i]+L/2)%L-L/2
        j=np.flatnonzero((abs(d)<=25)&(np.arange(len(x))!=i))
        xc=complex_fit(d[j],w[j]);xh=realfit(d[j],w[j])
        assert xh+1e-10>=xc
        rec={"i":int(i),"complex":float(xc),"hermitian":float(xh)}
        if kind=="full14":
            rr=sdpfit(d[j],w[j]);rec["psd"]=rr["objective"];rec["status"]=rr["status"];rec["min_eig"]=rr["min_eig"]
        rows.append(rec)
    out={"kind":kind,"idx":idx,"count":len(rows),"rows":rows}
    for k in ["complex","hermitian","psd"]:
        if all(k in r and r[k] is not None for r in rows):
            out[k]=float(sum(r[k] for r in rows)*2/L)
    print("PROFILE",kind,idx,"complex",out["complex"],"hermitian",out["hermitian"],"psd",out.get("psd"),flush=True)
    return out
out=[]
for i,m in enumerate(p1):out.append(evaluate(m["positions"],m["multiplicities"],"original10",i))
for i,m in enumerate(p2):
    for rr in m["restored"]:
        if rr["feasible"]:out.append(evaluate(rr["positions"],m["multiplicities"],"full14" if rr["full"] else "restored10",i))
a.out.write_text(json.dumps(out,indent=2))
for kind in ["original10","restored10","full14"]:
    z=[r for r in out if r["kind"]==kind]
    print("SUMMARY",kind,"profiles",len(z),"hermitian min",min(r["hermitian"] for r in z),"complex min",min(r["complex"] for r in z),"psd min",min((r["psd"] for r in z if "psd" in r),default=None))
