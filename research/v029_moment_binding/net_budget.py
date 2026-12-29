"""Compute relaxed ridge bound net of the actual all-zero moment budget.
Counterfactual positions only; not a theorem about their density or actual gaps."""
import argparse,json
from pathlib import Path
import numpy as np
from scan import B,mat,realfit
from moment_budget import C as budget
p=argparse.ArgumentParser();p.add_argument("--targeted",type=Path,required=True);p.add_argument("--out",type=Path,required=True);a=p.parse_args()
data=json.loads(a.targeted.read_text())["models"]
lams=np.array([1e-8,3e-8,1e-7,3e-7,1e-6,3e-6,1e-5,3e-5,1e-4])
out=[]
for i,model in enumerate(data):
    w=np.array(model["multiplicities"]);L=w.sum()
    for restored in model["restored"]:
        if not restored["feasible"]:continue
        x=np.array(restored["positions"]);v=np.zeros(len(lams));maxp=0
        for j in np.flatnonzero(w==2):
            gaps=(x-x[j]+L/2)%L-L/2
            ix=np.flatnonzero((abs(gaps)<=25)&(np.arange(len(x))!=j))
            _,_,M,b=realfit(gaps[ix],w[ix],True)
            H=M.T@M;q=M.T@b
            for k,lam in enumerate(lams):
                u=np.linalg.solve(H+lam*np.eye(68),-q)
                v[k]+=2/L*(np.linalg.norm(b+M@u)**2+lam*(u@u))
        net=v-lams*float(budget)
        out.append({"i":i,"full":restored["full"],"gross":v.tolist(),"net":net.tolist(),"max_net":float(net.max()),"lambda":float(lams[net.argmax()])})
        print("RIDGE",i,"full",restored["full"],"net",net.tolist(),"best",float(net.max()),flush=True)
a.out.write_text(json.dumps({"lambdas":lams.tolist(),"budget":float(budget),"profiles":out},indent=2))
