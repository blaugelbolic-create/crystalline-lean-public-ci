"""Shared-center compatibility gap. Numeric diagnostic, not continuous certificate."""
import argparse,json,math
from itertools import product
from functools import lru_cache
from pathlib import Path
import numpy as np
from mix_core import numeric_mat,LAMBDA
LAM=float(LAMBDA)
@lru_cache(maxsize=256)
def mat(t):
    b,M,_,_=numeric_mat(t)
    return b,M
@lru_cache(maxsize=4096)
def part(t1,t2,w1,w2,pen):
    parts=[(w1,*mat(t1)),(w2,*mat(t2))]
    H=np.eye(68)*pen;q=np.zeros(68)
    for w,b,M in parts:H+=w*(M.T@M);q+=w*(M.T@b)
    p=np.linalg.solve(H,-q)
    value=sum(w*np.sum((b+M@p)**2) for w,b,M in parts)+pen*(p@p)
    return H,q,p,value,parts
def evaluate(g2,g,h,h2,L,l,r,R):
    # The same central coefficient vector occurs in all three terms.
    trio=[part(-g,h,l/2,r/2,LAM/2),part(-g,-g-g2,l/2,L,LAM/4),part(h,h+h2,r/2,R,LAM/4)]
    H=sum(x[0] for x in trio);q=sum(x[1] for x in trio)
    p=np.linalg.solve(H,-q)
    Jsep=sum(x[3] for x in trio)
    J=sum(w*np.sum((b+M@p)**2) for x in trio for w,b,M in x[4])+LAM*(p@p)
    excess=sum((p-x[2])@x[0]@(p-x[2]) for x in trio)
    assert abs(J-Jsep-excess)<2e-8*(1+J), (J,Jsep,excess)
    # Universal elementary lower bound from only the ridge curvature, for any two pieces.
    ridge=max((u*v/(u+v))*np.sum((trio[i][2]-trio[j][2])**2) for i,j,u,v in [(0,1,LAM/2,LAM/4),(0,2,LAM/2,LAM/4),(1,2,LAM/4,LAM/4)])
    assert excess+1e-10>=ridge
    return 2*Jsep,2*J,2*excess,2*ridge
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--left',required=True);p.add_argument('--out',type=Path,required=True);args=p.parse_args()
    L,l=map(int,args.left)
    G=[.25,.5,1.,1.5,2.,3.,4.,6.]
    rows=[];best=[]
    for r,R in product((1,2),repeat=2):
        partrows=[]
        for g2,g,h,h2 in product(G,repeat=4):
            sep,joint,extra,ridge=evaluate(g2,g,h,h2,L,l,r,R)
            partrows.append([sep,joint,extra,ridge,g2,g,h,h2])
        arr=np.array(partrows)
        a=arr[:,2];rr=arr[:,3]
        # Near low separate objectives, where the packing inequality is most vulnerable.
        ind=np.argsort(arr[:,0])[:128]
        summary={"labels":[L,l,2,r,R],"n":len(arr),"gap_quantiles":np.quantile(a,[0,.01,.1,.5,.9,.99,1]).tolist(),
                 "ridge_quantiles":np.quantile(rr,[0,.1,.5,.9,1]).tolist(),
                 "near_low_gap_quantiles":np.quantile(a[ind],[0,.1,.5,.9,1]).tolist(),
                 "min_record":arr[np.argmin(a)].tolist(),"max_record":arr[np.argmax(a)].tolist()}
        rows.append(summary);print("GLUE",json.dumps(summary),flush=True)
    args.out.write_text(json.dumps(rows,indent=2))
    print("GLUE DIAGNOSTIC PASS",sum(x["n"] for x in rows),"not universal lower bound",flush=True)
