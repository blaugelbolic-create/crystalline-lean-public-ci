"""Use overlap conservation and pair correlation budgets in a global localizer LP."""
import argparse,json,sys
from pathlib import Path
import numpy as np
from itertools import product
from scipy.optimize import linprog
p=argparse.ArgumentParser();p.add_argument("--dir",type=Path,required=True);p.add_argument("--out",type=Path,required=True);p.add_argument("--budget",type=float);a=p.parse_args()
dat={}
for file in a.dir.glob("*.npz"):
    z=np.load(file);dat[int(z["left"]),int(z["right"])]=z
assert len(dat)==4
budget=a.budget if a.budget is not None else (float(next(iter(dat.values()))['budget']) if 'budget' in next(iter(dat.values())) else 41.)
assert all('budget' not in z or float(z['budget'])==budget for z in dat.values())
xx=next(iter(dat.values()))["xx"];lams=next(iter(dat.values()))["lams"]
alpha=np.array([.25,.5,.75,.9,.95,.99]);Pbud=1/alpha+alpha/3-(2-.71604)
# variables A1,A2, potential 11 fixed0, potentials 12,21,22, beta,gamma[6],z =>13.
scale=1e4
def pot(i,j):return {(1,1):None,(1,2):2,(2,1):3,(2,2):4}[i,j]
def row(l,c,r,g,h,left=True,right=True):
    # vectorized array g,h
    g,h=np.broadcast_arrays(g,h);out=np.zeros((g.size,13))
    out[:,c-1]=1
    w1,w2=pot(l,c),pot(c,r)
    if w1 is not None:out[:,w1]+=1
    if w2 is not None:out[:,w2]-=1
    out[:,5]=-(g.ravel()+h.ravel())/2
    v=np.zeros((g.size,6))
    if left:v+=l*c*np.sinc(g.ravel()[:,None]*alpha[None,:])**2
    if right:v+=c*r*np.sinc(h.ravel()[:,None]*alpha[None,:])**2
    if left and right:v+=2*l*r*np.sinc((g+h).ravel()[:,None]*alpha[None,:])**2
    out[:,6:12]=-v
    return out
gg,hh=np.meshgrid(xx,xx,indexing="ij")
parts=[];rhs=[]
for l,c,r in product([1,2],repeat=3):
    parts.extend([row(l,c,r,gg,hh),row(l,c,r,20.,xx,left=False),row(l,c,r,xx,20.,right=False),row(l,c,r,20.,20.,left=False,right=False)])
    z=dat[l,r]
    if c==2:
        rhs.extend([z["values"].reshape(-1,len(lams)),z["one_r"],z["one_l"],np.zeros((1,len(lams)))])
    else:
        rhs.extend([np.zeros((gg.size,len(lams))),np.zeros((len(xx),len(lams))),np.zeros((len(xx),len(lams))),np.zeros((1,len(lams)))])
for d,q in product([.8576315,.85802],[.1408,.1424]):
    v=np.zeros((1,13));v[0,:2]=-[d-q,q] if False else -np.array([d-q,q]);v[0,5]=1;v[0,6:12]=Pbud;v[0,12]=1
    parts.append(v);rhs.append(np.zeros((1,len(lams))))
A=np.vstack(parts);R=np.vstack(rhs)*scale
out=[]
for k,lam in enumerate(lams):
    c=np.zeros(13);c[-1]=-1
    lp=linprog(c,A_ub=A,b_ub=R[:,k],bounds=[(None,None)]*5+[(0,None)]*7+[(None,None)],method="highs")
    assert lp.success,lp.message
    v=lp.x/scale
    rec={"lambda":float(lam),"a":v[:2].tolist(),"potentials":v[2:5].tolist(),"beta":float(v[5]),"gamma":v[6:12].tolist(),"gross":float(v[-1]),"net":float(v[-1]-lam*budget),"max_scaled_violation":float(np.max(A@lp.x-R[:,k]))}
    print("TRIPLE",rec,flush=True);out.append(rec)
a.out.write_text(json.dumps({"budget":budget,"grid":len(xx),"constraints":len(A),"alpha":alpha.tolist(),"Pbud":Pbud.tolist(),"results":out},indent=2))
