"""Optimize symmetric and same-direction mixed neighborhoods jointly."""
import argparse,json
from pathlib import Path
import numpy as np
from itertools import product
from scipy.optimize import linprog
p=argparse.ArgumentParser();p.add_argument("--triple",type=Path,required=True);p.add_argument("--side",type=Path,required=True);p.add_argument("--out",type=Path,required=True);a=p.parse_args()
T={};O={}
for file in a.triple.glob("*.npz"):
    z=np.load(file);T[int(z["left"]),int(z["right"])]=z
for file in a.side.glob("*.npz"):
    z=np.load(file);O[int(z["near"]),int(z["far"])]=z
assert len(T)==len(O)==4
xx=next(iter(T.values()))["xx"];lams=next(iter(T.values()))["lams"];splits=next(iter(O.values()))["splits"]
for z in O.values():assert np.array_equal(z["xx"],xx) and np.array_equal(z["lams"],lams)
alpha=np.array([.25,.5,.75,.9,.95,.99]);Pbud=1/alpha+alpha/3-(2-.71604)
scale=1e4
def pot(i,j):return {(1,1):None,(1,2):2,(2,1):3,(2,2):4}[i,j]
def row(l,c,r,g,h,left=True,right=True):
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
parts=[]
for l,c,r in product([1,2],repeat=3):
    parts.extend([row(l,c,r,gg,hh),row(l,c,r,20.,0.,left=False,right=False)])
for d,q in product([.8576315,.85802],[.1408,.1424]):
    v=np.zeros((1,13));v[0,:2]=-np.array([d-q,q]);v[0,5]=1;v[0,6:12]=Pbud;v[0,12]=1;parts.append(v)
A=np.vstack(parts)
out=[]
for k,s in enumerate(splits):
    rhs=[]
    for l,c,r in product([1,2],repeat=3):
        v=np.zeros((len(xx),len(xx),len(lams)))
        if c==2:v+=s*T[l,r]["values"]
        if l==2:v+=O[c,r]["values"][k] # g then g+h
        if r==2:v+=O[c,l]["values"][k].transpose(1,0,2) # h then h+g
        rhs.extend([v.reshape(-1,len(lams)),np.zeros((1,len(lams)))])
    rhs.append(np.zeros((4,len(lams))))
    R=np.vstack(rhs)*scale
    for j,lam in enumerate(lams):
        c=np.zeros(13);c[-1]=-1
        lp=linprog(c,A_ub=A,b_ub=R[:,j],bounds=[(None,None)]*5+[(0,None)]*7+[(None,None)],method="highs")
        assert lp.success,lp.message
        v=lp.x/scale
        rec={"split":float(s),"lambda":float(lam),"a":v[:2].tolist(),"potentials":v[2:5].tolist(),"beta":float(v[5]),"gamma":v[6:12].tolist(),"gross":float(v[-1]),"net":float(v[-1]-lam*41)}
        print("COMBINE",rec,flush=True);out.append(rec)
a.out.write_text(json.dumps({"alpha":alpha.tolist(),"Pbud":Pbud.tolist(),"results":out},indent=2))
