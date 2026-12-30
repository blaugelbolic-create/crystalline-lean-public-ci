"""V035 2D asymmetric joint localizer: discard one remote neighbor rather than split a shared coefficient.
Grid LP and continuous falsification only; no uniform proof claim."""
from itertools import product
from functools import lru_cache
import numpy as np
from scipy.optimize import linprog,minimize
from pathlib import Path
import json
from v034_gluing_gap import part,LAM
AL=[.25,.5,.75,.9,.95,.99]
pairs=[(1,2),(2,1),(2,2)] # P(1,1)=0 gauge
def energy(l,c,r,g,h):
    a=0.
    if c==2:a+=2*part(-g,h,l/2,r,LAM*3/4)[3]
    if r==2:a+=2*part(-h,-g-h,c/2,l,LAM/4)[3]
    return a
def coeffs(l,c,r,g,h):
    P=[l*c*np.sinc(al*g)**2+c*r*np.sinc(al*h)**2+2*l*r*np.sinc(al*(g+h))**2 for al in AL]
    pot=[int((l,c)==p)-int((c,r)==p) for p in pairs]
    return np.array([int(c==1),int(c==2),-(g+h)/2,*[-x for x in P],*pot])
# Variables a1,a2,beta, gam[6], P[3]. Tail correction unchanged only if pair gammas unchanged;
# here do NOT use V033 tail correction. Optimize base new certificate by itself.
def scalar(v,C=31):
    a1,a2,beta=v[:3];gamma=v[3:9];a=a2-a1;G=sum(gamma)
    K=sum(g*(1/alpha+alpha/3-2) for g,alpha in zip(gamma,AL))
    return (2*(.8576315237892-beta-K-3e-6*C)-(1-a2))/(1-a2+2*(a+G))
def fit(A,B,target):
    d=(1+target)/2;q=(1-target)/2;M=2-target
    obj=np.array([-d+q,-q,1.,*[1/al+al/3-M for al in AL],0.,0.,0.])
    # a2>=a1; beta and gamma nonnegative; beta*6 covers length-only outside [0,12]^2.
    extra=[];rhs=[]
    x=np.zeros(len(obj));x[0]=1;x[1]=-1;extra.append(x);rhs.append(0.)
    for l,c,r in product((1,2),repeat=3):
        v=np.zeros(len(obj));v[c-1]=1;v[2]=-6
        v[9:]=[int((l,c)==p)-int((c,r)==p) for p in pairs]
        extra.append(v);rhs.append(0.)
    return linprog(obj,A_ub=np.vstack([A,*extra]),b_ub=np.r_[B,rhs],bounds=[(0,.1),(0,.1),(0,.05)]+[(0,.05)]*6+[(-.05,.05)]*3,method='highs')
if __name__=='__main__':
    grid=np.linspace(0,12,81);A=[];B=[];coords=[]
    for l,c,r in product((1,2),repeat=3):
        for g,h in product(grid,repeat=2):
            A.append(coeffs(l,c,r,g,h));B.append(energy(l,c,r,g,h));coords.append((l,c,r,g,h))
        print("GRID",l,c,r,len(A),flush=True)
    A=np.array(A);B=np.array(B)
    v=fit(A,B,.716178).x
    print("FIT",v.tolist(),"GRID S",scalar(v),flush=True)
    rng=np.random.default_rng(20261230);hist=[]
    for step in range(3):
        best=1e9;loc=None;adds=[];vals=[]
        for l,c,r in product((1,2),repeat=3):
            def f(x):return energy(l,c,r,*x)-coeffs(l,c,r,*x)@v
            mask=np.array([i for i,x in enumerate(coords) if x[:3]==(l,c,r)])
            ranks=mask[np.argsort(B[mask]-A[mask]@v)[:10]]
            starts=[np.array(coords[j][3:]) for j in ranks]+[rng.uniform(0,12,2) for _ in range(6)]
            for p in starts:
                z=minimize(f,p,bounds=[(0,12)]*2,method='L-BFGS-B',options={'maxiter':100,'ftol':1e-14,'gtol':1e-9})
                if z.fun<best:best=float(z.fun);loc=[l,c,r,*map(float,z.x)]
                if z.fun<0:
                    adds.append(coeffs(l,c,r,*z.x));vals.append(energy(l,c,r,*z.x))
        hh=dict(iter=step,coeff=v.tolist(),s=scalar(v),min_margin=best,worst=loc,new_points=len(adds))
        print("CUT",json.dumps(hh),flush=True);hist.append(hh)
        if not adds:break
        A=np.vstack([A,*adds]);B=np.r_[B,vals];coords += [(-1,-1,-1,0.,0.)]*len(adds)
        v=fit(A,B,.716178).x
    Path("result.json").write_text(json.dumps(hist,indent=2))
