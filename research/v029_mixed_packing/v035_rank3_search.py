"""V035 rank-three localizer recovery: one-dimensional search with no pair reuse.
Numerical candidates only; exact continuous verification follows separately."""
import numpy as np,json
from functools import lru_cache
from scipy.optimize import minimize_scalar
from pathlib import Path
from mix_core import numeric_mat,GAM
AL=np.array([float(a) for a,g in GAM]);GA=np.array([float(g) for a,g in GAM])
@lru_cache(maxsize=16384)
def matrix(t):
    b,M,_,_=numeric_mat(float(t))
    return b,M,M.T@M,M.T@b
def ridge(t,w,mu):
    b,M,H,q=matrix(float(t));p=np.linalg.solve(w*H+mu*np.eye(len(q)),-w*q)
    return 2*(w*np.linalg.norm(b+M@p)**2+mu*np.linalg.norm(p)**2)
def funcs(t,mu):
    base=2*sum(GA*np.sinc(AL*t)**2)
    return np.array([base,2*base+ridge(t,1,mu),4*base+2*ridge(t,2,mu)])
def s_bound(c,y,b,mu,C=30.4247):
    a1=.00478474+c-.0000339
    a2=.01525636+c-.0000339+2*(y-.00000025)
    beta=.00416411+3*(b-.00000854)
    a=a2-a1;G=.003324;K=.002837*(1/.75+.75/3-2)+.000487*(1/.99+.99/3-2)
    return (2*(.8576315237892-beta-K-(3e-6+2*mu)*C)-(1-a2))/(1-a2+2*(a+G))
if __name__=='__main__':
    tt=np.linspace(0,40,4001)
    results=[]
    for mu in [1e-9,3e-9,1e-8,3e-8,1e-7,3e-7,1e-6]:
        v=np.stack([funcs(float(t),mu) for t in tt]);best=None
        for b in np.geomspace(1e-8,1e-3,161):
            cc=np.min(v+b*tt[:,None],axis=0);c=float(cc[0]);y=float(min(cc[1]-c,(cc[2]-c)/2))
            score=s_bound(c,y,b,mu)
            if best is None or score>best[0]:best=(score,c,y,float(b),float(mu))
        print("RANK3 GRID",best,flush=True);results.append(best)
    refined=[]
    # Falsify best five grid settings continuously at all low competing minima.
    for score,c,y,b,mu in sorted(results,reverse=True)[:5]:
        upper=max(40,(c+2*y)/b)
        x=np.linspace(0,min(upper,80),max(4001,int(upper*100)+1))
        v=np.stack([funcs(float(t),mu)+b*t for t in x]);cc=[];where=[]
        for j in range(3):
            idx=np.argsort(v[:,j])[:35];best=(float(v[idx[0],j]),float(x[idx[0]]))
            for i in idx:
                lo=x[max(0,i-1)];hi=x[min(len(x)-1,i+1)]
                if hi>lo:
                    z=minimize_scalar(lambda t:float(funcs(t,mu)[j]+b*t),bounds=(lo,hi),method='bounded',options={'xatol':1e-12})
                    if z.fun<best[0]:best=(float(z.fun),float(z.x))
            cc.append(best[0]);where.append(best[1])
        c=cc[0];y=min(cc[1]-c,(cc[2]-c)/2)
        rec=dict(s=s_bound(c,y,b,mu),c=c,y=y,b=b,mu=mu,minimizers=where,components=cc)
        print("RANK3 ADVERSARY",json.dumps(rec),flush=True);refined.append(rec)
    Path("result.json").write_text(json.dumps({"grid":results,"adversary":refined},indent=2))
