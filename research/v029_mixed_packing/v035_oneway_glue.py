"""V035 one-direction joint-center correction plus already-paid triple slack.
This is a numerical candidate search, not continuous certification."""
import argparse,json,math
from pathlib import Path
from itertools import product
from functools import lru_cache
import numpy as np
from scipy.optimize import minimize
from v034_gluing_gap import part,LAM
from mix_core import GAM,BETA,Pot
G=[0.,.125,.25,.5,.75,1.,1.25,1.5,2.,2.5,3.,4.,5.,6.,8.,10.,12.,16.,20.,24.,28.,32.]
def margin(g,h,l,r):
    sym=part(-g,h,l/2,r/2,LAM/2)
    E=2*sym[3]
    if l==2:E+=2*part(g,g+h,1.,r,LAM/4)[3]
    if r==2:E+=2*part(-h,-g-h,1.,l,LAM/4)[3]
    P=sum(float(w)*(2*l*np.sinc(float(a)*g)**2+2*r*np.sinc(float(a)*h)**2+2*l*r*np.sinc(float(a)*(g+h))**2) for a,w in GAM)
    return sym,E+float(BETA)*(g+h)/2+P-(.01522+float(Pot[l,2]-Pot[2,r]))
def corrected(x,l,r,R):
    g,h,k=map(float,x)
    sym,slack=margin(g,h,l,r)
    right=part(h,h+k,r/2,R,LAM/4)
    H=sym[0]+right[0];q=sym[1]+right[1];p=np.linalg.solve(H,-q)
    D=(p-sym[2])@sym[0]@(p-sym[2])+(p-right[2])@right[0]@(p-right[2])
    return slack+2*D
def bound(c,xi,C=31):
    # q=d-s; a2 is increased by c, length price by 3xi.
    a1=.00478474;a2=.01525636+c;a=a2-a1;Gamma=.003324
    K=.002837*(1/.75+.75/3-2)+.000487*(1/.99+.99/3-2)
    D=1-a2+2*(a+Gamma)
    return (2*(.8576315237892-.00416411-3*xi-K-3e-6*C)-(1-a2))/D
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--out',type=Path,required=True);args=p.parse_args()
    rows={}
    for l,r,R in product((1,2),repeat=3):
        data=[]
        for g,h,k in product(G,repeat=3):
            data.append([g,h,k,corrected((g,h,k),l,r,R)])
        arr=np.array(data);rows[(l,r,R)]=arr
        j=np.argmin(arr[:,3]);print("GRID",l,r,R,len(arr),"min",arr[j].tolist(),flush=True)
    ct=[]
    for xi in np.geomspace(1e-7,1e-3,161):
        c=min(float(np.min(arr[:,3]+xi*np.sum(arr[:,:3],axis=1))) for arr in rows.values())
        ct.append((bound(c,xi),c,xi))
    opt=max(ct);print("GRID OPTIMUM",opt,flush=True)
    # Continuous local adversary at each pattern, from low-grid points and seeded random starts.
    rng=np.random.default_rng(20261230);results=[]
    for score,c,xi in sorted(ct,reverse=True)[:3]:
        best=1e9;bestrec=None
        for (l,r,R),arr in rows.items():
            f=lambda x:corrected(x,l,r,R)+xi*sum(x)
            n=16;ix=np.argsort(arr[:,3]+xi*np.sum(arr[:,:3],axis=1))[:n]
            starts=[arr[j,:3] for j in ix]+[rng.uniform(0,min(40,c/xi),3) for _ in range(12)]
            lim=min(100,max(32,c/xi))
            for x in starts:
                z=minimize(f,x,bounds=[(0,lim)]*3,method='L-BFGS-B',options={'maxiter':250,'ftol':1e-11,'gtol':1e-8})
                if z.fun<best:best=float(z.fun);bestrec=[l,r,R,*map(float,z.x)]
        rec={"grid":score,"xi":xi,"grid_c":c,"continuous_c":best,"bestrec":bestrec,"continuous_s":bound(best,xi)}
        results.append(rec);print("ADVERSARY",json.dumps(rec),flush=True)
    args.out.write_text(json.dumps({"grid_shapes":8,"grid_points":8*len(G)**3,"grid_optimum":opt,"continuous":results},indent=2))
