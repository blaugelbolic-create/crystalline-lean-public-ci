"""Falsification of rational candidate over the entire 2D mixed-gap rectangle."""
import numpy as np,sys,json,argparse
from pathlib import Path
from scipy.optimize import differential_evolution,minimize
sys.path.insert(0,str(Path(__file__).parent.parent/"v029_moment_binding"))
from scan import B,mat
p=argparse.ArgumentParser();p.add_argument("--l",type=int,required=True);p.add_argument("--c",type=int,required=True);p.add_argument("--r",type=int,required=True);p.add_argument("--out",type=Path,required=True);a=p.parse_args()
A=[.00480,.01527];P={(1,1):0.,(1,2):-.003557,(2,1):.003557,(2,2):0.};beta=.004138;ga=[.002837,.000487];alpha=np.array([.75,.99]);lam=3e-6
def reg(ts,ws,pen):
    G=np.zeros((68,68));q=np.zeros(68);data=[]
    for t,w in zip(ts,ws):
        C=mat(t);CB=C@B;b=np.r_[C[:,0].real,C[:,0].imag];M=np.r_[CB.real,CB.imag]
        G+=w*M.T@M;q+=w*M.T@b;data.append((M,b,w))
    x=np.linalg.solve(G+pen*np.eye(68),-q)
    return 2*(sum(w*np.linalg.norm(b+M@x)**2 for M,b,w in data)+pen*x@x)
def fun(pair):
    g,h=pair;l,c,r=a.l,a.c,a.r
    e=0.
    if c==2:e+=reg([-g,h],[.5*l,.5*r],lam/2)
    if l==2:e+=reg([g,g+h],[.5*c,r],lam/4)
    if r==2:e+=reg([-h,-g-h],[.5*c,l],lam/4)
    kv=l*c*np.sinc(alpha*g)**2+c*r*np.sinc(alpha*h)**2+2*l*r*np.sinc(alpha*(g+h))**2
    return e+beta*(g+h)/2+np.array(ga)@kv-A[c-1]-P[l,c]+P[c,r]
candidates=[]
for seed in range(6):
    opt=differential_evolution(fun,[(0,12),(0,12)],seed=20261230+seed,popsize=18,maxiter=65,tol=1e-9,polish=True)
    candidates.append((float(opt.fun),opt.x.tolist()))
# Include local searches seeded by a systematic small square, where all minima appear.
for x in np.linspace(0,3,7):
    for y in np.linspace(0,3,7):
        o=minimize(fun,[x,y],method="L-BFGS-B",bounds=[(0,12),(0,12)],options={"ftol":1e-13,"gtol":1e-8,"maxiter":100})
        candidates.append((float(o.fun),o.x.tolist()))
best=min(candidates)
print("ADVERSARY",a.l,a.c,a.r,"MIN",best,"starts",len(candidates),flush=True)
a.out.write_text(json.dumps({"pattern":[a.l,a.c,a.r],"min":best,"candidates":candidates},indent=2))
