"""Use the common actual monomial second-moment budget as a ridge penalty.
The minimization is unconstrained on the real Hermitian coordinates: thus a relaxation."""
import numpy as np, json
from pathlib import Path
from scan import B,mat,realfit
from scipy.linalg import lstsq
LAMS=[1e-6,1e-5,1e-4,3e-4,1e-3,3e-3,.01,.03,.1]
def ridge(xs,w):
    C,p,M,b=realfit(xs,w,True)
    H=M.T@M;q=M.T@b
    vals=[]
    for lam in LAMS:
        u=np.linalg.solve(H+lam*np.eye(H.shape[0]),-q)
        v=float(np.linalg.norm(b+M@u)**2+lam*(u@u))
        vals.append(v)
    return vals
out={}
for x in [.01,.1,.25,.5,.75,1,1.25,1.5,2,2.5,3,4,5,7,10,14,20]:
    out["one:"+str(x)]=ridge([x],[1])
    out["symmetric:"+str(x)]=ridge([-x,x],[1,1])
    out["neighbors4:"+str(x)]=ridge([-2*x,-x,x,2*x],[1]*4)
for k,v in out.items():print(k,*[f"{i:.8g}" for i in v])
Path("ridge_table.json").write_text(json.dumps({"lambdas":LAMS,"profiles":out},indent=2))
