"""Use genuinely shared detector-projected covariance, not a scalar moment fee."""
import sys,json,argparse
from pathlib import Path
from fractions import Fraction as Q
import numpy as np
sys.path.insert(0,str(Path(__file__).parent.parent/"v029_moment_binding"))
from scan import B,mat
p=argparse.ArgumentParser();p.add_argument("--left",type=int,required=True);p.add_argument("--right",type=int,required=True);p.add_argument("--mode",required=True);p.add_argument("--projection",type=Path,required=True);p.add_argument("--out",type=Path,required=True);a=p.parse_args()
r=json.loads(a.projection.read_text())
S=np.array([[float(Q(x)) for x in row] for row in r["residual"]])
assert S.shape==(36,36)
# A real symmetric weight acting on complex linear factors has cost tr(W Re(G-Mtap)).
if a.mode=="diag":
    W=np.diag(1/np.diag(S)[:26])
elif a.mode=="full05":
    W=np.linalg.inv(S[:26,:26]+.05*np.eye(26))
elif a.mode=="full005":
    W=np.linalg.inv(S[:26,:26]+.005*np.eye(26))
else:raise ValueError(a.mode)
R=np.zeros((68,68));R[:52,:52]=np.kron(W,np.eye(2))
pairs=[(i,j) for i in range(4) for j in range(i,4)]
diag=1/np.diag(S)[26:]
for i in range(4):R[52+i,52+i]=diag[pairs.index((i,i))]
k=56
for i in range(4):
    for j in range(i+1,4):
        R[k,k]=R[k+1,k+1]=diag[pairs.index((i,j))];k+=2
cost=float(np.trace(W@S[:26,:26])+10)
# Round the cost UP for the exploratory comparison. Exact certificate later.
budget=int(np.ceil(cost+1e-8))
ev,U=np.linalg.eigh(R);assert ev.min()>0
Ri=(U/np.sqrt(ev))@U.T
lams=np.array([1e-10,3e-10,1e-9,3e-9,1e-8,3e-8,1e-7,3e-7,1e-6,3e-6,1e-5,3e-5])
xx=np.unique(np.r_[np.linspace(0,4,81),np.linspace(4,8,17),np.linspace(8,20,25)])
def gram(x,w):
    C=mat(x);CB=C@B;b=np.r_[C[:,0].real,C[:,0].imag];M=np.r_[CB.real,CB.imag]@Ri
    return w*(M.T@M),w*(M.T@b),w*float(b@b)
lg=[gram(-float(x),a.left) for x in xx];rg=[gram(float(x),a.right) for x in xx]
def ridge(H,q,b):
    e,V=np.linalg.eigh(H);e=np.maximum(e,0)
    return 2*np.maximum(b-((V.T@q)**2)@(1/(e[:,None]+lams[None,:])),0)
val=np.empty((len(xx),len(xx),len(lams)))
for i,(H,q,b) in enumerate(lg):
    for j,(J,r,c) in enumerate(rg):val[i,j]=ridge(H+J,q+r,b+c)
np.savez_compressed(a.out,xx=xx,lams=lams,values=val,one_l=np.array([ridge(*x) for x in lg]),one_r=np.array([ridge(*x) for x in rg]),left=a.left,right=a.right,budget=budget)
print("PASS",a.mode,a.left,a.right,"cost",cost,"budget",budget,"gram condition",float(ev.max()/ev.min()),flush=True)
