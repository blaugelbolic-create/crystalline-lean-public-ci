"""Shared-coefficient two-neighbor spectra on a nonuniform gap grid."""
import numpy as np,json,argparse,sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).parent.parent/"v029_moment_binding"))
from scan import B,mat
p=argparse.ArgumentParser();p.add_argument("--left",type=int,required=True);p.add_argument("--right",type=int,required=True);p.add_argument("--out",type=Path,required=True);a=p.parse_args()
lams=np.array([1e-10,3e-10,1e-9,3e-9,1e-8,3e-8,1e-7,3e-7,1e-6,3e-6,1e-5,3e-5])
xx=np.unique(np.r_[np.linspace(0,4,81),np.linspace(4,8,17),np.linspace(8,20,25)])
def gram(x,w):
    C=mat(x);CB=C@B;b=np.concatenate([C[:,0].real,C[:,0].imag]);M=np.concatenate([CB.real,CB.imag])
    return w*(M.T@M),w*(M.T@b),w*float(b@b)
lg=[gram(-float(x),a.left) for x in xx]
rg=[gram(float(x),a.right) for x in xx]
def ridge(H,q,b):
    e,V=np.linalg.eigh(H);e=np.maximum(e,0)
    # Solve with same shared coefficient vector at the two neighboring positions.
    return np.maximum(b-((V.T@q)**2)@(1/(e[:,None]+lams[None,:])),0)
val=np.empty((len(xx),len(xx),len(lams)))
for i,(H,q,b) in enumerate(lg):
    for j,(J,r,c) in enumerate(rg):val[i,j]=2*ridge(H+J,q+r,b+c)
    if i%20==0:print("ROW",a.left,a.right,i,flush=True)
one_l=np.array([2*ridge(*x) for x in lg]);one_r=np.array([2*ridge(*x) for x in rg])
np.savez_compressed(a.out,xx=xx,lams=lams,values=val,one_l=one_l,one_r=one_r,left=a.left,right=a.right)
print("PASS",a.left,a.right,"grid",len(xx),"pairs",len(xx)**2,"shape",val.shape,flush=True)
