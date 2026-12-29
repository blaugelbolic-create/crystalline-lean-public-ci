"""Shared same-direction first+second-neighbor ridge, with selectable overlap split."""
import numpy as np,argparse,sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).parent.parent/"v029_moment_binding"))
from scan import B,mat
p=argparse.ArgumentParser();p.add_argument("--near",type=int,required=True);p.add_argument("--far",type=int,required=True);p.add_argument("--out",type=Path,required=True);a=p.parse_args()
lams=np.array([1e-10,3e-10,1e-9,3e-9,1e-8,3e-8,1e-7,3e-7,1e-6,3e-6,1e-5,3e-5])
xx=np.unique(np.r_[np.linspace(0,4,81),np.linspace(4,8,17),np.linspace(8,20,25)])
splits=[.25,.5,.75] # symmetric fraction near; same-direction gets 1-split near + all far
def gram(x):
    C=mat(x);CB=C@B;b=np.r_[C[:,0].real,C[:,0].imag];M=np.r_[CB.real,CB.imag]
    return M.T@M,M.T@b,float(b@b)
cache={round(float(x),10):gram(float(x)) for x in np.unique(np.round(np.r_[xx,(xx[:,None]+xx[None,:]).ravel()],10))}
def gg(x):return cache[round(float(x),10)]
def ridge(H,q,b,pen):
    e,V=np.linalg.eigh(H);e=np.maximum(e,0)
    return 2*np.maximum(b-((V.T@q)**2)@(1/(e[:,None]+pen[None,:])),0)
val=np.empty((len(splits),len(xx),len(xx),len(lams)))
for k,s in enumerate(splits):
    pen=(1-s)*lams/2
    for i,g in enumerate(xx):
        H,q,b=gg(g)
        for j,h in enumerate(xx):
            J,r,c=gg(g+h)
            val[k,i,j]=ridge((1-s)*a.near*H+a.far*J,(1-s)*a.near*q+a.far*r,(1-s)*a.near*b+a.far*c,pen)
    print("SPLIT",a.near,a.far,s,flush=True)
np.savez_compressed(a.out,xx=xx,lams=lams,splits=splits,values=val,near=a.near,far=a.far)
print("PASS",a.near,a.far,"shape",val.shape,flush=True)
