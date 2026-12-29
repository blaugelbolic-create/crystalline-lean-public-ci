"""Search an affine lower envelope for the ridge at adjacent double sites.
The envelope from a grid alone is not a continuous proof."""
import numpy as np
from scipy.optimize import linprog
from scan import B,mat
from moment_budget import C as budget
from pathlib import Path
import json
d=.14156
lams=np.array([1e-10,3e-10,1e-9,3e-9,1e-8,3e-8,1e-7,3e-7,1e-6,3e-6,1e-5,3e-5,1e-4])
xx=np.linspace(0,20,4001)
vals=np.empty((len(xx),len(lams)))
for i,x in enumerate(xx):
    C=mat(x);CB=np.sqrt(2)*C@B
    b=np.sqrt(2)*np.concatenate([C[:,0].real,C[:,0].imag])
    M=np.concatenate([CB.real,CB.imag],axis=0)
    U,S,V=np.linalg.svd(M,full_matrices=False)
    y=U.T@b
    base=max(0.,float(b@b-y@y))
    # total penalty lambda, half allocated per direction.
    vals[i]=base+(y*y)@((lams[None,:]/2)/(S[:,None]**2+lams[None,:]/2))
out=[]
for k,lam in enumerate(lams):
    # Positive descending affine bound; enforce at x=20 <=0,
    # then all x>=20 covered by nonnegativity.
    matA=np.stack([np.ones(len(xx)),-xx],axis=1)
    lp=linprog([-4*d,4],A_ub=np.vstack([matA,[1,-20]]),b_ub=np.concatenate([vals[:,k],[0]]),bounds=[(0,None),(0,None)],method="highs")
    A,Bb=lp.x
    net=4*d*A-4*Bb-lam*float(budget)
    out.append({"lambda":lam,"A":A,"B":Bb,"gross":4*d*A-4*Bb,"net":net,"zero":A/Bb if Bb else None})
    print("AFFINE",out[-1],flush=True)
Path("packing_search.json").write_text(json.dumps(out,indent=2))
