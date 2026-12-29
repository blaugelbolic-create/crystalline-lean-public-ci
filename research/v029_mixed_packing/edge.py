"""Find a mixed-edge global packing inequality, retaining the actual moment budget.
All grid optimizations are diagnostic; continuous verification is a separate step."""
import sys,json
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
sys.path.insert(0,str(Path(__file__).parent.parent/"v029_moment_binding"))
from scan import B,mat
from moment_budget import C as budget
alpha=np.array([.25,.5,.75,.9,.95,.99])
Pbud=1/alpha+alpha/3-(2-.71604)
lams=np.array([1e-10,3e-10,1e-9,3e-9,1e-8,3e-8,1e-7,3e-7,1e-6,3e-6,1e-5,3e-5])
xx=np.unique(np.r_[np.linspace(0,5,2501),np.linspace(5,20,1501)])
vals=np.empty((2,len(xx),len(lams)))
for i,x in enumerate(xx):
    C=mat(x);CB=C@B;b=np.concatenate([C[:,0].real,C[:,0].imag]);M=np.concatenate([CB.real,CB.imag])
    U,S,V=np.linalg.svd(M,full_matrices=False)
    y=U.T@b;base=max(0.,float(b@b-y@y))
    for j,w in enumerate([1,2]):
        # Neighbor weight w; lambda/2 for each of the two incidences.
        vals[j,i]=w*(base+(y*y)@((lams[None,:]/2/w)/(S[:,None]**2+lams[None,:]/2/w)))
# x=[aSS,aSD,aDD,beta,gamma[6],z], all scaled by 1e4
scale=1e4
types=[(1,1),(1,2),(2,2)]
constraints=[]
for k,(m,n) in enumerate(types):
    A=np.zeros((len(xx),11))
    A[:,k]=1;A[:,3]=-xx
    A[:,4:10]=-2*m*n*np.sinc(xx[:,None]*alpha[None,:])**2
    T=np.zeros((1,11));T[0,k]=1;T[0,3]=-20
    constraints.extend([A,T])
# enforce z <= sum a_type*counts - beta - sum gamma*pair_budget
# nD/N in [0.1408,0.1424], total-site density in [0.8576315,0.85802]
# edge-DD fraction in [0,d2]; all not-exactly-double labels treated as weight >=1.
for d in [.8576315,.85802]:
    for q in [.1408,.1424]:
        for dd in [0,q]:
            ds=2*q-2*dd;ss=d-ds-dd
            v=np.zeros(11);v[:3]=-[ss,ds,dd] if False else -np.array([ss,ds,dd])
            v[3]=1;v[4:10]=Pbud;v[10]=1
            constraints.append(v[None,:])
Aub=np.vstack(constraints)
out=[]
for k,lam in enumerate(lams):
    rhs=np.r_[np.zeros(len(xx)),0,2*scale*vals[0,:,k],0,4*scale*vals[1,:,k],0,np.zeros(8)]
    c=np.zeros(11);c[-1]=-1
    r=linprog(c,A_ub=Aub,b_ub=rhs,bounds=[(None,None)]*3+[(0,None)]*7+[(None,None)],method="highs")
    assert r.success,r.message
    v=r.x/scale;gross=v[-1];net=gross-lam*41
    rec={"lambda":float(lam),"a":v[:3].tolist(),"beta":float(v[3]),"gamma":v[4:10].tolist(),"gross":float(gross),"net":float(net),"max_violation_scaled":float(max(Aub@r.x-rhs))}
    out.append(rec);print("EDGE",rec,flush=True)
Path("edge_results.json").write_text(json.dumps({"alpha":alpha.tolist(),"Pbud":Pbud.tolist(),"grid":len(xx),"results":out},indent=2))
