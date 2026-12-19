"""Finite models only. Python 3 and NumPy. All array operations use small integers."""
import numpy as np
from itertools import product
def mats(p,n,m):
    return np.array(list(product(range(p),repeat=n*m)),dtype=np.int64).reshape(-1,n,m)
def rank(a,p):
    x=a.copy()%p
    h=0
    for j in range(x.shape[1]):
        piv=next((i for i in range(h,len(x)) if x[i,j]),None)
        if piv is None:continue
        x[[piv,h]]=x[[h,piv]]
        x[h]=x[h]*pow(int(x[h,j]),-1,p)%p
        for i in range(h+1,len(x)):x[i]=(x[i]-x[i,j]*x[h])%p
        h+=1
    return h
cases=translations=0
for p,r,n,m,a in [(2,2,2,2,2),(3,2,2,2,1),(3,1,2,2,2),(5,1,2,1,1)]:
    # First-order perturbations X0+pZ of the canonical glued point,
    # stored as r-column matrices. Eliminate Y using the first r small rows.
    E=np.eye(n,r,dtype=int); J=np.eye(m,r,dtype=int)
    Z=mats(p,n+m,r)
    T=-Z[:,n:n+r]
    Y=np.eye(r,dtype=int)+p*T
    XM=J+p*Z[:,n:]
    XN=E+p*Z[:,:n]
    ok=((XM@Y-J)%(p*p)==0).all(axis=(1,2))
    As=mats(p,a,n)
    for s in As:
        h=rank(s,p)
        mask=ok & ((s@(XN@Y-E)%(p*p)==0).all(axis=(1,2)))
        assert np.array_equal(mask,ok & ((s@(Z[:,:n]+E@T))%p==0).all(axis=(1,2)))
        assert int(mask.sum())==p**(r*(r+n-h))
        cases+=1
    Ks=[k for k in mats(p,r,r) if rank(k,p)==r]
    if p==2:
        Ks=[k+p*v for k in Ks for v in mats(p,r,r)]
    for k in Ks:
        K=np.eye(n,dtype=int); K[:r,:r]=k
        for s in As:
            assert rank(s@K,p)==rank(s,p)
            translations+=1
print('gluing fibers',cases,'rank preservation',translations)
# A nonabelian permutation orbit with weights depending on rank, not on orbit point.
Gs=[g for g in mats(3,2,2) if rank(g,3)==2]
ss=mats(3,2,2)
idx={tuple(s.flat):i for i,s in enumerate(ss)}
P=[np.array([idx[tuple((s@g%3).flat)] for s in ss]) for g in Gs]
rng=np.random.default_rng(20261219)
W=rng.integers(-2,3,(81,81),dtype=np.int64)
A=sum(W[np.ix_(p,p)] for p in P)
A=A*np.array([3**rank(s,3) for s in ss])
B=A@A.T
assert all(np.array_equal(B[np.ix_(p,p)],B) for p in P)
z=np.array([idx[tuple((-s%3).flat)] for s in ss])
j=idx[(1,0,0,0)]
for scale in (0,2):
    C=A.copy(); C[:,j]*=scale
    H=C@C.T
    assert np.any(H[np.ix_(z,z)]!=H)
print('48 group symmetries; deletion and unequal weight break sign symmetry')
# Check the direction of reindexing in the paired expression with order-three
# permutations and independent unit phases, using Gaussian integer arithmetic.
ph=np.array([1,1j,-1,-1j])
f=np.array([1+2j,3+1j,5-2j])
z=np.array([2-1j,4+3j,2+1j])
perm=np.array([1,2,0])
fail=0
for b in product(ph,repeat=3):
    beta=np.array(b)
    for alpha in ph:
        fk=np.empty_like(f)
        fk[perm]=alpha*f
        target=np.sum(beta.conj()*fk.conj()*z)
        for t in (perm,perm[perm]):
            v=beta[t].conj()/(beta.conj()*alpha)*z[t]
            val=np.sum(beta.conj()*f.conj()*v)
            if t is perm: assert val==target
            else: fail+=int(val!=target)
assert fail>0
print('256 phase checks; inverse-index negative control failures',fail)
# Check the actual fiber transport, including non-scalar D and all
# first-order perturbations. Use GL_2 over F2 at the big coordinate.
p,r,n,m=2,1,2,2
Z=mats(p,n+m,r)
T=-Z[:,n:n+r]
E=np.eye(n,r,dtype=int)
J=np.eye(m,r,dtype=int)
small=((Z[:,n:]+J@T)%p==0).all(axis=(1,2))
def accept(s,x):
    return small & ((s@(x+E@T))%p==0).all(axis=(1,2))
K=[d for d in mats(p,n,n) if rank(d,p)==n]
num=0
for d in K:
    inv=next(e for e in K if np.array_equal(d@e%p,np.eye(n,dtype=int)))
    x=Z[:,:n]
    moved=(inv@(x+E@T)-E@T)%p
    assert np.array_equal((d@(moved+E@T)-E@T)%p,x)
    for s in mats(p,2,2):
        assert np.array_equal(accept(s,x),accept(s@d,moved))
        num+=len(Z)
print(num,'first-order transport comparisons')
