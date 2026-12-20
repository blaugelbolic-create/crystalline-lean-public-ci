"""Finite controls for the exact comparison. Run with Python 3 and NumPy."""
import numpy as np
from itertools import product
from math import factorial
if not __debug__: raise RuntimeError("Enable assertions")
rng=np.random.default_rng(20261220)
def z(n,m):return rng.normal(size=(n,m))+1j*rng.normal(size=(n,m))
def star(x):return x.conj().T
def check(x,y):np.testing.assert_allclose(x,y,rtol=1e-9,atol=1e-9)
# Enumerate affine fibers over Z/q^2, N=2, b=r=a=1.
for q in (2,3,5):
    m=q*q
    v=np.array(list(product(range(m),repeat=3)))
    for i,j in product(range(m),repeat=2):
        k=int(bool(i%q or j%q))
        y=(v[:,2]%q==1)
        w=v[:,:2].copy()
        w[:,0]-=v[:,2]
        y &= (q*w%m==0).all(axis=1)&((i*w[:,0]+j*w[:,1])%m==0)
        assert y.sum()==q**(3-k)
        assert (v[y]%q==[1,0,1]).all()
# Enumerate Fourier matrix over Z/4, two by two labels.
s=np.array(list(product(range(4),repeat=4)))
k=np.where((s[:,0]*s[:,3]-s[:,1]*s[:,2])%2,2,(s%2).any(axis=1).astype(int))
F=1j**((s@s.T)%4)/16
P=star(F)@((k==2)[:,None]*F)
for r in (1,2,6):
    w=2.**(r*(k-2))
    K=star(F)@(w[:,None]*F)
    check(np.linalg.eigvalsh(K-P)[-1],2.**(-r))
    check(np.linalg.eigvalsh(np.eye(len(K))-K)[-1],1-2.**(-2*r))
    check(K[((s[:,None,:]-s[None,:,:])%2!=0).any(axis=2)],0)
# Complex ordered minors and non-diagonal metric.
for _ in range(40):
    X,Y=z(5,3),z(5,3)
    lhs=sum(np.linalg.det(X[list(t)]).conjugate()*np.linalg.det(Y[list(t)]) for t in product(range(5),repeat=3))
    check(lhs,factorial(3)*np.linalg.det(star(X)@Y))
    C=z(4,4)
    H=star(C)@C+np.eye(4)
    maps=[z(3,4) for j in range(5)]
    b=z(1,5)[0]
    A=np.hstack([c*M for c,M in zip(b,maps)])
    B=A@np.linalg.solve(np.kron(np.eye(5),H),star(A))
    check(B,sum(abs(c)**2*M@np.linalg.solve(H,star(M)) for c,M in zip(b,maps)))
    R=z(3,3)
    U=R+5*np.eye(3)
    t=2+3j
    G=np.linalg.solve(star(U),t*A)
    check(star(U)@G@np.linalg.solve(np.kron(np.eye(5),H),star(G))@U,abs(t)**2*B)
# 2-adic lower bound for odd rational primes (also valid for odd composites)
for s in range(3,18):
    for p in range(3,501,2):
        f=1
        while pow(p,f,2**s)!=1:f*=2
        assert f*(p+1)>=2**s
print("722 affine fibers, 256 Fourier coordinates, 40 complex Gram and minor trials, 3735 order checks passed")

