"""Reduced numerical controls only. Requires numpy and scipy."""
import numpy as np
from scipy.integrate import quad
from scipy.special import betaln
from itertools import product
if not __debug__:raise RuntimeError("Enable assertions")
rng=np.random.default_rng(31220)
def z(n,m):return rng.normal(size=(n,m))+1j*rng.normal(size=(n,m))
def star(x):return x.conj().T
def ck(x,y):np.testing.assert_allclose(x,y,atol=2e-9,rtol=2e-9)
def minors(u,b):
    v=1.
    for t in range(min(0,min(u))+1,max(0,max(u))+1):
        ids=np.where(u>=t)[0]
        v*=np.linalg.det(b[np.ix_(ids,ids)])/(np.linalg.det(b) if t<=0 else 1)
    return v
for _ in range(50):
    u=np.array([-5,-7,4,3])+rng.integers(-2,3,size=4)
    c=np.array([1,1,0,0])*2*sum(abs(u))
    b=np.eye(4)
    t=rng.uniform(-.6,.6)
    b[np.ix_([0,2],[0,2])]=[[np.cosh(t),np.sinh(t)],[np.sinh(t),np.cosh(t)]]
    ck(minors(u+c,b)/minors(c,b),np.cosh(t)**(u[0]-u[2]))
a=np.array([100,115,143,-637,637,-143,-115,-100])/100
def ac(x):
    return sum(np.dot(a[:8-i],a[i:])*max(0,1-abs(abs(x)-i)) for i in range(8))
def smooth(x,k):
    def f(t):
        return np.exp(-k*np.log(np.cosh(t/k**.5))-betaln(.5,k/2))/k**.5*ac(x-t/k**.5)
    pts=[(x-i)*k**.5 for i in range(-8,9) if abs((x-i)*k**.5)<30]
    return quad(f,-30,30,points=pts,epsabs=1e-10)[0]
for k in [10,100,10000]:
    e=max(abs(smooth(x,k)-ac(x)) for x in [0,.5,1,2.1,3,7.9])
    assert e<=sum(abs(np.diff(np.r_[0,a,0])))**2*3/k**.5
    print(k,e)
assert smooth(0,100)>0>smooth(1,100)
for _ in range(25):
    a0=z(6,9)
    B=a0@star(a0)
    y=z(6,4)
    y/=np.linalg.norm(y,axis=0)
    D=star(a0)@np.linalg.solve(B,y)
    ck(a0@D,y)
    t=rng.normal(size=4)
    K=np.cosh(t[:,None]-t[None,:])**(-8)
    spec=np.linalg.eigvalsh(K*(star(y)@y))
    assert min(spec)>-1e-10
    F=z(6,1)
    ck(K*((star(F)@F).item())/np.linalg.norm(F)**2,K)
print("50 minor ratios and 25 table/Gram trials passed")

