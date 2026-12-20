"""Run with Python 3 and numpy. Synthetic controls, not automorphic input."""
import numpy as np
from numpy.linalg import eigh, slogdet, inv, norm
if not __debug__: raise RuntimeError("Enable assertions")
rng=np.random.default_rng(20261220)
def adj(x): return x.conj().T
def mat(n): return (rng.normal(size=(n,n))+1j*rng.normal(size=(n,n)))/np.sqrt(n)
def pos(n):
    z=mat(n)
    return np.eye(n)+adj(z)@z
def fun(x,f):
    w,v=eigh(x)
    return (v*f(w))@adj(v)
def ld(x): return slogdet(x)[1]
g,w=np.polynomial.legendre.leggauss(48)
grid=list(zip((g+1)/2,w/2))
def energy(x):
    i=np.eye(len(x))
    return 2*sum(a*(ld((1-s)*i+s*x)-s*ld(x))/(s*(1-s)) for s,a in grid)
def logint(x):
    i=np.eye(len(x))
    return sum(a*(x-i)@inv(i+s*(x-i)) for s,a in grid)
def ck(x,y): np.testing.assert_allclose(x,y,atol=2e-10,rtol=2e-10)
for k in range(50):
    n=5
    i=np.eye(n)
    b=pos(n)
    h=[pos(n) for _ in range(3)]
    p=fun(h[0],lambda u:u**(-.5))
    x=[p@z@p for z in h]
    l=[fun(z,np.log) for z in x]
    for j in (1,2):
        ck(energy(x[j]),norm(l[j])**2)
        gap=ld((i+x[j])/2)-ld(x[j])/2
        assert norm(l[j])**2 <= 4*np.arccosh(np.exp(gap))**2+1e-10
        assert (ld(x[j])/n)**2 <= 4*np.arccosh(np.exp(gap/n))**2+1e-10
        ck(logint(x[j]),l[j])
        c=fun(b,np.sqrt)
        aligned=[c@inv(z)@c for z in h]
        q=fun(aligned[0],lambda u:u**(-.5))
        ck(energy(q@aligned[j]@q),energy(x[j]))
    assert norm(x[1]@x[2]-x[2]@x[1])>1e-6
    m=i+.31*(x[1]-i)
    r=i+.73*(x[2]-i)
    z=.11
    ck(ld(np.block([[m,z*i],[z*i,r]])),ld(m)+ld(r-z*z*inv(m)))
    def curvature(z):
        return ld(np.block([[m,z*i],[z*i,r]]))
    step=.001
    est=(curvature(2*step)-16*curvature(step)+15*curvature(0))/(12*step**2)
    assert abs(est-np.trace(inv(m)@inv(r)))<2e-8
    a=logint(x[1])-1.7*logint(x[2])
    ck(norm(a)**2,norm(l[1]-1.7*l[2])**2)
    u=np.linalg.qr(mat(n))[0]
    ck(np.trace(adj(u)@l[1]@u@adj(u)@l[2]@u),np.trace(l[1]@l[2]))
    means=np.array([np.trace(v).real/n for v in l])
    ck(norm(a)**2/n,(means[1]-1.7*means[2])**2+norm(a-i*np.trace(a)/n)**2/n)
x=np.diag([4.,.25])
ck(ld(x),0)
ck(energy(x),2*np.log(4)**2)
print("50 noncommuting triples passed, determinant-one hidden energy",energy(x))

