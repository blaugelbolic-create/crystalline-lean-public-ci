"""Controls for the comparison determinant, the scale sign and the eight-bin covariance."""
from fractions import Fraction as F
from itertools import product,combinations
from math import floor
import numpy as np
if not __debug__: raise RuntimeError('Assertions required')
rng=np.random.default_rng(20261220)
mx=0
for _ in range(10):
    def mat(n,m):return rng.normal(size=(n,m))+1j*rng.normal(size=(n,m))
    A=mat(4,7)
    def obs(g):
        U=mat(9,4)
        V=U@np.linalg.solve(U.conj().T@U,g*A)
        R=mat(9,7)
        V+=R-U@np.linalg.lstsq(U,R,rcond=None)[0]
        return U,V
    u0,v0=obs(1);u1,v1=obs(1+2j)
    for r in range(1,5):
        for I in combinations(range(4),r):
            def values(U,V):
                L=U[:,I]
                Q=np.linalg.qr(L)[0]
                M=Q.conj().T@V
                return np.linalg.slogdet(L.conj().T@L)[1],np.linalg.slogdet(M@M.conj().T)[1]
            a,b=values(u0,v0);c,d=values(u1,v1)
            mx=max(mx,abs((c+d-a-b)/r-np.log(5)))
assert mx<1e-10
print('150 mixed comparison tests, maximum numerical error',mx)
# Conservative finite checks of the inequality for the original floor.
for t in (1,3,7):
    f=480*t
    for logb in (5,9):
        m=6*f*logb**2//t+1
        for p in (13,17,31,53):
            upper=F(3*f*logb**2,p)-F(m*t,2*p)
            assert floor(upper)<0
            assert floor(F(3*f*logb**2*m,p)-F(m*t,2*p))>=0
print('24 strict sign tests, including failure of the sufficient bound with short-prime multiplier')
# Four arbitrary prime vectors and a common correction in an eight-bin Hilbert space.
a=[100,115,143,-637,637,-143,-115,-100]
V=[[int(n) for n in rng.integers(-20,21,size=8)] for _ in range(5)]
def filt(x):
    return [sum(a[k]*x[(i+k)%8] for k in range(8)) for i in range(8)]
V=list(map(filt,V))
def obs(e):return [V[0][i]+sum((1-u)*v[i] for u,v in zip(e,V[1:])) for i in range(8)]
def sq(v):return sum(x*x for x in v)
def gap(law):
    return F(sum(sq(obs(e)) for e in law),len(law))-sq(obs([0]*4))-sum(map(sq,V[1:]))
assert gap(list(product((-1,1),repeat=4)))==0
assert gap([(-1,)*4,(1,)*4])!=0
print('exact covariance identity passed, perfectly correlated control rejected')
# Check the Fourier response directly from complex exponentials (non-rigorous control).
x=np.linspace(.05,1,200001)
w=0
for r,b in zip([27,46,57,71,126,137,175,202,374,504],[27,59,84,63,94,34,442,112,136,1929]):
    z=1000*x/r
    h=np.expm1(1.63j*z)*sum(y/100*np.exp(1.63j*z*k) for k,y in enumerate(a))
    last=b*1000/r*abs(h/z)**2
    w=w+last
assert min(w)>10**6 and min(w-last)<10**6
print('sampled minima, all and last scale deleted',min(w),min(w-last))
