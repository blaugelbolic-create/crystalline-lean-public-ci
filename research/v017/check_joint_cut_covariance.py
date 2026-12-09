"""Exact regression tests for joint cut-rank and signed Ramanujan energy.
Finite identities only: no assertion of the asymptotic prime-variance bound.
"""
from fractions import Fraction as F
from random import Random
from itertools import product
from functools import lru_cache
from math import gcd

rng = Random(20261209)

def rank(a):
    a = [list(map(F, row)) for row in a]
    if not a: return 0
    m, n = len(a), len(a[0])
    r = 0
    for j in range(n):
        i = next((i for i in range(r,m) if a[i][j]), None)
        if i is None: continue
        a[r],a[i] = a[i],a[r]
        v = a[r][j]
        for k in range(r+1,m):
            c = a[k][j] / v
            if c:
                for t in range(j,n): a[k][t] -= c*a[r][t]
        r += 1
        if r == m: break
    return r

rankchecks = 0
for rep in range(60):
    n = 2 + rep % 6
    sizes = [1+rng.randrange(2) for _ in range(n)]
    d = sum(sizes)
    blocks = []
    i = 0
    for size in sizes:
        blocks.append(list(range(i,i+size))); i += size
    R = [[rng.randrange(-2,3) for _ in range(1+rep%5)] for _ in range(d)]
    B = [[sum(x*y for x,y in zip(R[i],R[j]))+(i==j) for j in range(d)] for i in range(d)]
    full = (1<<n)-1
    q = {}
    for mask in range(full+1):
        S = [i for k,b in enumerate(blocks) if mask>>k&1 for i in b]
        Y = [i for k,b in enumerate(blocks) if not(mask>>k&1) for i in b]
        q[mask] = rank([[B[i][j] for j in S] for i in Y])
        assert q[mask] <= min(len(S),len(Y))
    for x in range(full+1):
        assert q[x]==q[full^x]
        for y in range(full+1):
            assert q[x]+q[y]>=q[x&y]+q[x|y]
            rankchecks+=1
for d in range(2,10):
    B=[[F(1,i+j+2) for j in range(d)] for i in range(d)]
    for mask in range(1<<d):
        S=[i for i in range(d) if mask>>i&1]
        Y=[i for i in range(d) if not(mask>>i&1)]
        assert rank([[B[i][j] for j in S] for i in Y])==min(len(S),len(Y))

@lru_cache(None)
def mu(n):
    if n==1: return 1
    k=n; p=2; sign=1
    while p*p<=k:
        if k%p==0:
            k//=p; sign=-sign
            if k%p==0: return 0
        p+=1
    return -sign if k>1 else sign
@lru_cache(None)
def phi(q):
    return sum(gcd(a,q)==1 for a in range(1,q+1))
@lru_cache(None)
def cq(q,n):
    return sum(d*mu(q//d) for d in range(1,q+1) if q%d==0 and n%d==0)
@lru_cache(None)
def interval_energy(H,Q):
    return sum(F(mu(q)**2,phi(q)**2)*(H*phi(q)+2*sum((H-k)*cq(q,k) for k in range(1,H))) for q in range(2,Q+1))

def filtered_energy(a,H,Q):
    w = [v for v in a for _ in range(H)]
    E = sum(v*v for v in w)
    ac = [sum(w[i]*w[i+k] for i in range(len(w)-k)) for k in range(1,len(w))]
    return sum(F(mu(q)**2,phi(q)**2)*(E*phi(q)+2*sum(v*cq(q,k) for k,v in enumerate(ac,1))) for q in range(2,Q+1))

def coeff(a):
    d = [-a[0]] + [a[i-1]-a[i] for i in range(1,len(a))] + [a[-1]]
    return [-sum(d[i]*d[i+k] for i in range(len(d)-k)) for k in range(1,len(d))]

covchecks=0
a0 = list(map(lambda x:F(x,100),[100,115,143,-637,637,-143,-115,-100]))
for rep in range(50):
    a = a0 if rep<10 else [F(rng.randrange(-5,6),rng.randrange(1,5)) for _ in range(2+rep%7)]
    c=coeff(a)
    E=sum(x*x for x in a)
    assert sum(k*x for k,x in enumerate(c,1)) == E
    for H,Q in product([1,2,5,11],[5,11,23,47]):
        assert filtered_energy(a,H,Q)==sum(x*interval_energy(k*H,Q) for k,x in enumerate(c,1))
        covchecks+=1
J=F(1467939533937,1174250000000)
C=F(75107143140125325915849823,11235150858690400965750000000)
C0=F(1023180178864382743633,160502155124148585225000)
D=F(3,2)*C0-C
K=F(5201403839,2562880680)
B=F(3)
assert 2-J-(B*K-1)*C>F(7158748,10000000)
print('exact submodular pair checks:',rankchecks)
print('exact Ramanujan covariance checks:',covchecks)
print('D/C:',float(D/C))
print('signed residual allowance B-D/C:',float(B-D/C))
print('conditional simple fraction:',float(2-J-(B*K-1)*C))
