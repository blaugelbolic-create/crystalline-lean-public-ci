"""Exact finite controls for V024. Python 3, no dependencies."""
from fractions import Fraction as F
from math import gcd,isqrt
from itertools import product
if not __debug__: raise RuntimeError("Enable assertions")
def prime(n):return n>=2 and all(n%k for k in range(2,isqrt(n)+1))
N=18480
ds=[n for n in range(N//2-1,3000000,N) if prime(n)]
ps=[n for n in range(13,251) if prime(n)]
assert gcd(N,N//2-1)==1 and len(ds)>10
def dot(x,y):return sum(u*v for u,v in zip(x,y))
def mix(a,x,b,y):return tuple(a*u+b*v for u,v in zip(x,y))
def gram(x,y):return dot(x,x)*dot(y,y)-dot(x,y)**2
def col(p):return tuple((p*j+j*j)%17-8 for j in range(1,10))
def agg(signs):return tuple(sum(s*col(p)[j] for p,s in zip(ps,signs)) for j in range(9))
W=mix(1,agg([1]*len(ps)),1,tuple(range(9)))
diag=sum(dot(col(p),col(p)) for p in ps)
assert len({p*q for p in ps for q in ps if p<q})==len(ps)*(len(ps)-1)//2
for d in ds:
    def chi(n):
        r=pow(n,(d-1)//2,d)
        assert r in (1,d-1)
        return 1 if r==1 else -1
    signs=[chi(p) for p in ps]
    for p,s in zip(ps,signs):
        for k in (1,3,5):
            n=p**k
            h=pow(s*p,k,N)*pow(n,-1,N)%N
            assert h==(1 if s==1 else N-1)
        # When 2^s_tower > p+1 the class of -p cannot have odd order.
        if s==-1:
            assert (-p)%512!=1 and pow(-p,256,512)==1
    R=agg(signs)
    plus=mix(F(1,2),W,F(1,2),R)
    minus=mix(F(1,2),W,F(-1,2),R)
    assert 4*gram(plus,minus)==gram(W,R)
    assert dot(R,R)-diag==sum(2*dot(col(p),col(q))*chi(p*q) for p in ps for q in ps if p<q)
    assert 4*dot(plus,minus)==dot(W,W)-dot(R,R)
assert gram(W,W)==0 and dot(W,W)>0
assert (1+F(8,13))/(1-F(8,13))==F(21,5)
print(len(ds),"prime discriminants,",len(ps),"primes,",len(ps)*len(ds),"sign checks passed")

