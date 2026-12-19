"""Finite arithmetic checks for the top-place projection. Python 3, stdlib."""
from fractions import Fraction as F
from math import gcd, isqrt, log, fsum, isclose
from collections import Counter
if not __debug__:
    raise RuntimeError("Run with assertions enabled")
N, d, s = 18480, 9239, 22
Q = 3**7  # floor(log_3(22)) + 5 = 7
L = N*Q
M = L*2**s
phi = sum(gcd(i,N)==1 for i in range(N))
assert 3**2 <= s < 3**3 and (d+1)*2==N
assert all(d%i for i in range(2,isqrt(d)+1))
def lam(n):
    if n==1: return 0.
    p = next((p for p in range(2,isqrt(n)+1) if n%p==0),n)
    m=n
    while m%p==0: m//=p
    if m!=1: return 0.
    z=pow(n,(d-1)//2,d)
    return (1-(-1 if z==d-1 else z))*log(p)
# Explicit reduced residue model. No claim that H satisfies full Data.
def col(n,H):
    inv=pow(-n,-1,M)
    return {(h*inv)%M for h in H}
ns=[1+N*i for i in range(1,Q+1)]
a=[lam(n)-N/phi for n in ns]
for H in [{M-1},{M-1,L-1,3*L-1}]:
    seen=set()
    for n in ns:
        C=col(n,H)
        assert len(C)==len(H) and not C&seen
        assert all(t%N==1 and (t*n)%L==1 for t in C)
        seen.update(C)
    # A wider interval permits collisions. Construct one by moving a member of H.
    if len(H)>1:
        n=ns[0]
        m=n*(1-L)%M
        assert m!=n and m%L==n%L and col(n,H)&col(m,H)
print("disjoint columns",len(ns),"two supports, boundary control passed")
def check(v):
    B=len(v)
    S=fsum(v)
    diag=fsum(x*x for x in v)
    # For B consecutive candidate indices (B <= Q), the classes are distinct.
    perp=fsum((x-S/Q)**2 for x in v)+(Q-B)*(S/Q)**2
    assert isclose(S*S,Q*(diag-perp),rel_tol=1e-8,abs_tol=1e-6)
    return S*S,diag,perp
for b in (1,8,64,256,729,Q):
    vals=[check(a[i:i+b]) for i in range(0,Q-b+1,max(1,b//3))]
    print("B",b,"windows",len(vals),"sum S^2 / sum diagonal",
          round(fsum(v[0] for v in vals)/fsum(v[1] for v in vals),6))
# Equal diagonal and even equal weight multisets, different moving second moments.
def rolling(v,b):
    return sum(sum(v[i:i+b])**2 for i in range(len(v)-b+1))
x=[1,-1]*4
y=[1]*4+[-1]*4
assert Counter(x)==Counter(y) and rolling(x,2)==0 and rolling(y,2)==24
print("signed control",rolling(x,2),rolling(y,2))
# Direct finite inversion of the hinge kernel with frozen arithmetic data.
for n in range(1,81):
    for t in range(1,81):
        f=lambda k:max(F(1,t)-F(1,k),0)
        assert n*(n+1)*(f(n+1)-f(n))==int(t<=n)
print("6400 rational hinge checks passed")
# Preserve every actual weight and the global mean. Compare cyclic windows.
# The sorted control is synthetic, not a prime sequence.
def cyclic(v,b):
    w=v+v[:b-1]
    return fsum(fsum(w[i:i+b])**2 for i in range(len(v)))
b=64
real,sorted_control=cyclic(a,b),cyclic(sorted(a),b)
assert sorted_control>real
print("cyclic length 64",round(real,3),round(sorted_control,3),
      "ratio",round(sorted_control/real,3))
