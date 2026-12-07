from fractions import Fraction as F
from itertools import product
from random import Random
r=Random(20261207)
nchecks=0
for p in (2,3,5,13,31):
    for _ in range(500):
        m=r.randrange(1,20)
        i=[r.choice((1,3,5)) for _ in range(m)]
        y=[r.randrange(15) for _ in range(m)]
        target=[r.randrange(m) for _ in range(m)]
        n=[p**i[t]*y[t]+sum(y[j] for j in range(m) if target[j]==t)+r.randrange(8) for t in range(m)]
        assert (p+1)*sum(y)<=sum(n)
        assert F(p,p*p-1)*sum(n)-sum(y)>=F(sum(n),p*p-1)
        nchecks+=1
# Exact cyclic uniform-weight packing and roundoff.
for p,m,n in product((2,3,5,13),(1,2,3,7,16),(0,1,7,25,100,1000)):
    y=n//(p+1)
    assert p*y+y<=n
    assert 0<=F(m*n,p+1)-m*y<m
    nchecks+=1
# Signed finite convolution, including genuinely nonuniform profiles.
cchecks=0
for m in range(1,33):
    for _ in range(100):
        w=[r.randrange(-8,9) for _ in range(m)]
        h=[r.randrange(0,9) for _ in range(m)]
        C=[sum(w[t]*h[(g+t)%m] for t in range(m)) for g in range(m)]
        assert sum(C)==sum(w)*sum(h)
        if len(set(C))==1:
            assert m*C[0]<=sum(map(abs,w))*sum(h)
        cchecks+=1
# Compare full coset failure using exact interval valuation, on
# illustrative (not admissible upstream Data) invariant weights.
def vp_factorial(n,p):
    z=0
    while n:
        n//=p;z+=n
    return z
for p in (13,19,31,101):
    b=10**14;k=10**10;c=(60*b+k-1)//k
    M=1000;f=10000
    n=[b]*M+[1]*(f-M)
    N=sum(n);Y=F(N,p+1)
    R=2*sum(vp_factorial(max(v-c,0)+c,p)-vp_factorial(max(v-c,0),p) for v in n)
    assert F(p,p*p-1)*N-Y>R
    assert sum(vp_factorial(v,p) for v in n)-Y>R
print(f"packing cases={nchecks}; signed convolution cases={cchecks}; invariant illustrative countermodels=4")
print("Finite regression only; exact inequalities and asymptotic arguments are separate.")
