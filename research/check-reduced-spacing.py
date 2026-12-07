from math import log, sqrt, ceil
from fractions import Fraction
from random import Random
r=Random(20261207)
nchecks=0
# Integer check of the source small-prime order bound in the excluded range.
for s in (16,32,64,100):
    P=100
    h=((P+1)*54*s).bit_length()
    for p in range(3,P+1,2):
        for j in range(1,27*s+1):
            assert pow(p,2*j,2**(h+1))!=1
            nchecks+=1
# Exact tail threshold: (p/2)^(e-1)>=2^s.
tail=0
for s in (16,32,64,128):
    for p in (13,19,31,101,1009,10007):
        e=1
        while p**(e-1)<2**(s+e-1): e+=1
        assert e<=s
        k=2**s;b=k*1000;c=60*b//k;n=3*b
        for j in range(e,e+5):
            assert Fraction(n,p**j)<=Fraction(c,p*2**(j+1))
            tail+=1
print("Small-prime power exclusions:",nchecks,"; exact tail checks:",tail)
for y in (100,10000,1000000,100000000):
    s=ceil(11*y/log(2))
    h=ceil((sqrt(y)+log(108*s))/log(2))+2
    B=ceil(1000*sqrt(y)+100)
    A_log=11*y-h*log(2)-log(s)-10
    if A_log<=0:continue
    nd=max(3,round(sqrt(2*A_log/log(B))))
    print(y, "h=",h, "B=",B, "leading-density-bound diagnostic=",
          round((h*log(2)+nd*log(B)+2*A_log/nd)/sqrt(y*log(y)),6))

# Primitive Frobenius, exact fiber and weighted-conflict regressions.
from math import isqrt
from collections import Counter
from itertools import combinations
def primes(lo,hi):
    return [p for p in range(lo,hi) if p>=2 and all(p%d for d in range(2,isqrt(p)+1))]
def order2(u,q):
    d=1
    while pow(u,d,q)!=1:
        d*=2
        assert d<=q
    return d
def cutoff(p,k):
    j=0
    while p**j < k*2**j:
        j+=1
    return 1+j

counts=Counter()
for h in range(2,13):
    q=2**(h+1); Q=2**(h+6)
    for p in primes(3,2000):
        d=order2(p*p%q,q); dp=order2(-p%q,q)
        assert p**d>=2**h-1 and p**dp>=q-1
        counts['order_size']+=2
        for a,b in [(1,2),(1,3),(2,3),(3,7),(7,13)]:
            i,j=d*a,d*b
            for u in {(pow(p,i,Q)*sign+z*(Q//2))%Q for sign in (-1,1) for z in (0,1)}:
                for v in {(pow(p,j,Q)*sign+z*(Q//2))%Q for sign in (-1,1) for z in (0,1)}:
                    assert pow(u,2,Q)==pow(p,2*i,Q) and pow(v,2,Q)==pow(p,2*j,Q)
                    if u%q==v%q==1:
                        assert pow(u,2*b,Q)==pow(v,2*a,Q)
                        counts['primitive_relation']+=1
        for a,b in [(1,2),(2,3),(3,7)]:
            u,v=pow(-p,dp*a,Q),pow(-p,dp*b,Q)
            assert u%q==v%q==1 and pow(u,b,Q)==pow(v,a,Q)
            counts['packing_relation']+=1
for N0 in [18480,36960,55440,73920,18480*7]:
    v=(N0&-N0).bit_length()-1
    for s in range(v+1,15):
        for h in range(0,s+2-v):
            A=N0*3**5*2**h; q=2**(s+1)
            image=Counter((-1+A*j)%q for j in range(2**(s-h)))
            assert len(image)==2**(s+1-v-h)
            assert set(image.values())=={2**(v-1)}
            assert order2(1+A,q)==len(image)
            counts['exact_coset_fibers']+=1
for p in primes(13,1000):
    for k in [1,2,13,100,10**4,10**8,10**12,10**24]:
        E=cutoff(p,k)
        for b in [1,100,10**8,10**25]:
            c=(60*b+k-1)//k
            for e in range(E,E+12):
                assert 3*b*p*2**(e+1)<=c*p**e
                counts['tail_inequality']+=1
print("PRIMITIVE CHECKS",dict(counts),"TOTAL",sum(counts.values()))
assert sum(counts.values())==85242

rng=Random(20261207)
greedy_checks=0
for _ in range(500):
    N=rng.randrange(41,101); E=rng.randrange(2,12)
    p=rng.choice([13,19,31,101]); b=rng.randrange(100,10000)
    H={s for s in range(N) if rng.random()<rng.uniform(.1,.8)}
    n={s:rng.randrange(b,2*b+1) if s in H else 1 for s in range(N)}
    edges=sorted([(s,e,(s+e)%N) for s in H for e in range(1,E,2) if (s+e)%N in H],key=lambda x:(x[1],x[0]))
    def conflict(A,B):
        s,e,u=A; t,j,v=B
        return bool({s,u}&{t,v}) or any((t+l)%N==u for l in range(1,e,2)) or any((s+l)%N==v for l in range(1,j,2))
    selected=[]; rejected=[]
    for A in edges:
        if any(conflict(A,B) for B in selected): rejected.append(A)
        else: selected.append(A)
    Y={s:n[s]//p**e for s,e,t in selected}
    I={s:e for s,e,t in selected}
    for s in range(N):
        outgoing=p**I[s]*Y[s] if s in Y else 0
        incoming=sum(Y[t] for t,e,u in selected if u==s)
        assert outgoing+incoming<=n[s]
    for s,e,u in selected:
        for t,j,v in selected:
            if Y[s] and Y[t]:
                assert all((t+l)%N!=u for l in range(1,e,2))
    C=sum((Fraction(1,p**max(A[1],B[1])) for A,B in combinations(edges,2) if conflict(A,B)),Fraction(0))
    missed=sum((Fraction(n[s],p**e) for s,e,t in rejected),Fraction(0))
    assert missed<=3*b*C
    greedy_checks+=1
print("GREEDY PACKING REGRESSIONS",greedy_checks)
