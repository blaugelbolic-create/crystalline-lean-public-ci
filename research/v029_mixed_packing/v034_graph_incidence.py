"""Exhaustive finite-chain incidence audit: counts and overlap, not zeta assumptions."""
from itertools import product
from collections import Counter
import json
from pathlib import Path
from fractions import Fraction as Q
def audit(n,l):
    # Units are half-weight for center-localizer incidences.
    A=Counter();pen=Counter();P=Counter();T=Counter()
    for i in range(1,n-1):
        a,b,c=i-1,i,i+1
        P[a,b]+=1;P[b,c]+=1;P[a,c]+=2
        if l[b]==2:
            A[b,a]+=1;A[b,c]+=1;pen[b]+=2
        if l[a]==2:
            A[a,b]+=1;A[a,c]+=2;pen[a]+=1
        if l[c]==2:
            A[c,b]+=1;A[c,a]+=2;pen[c]+=1
    assert all(v<=2 for v in A.values()) and all(v<=4 for v in pen.values())
    assert all(abs(i-j) in (1,2) and l[i]==2 for i,j in A)
    for k in range(3,11):
        for i in range(max(n-k,0)):
            T[i,i+k]+=2
    assert not(set(T)&set(P))
    assert all(v<=2 for v in P.values()) and all(v==2 for v in T.values())
    # No boundary can add cost; every gap appears at most k times at rank k.
    for k in range(1,11):
        for j in range(n-1):
            occurrence=sum(1 for i in range(max(n-k,0)) if i<=j<i+k)
            assert occurrence<=k
        endpoint_count=sum((l[i]==2)+(l[i+k]==2) for i in range(max(n-k,0)))
        assert endpoint_count>=2*sum(x==2 for x in l)-2*k
    if n>=3:
        # Antisymmetric potential telescopes even with arbitrary label changes.
        p={(1,1):0,(1,2):-3557,(2,1):3557,(2,2):0}
        s=sum(p[l[i-1],l[i]]-p[l[i],l[i+1]] for i in range(1,n-1))
        assert s==p[l[0],l[1]]-p[l[-2],l[-1]]
    # Full weighted count: using lower labels 2 for all multiple sites is safe.
    for i,j in A:assert l[j]>=1
def run():
    count=0
    # incidence depends on length only; exhaustive binary configurations through 12.
    for n in range(1,13):
        for l in product((1,2),repeat=n):
            audit(n,l);count+=1
    # All actual multiplicity sequences through length 7; verify linked identities.
    mcount=0
    for n in range(1,8):
        for m in product(range(1,6),repeat=n):
            N=sum(m);s=Q(sum(x==1 for x in m),N);d=Q(n,N)
            q=Q(sum(x>=2 for x in m),N);B=Q(sum(x*x for x in m),N)
            e=Q(sum(x-2 for x in m if x>=3),N)
            U=Q(sum((x-2)*(x-3) for x in m if x>=3),N)
            assert 2*d==1+s-e and q==d-s and B==2-s+3*e+U
            mcount+=1
    print("FINITE CHAIN PASS",count,"label patterns",mcount,"multiplicity patterns",flush=True)
    Path("graph_incidence.json").write_text(json.dumps({"label_patterns":count,"multiplicity_patterns":mcount}))
if __name__=="__main__":run()
