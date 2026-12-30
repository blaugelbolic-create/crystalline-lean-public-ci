"""Exact rational arithmetic audit for V036 (no numerical optimization)."""
from fractions import Fraction as Q
a1,a2=Q(240847,50000000),Q(774533,50000000)
a=a2-a1
gamma={Q(3,4):Q(2837,10**6),Q(99,100):Q(487,10**6)}
G=sum(gamma.values())
K=sum(w*(1/x+x/3-2) for x,w in gamma.items())
C=Q(304247,10000)
b=Q(85763152378920,10**14)-Q(420011,10**8)-K-Q(1,312500)*C
M=Q(12847927443521709385041,10000000000000000000001)
S=(2*b-(1-a2))/(1-a2+2*(a+G))
D=(b+a+G+(2*G-a)*(M-3)/2)/(1-a1+2*a)
assert S==Q(89739252625427,125297466525000)
assert D==Q(2158912059893863140781905058520850427,2515912987500000000000251591298750000)
assert a>2*G and 1-a1+2*a>0
def check(hist):
    N=sum(m*x for m,x in enumerate(hist,1))
    assert N==1 and all(x>=0 for x in hist)
    s=hist[0]; d=sum(hist); q=d-s
    B=sum(m*m*x for m,x in enumerate(hist,1))
    e=sum((m-2)*x for m,x in enumerate(hist,1) if m>=3)
    U=sum((m-2)*(m-3)*x for m,x in enumerate(hist,1) if m>=3)
    assert 2*d==1+s-e and B==3-2*d+2*e+U and B<=M
    residual=d-(b+a1*d+a*q+G*(B-2))
    defect=(1-a1+2*a)*(d-D)-(a-2*G)*(M-B)/2-a*U/2
    assert residual==defect
    return s,d,B,e,U,residual
simple=[S,(1-S)/2,Q(0)]
e=D+(M-3)/2
s=2*D-1+e
distinct=[s,D-s-e,e]
for name,hist in [('simple',simple),('distinct',distinct)]:
    result=check(hist)
    assert result[-1]==0
    print(name, [(str(x),float(x)) for x in result])
assert check(simple)[0]==S and check(distinct)[1]==D
# Exact affine identity on all grid mixtures of six rational histograms;
# include m>=4 so U is nonzero and both correction signs are exercised.
tested=0
for m in range(2,8):
    for k in range(101):
        t=Q(k,1000)
        hist=[1-t]+[Q(0)]*(m-2)+[t/m]
        B=1+(m-1)*t
        if B<=M:
            check(hist); tested+=1
print('PASS',tested,'additional rational histograms; exact extremizers and defect identity')
