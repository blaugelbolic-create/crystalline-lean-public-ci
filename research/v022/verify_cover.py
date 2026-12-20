"""Exact certificate for the ten-scale implication. Python 3.11+, no packages."""
from fractions import Fraction as F
from math import comb, factorial
from functools import cache
if not __debug__: raise RuntimeError("Enable assertions")
A,c=F(61,50),F(163,100)
a=[F(n,100) for n in (100,115,143,-637,637,-143,-115,-100)]
d=[-a[0]]+[x-y for x,y in zip(a,a[1:])]+[a[-1]]
assert d==d[::-1] and sum(a)==0
E=sum(x*x for x in a)
assert E==F(449443,5000)
pairs=[(F(r,1000),b) for r,b in zip((27,46,57,71,126,137,175,202,374,504),
                                    (27,59,84,63,94,34,442,112,136,1929))]
L=10**6
# h(z)=sum d_j cos((j-4)cz). Certify cosine by Taylor at t/128,
# round once to denominator P, then use seven double angles with clipping.
P=10**24
@cache
def cos_approx(t):
    x=t/128
    assert 0<=x<=2
    v=F(1)
    for k in range(17,0,-1):
        v=1-v*x*x/((2*k)*(2*k-1))
    u=max(-P,min(P,v.numerator*P//v.denominator))
    for _ in range(7):
        u=max(-P,min(P,2*u*u//P-P))
    return F(u,P)
err=F(2**36,factorial(36))+F(1,P)
for _ in range(7): err=4*err+F(1,P)
B=[sum(abs(y)*(abs(i-4)*c)**j for i,y in enumerate(d)) for j in range(3)]
M=2*L+2*(B[1]**2+B[0]*B[2])*sum(b/r for r,b in pairs)
@cache
def lower(x):
    v=-L*x*x
    for r,b in pairs:
        h=d[4]+2*sum(d[4+i]*cos_approx(i*c*x/r) for i in range(1,5))
        v+=b*r*max(0,abs(h)-B[0]*err)**2
    return v
def cover(l,r,depth=0):
    m=min(lower(l),lower(r))-M*(r-l)**2/8
    if m>0: return 1,depth,m
    assert depth<28 and lower(l)>0 and lower(r)>0
    x=(l+r)/2
    i,j,k=cover(l,x,depth+1)
    u,v,w=cover(x,r,depth+1)
    return i+u,max(j,v),min(k,w)
pieces,depth,margin=cover(F(1,20),F(1))
print("intervals",pieces,"max depth",depth,"certified margin >",int(margin*10**8),"/10^8")
# g(x)=sum G_i x^i. Integrate the autocorrelation k(v) exactly by
# expanding g(x)g(x+v) on 0<=x<=A-v.
pol=[1-F(679,1000)*F(-1,2)-F(299,1000)*F(3,8),0,
     -F(679,1000)*F(3,2)+F(299,1000)*F(30,8),0,-F(299,1000)*F(35,8)]
G=[sum(pol[j]*comb(j,i)*(-1)**(j-i) for j in range(i,5))*(2/A)**i/A for i in range(5)]
assert sum(x*A**(i+1)/(i+1) for i,x in enumerate(G))==1
K=[F(0)]*10
for i,x in enumerate(G):
    for j,y in enumerate(G):
        for k in range(j+1):
            n=i+k+1
            for m in range(n+1):
                K[j-k+m]+=x*y*comb(j,k)*comb(n,m)*A**(n-m)*(-1)**m/n
def area(l): return 2*sum(x*(A**(i+2)-l**(i+2))/(i+2) for i,x in enumerate(K))
J=K[0]+area(0)
C=area(1)
assert J==F(1467939533937,1174250000000)
assert C==F(75107143140125325915849823,11235150858690400965750000000)
# g rises on [0,A-1] by its derivative in the centered variable.
assert 3*F(679,1000)+F(299,1000)*(35*(2/A-1)**2-15)/2>0
# pi via Machin's formula and alternating arctan series.
def at(n,k):return sum(F((-1)**i,(2*i+1)*n**(2*i+1)) for i in range(k))
assert 16*at(5,11)-4*at(239,4)<F(355,113)
cost=F(355,113)*c*E*sum(b for r,b in pairs)/L/F(19,20)
for var in (3,F(21,5)):
    result=2-J-(var*cost-1)*C
    print("variance ratio",var,"cost",cost,"fraction",result,"strict lower bound",int(result*10**9),"/10^9")
    assert result>(F(72754,100000) if var==3 else F(7158748,10**7))
