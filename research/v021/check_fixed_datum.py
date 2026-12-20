"""Run with Python >= 3.11. Exact rational reduced models, then a certified log control."""
from fractions import Fraction as F
from math import gcd,isqrt
from functools import cache
if not __debug__: raise RuntimeError("Enable assertions")

def check(N,M,H,R,a):
    U=[i for i in range(M) if gcd(i,M)==1]
    T=[i for i in U if i%N==1]
    h,f,t=len(H),len(U),len(T)
    assert h and h<f and all(i%N==N-1 and i in U for i in H)
    assert all((n%N==1)==((-n%M if gcd(n,M)==1 else 1)%N==N-1) for n in range(1,a+1))
    w={n:F((n*n+11*n+3)%23,7) for n in range(1,a+1)}
    @cache
    def raw(u):
        A=B=0
        for n,b in w.items():
            if n>u: continue
            g=-n%M if gcd(n,M)==1 else 1
            # Explicit place iteration, no use of the counting formulas.
            x=max(0,u/n-1)
            y=max(0,u/n-R)
            for i in U:
                v=b*(y if g*i%M in H else x)
                A+=v
                if i%N==1: B+=v
        return A,B
    @cache
    def rec(u):
        if u<=1: return F(0),F(0)
        A,B=raw(u)
        old,oldN=rec(u/R)
        total=(A-h*R*old)/(f-h)
        return total,(t*total-B)/h+R*oldN
    def direct(u,mod):
        return sum(b*max(0,u/n-1) for n,b in w.items() if (n-1)%mod==0)
    fails=0
    for i in range(2*a+1):
        u=F(i,2)
        assert rec(u)==(direct(u,1),direct(u,N))
        A,B=raw(u)
        naive=(F(t,f-h)*A-B)/h
        if u<=R: assert naive==rec(u)[1]
        elif naive!=rec(u)[1]: fails+=1
    assert fails
    def prefix(k):
        return k*rec(F(k+1))[1]-(k+1)*rec(F(k))[1]
    for k in range(a+1):
        assert prefix(k)==sum(b for n,b in w.items() if n<=k and (n-1)%N==0)
    print("model",N,M,H,R,"grid",2*a+1,"prefixes",a+1,"outside-range failures",fails)
check(6,72,{71,53},F(8),45)
check(6,72,{71},F(9,2),45)
check(12,144,{143,107,71},F(11,3),45)

# Actual support and Legendre weights for the three coordinates.
N,d=18480,9239
p,q,r=P=[1+N*i for i in (43,46,47)]
def prime(p): return all(p%i for i in range(2,isqrt(p)+1))
assert prime(d) and 2*(d+1)==N
assert all(prime(n) and pow(n,(d-1)//2,d)==d-1 for n in P)
assert all(pow(1+N*i,(d-1)//2,d)==1 for i in (42,44,45,48))
v=[p,-4*q,3*r]
dot=lambda a,b: sum(x*y for x,y in zip(a,b))
assert sum(v)==0 and dot(v,[F(1,n) for n in P])==0
# Rational log enclosure via atanh expansion and geometric tail.
def series(x):
    z=(x-1)/(x+1)
    assert 0<=z<=F(1,3)
    s=sum(2*z**k/k for k in range(1,41,2))
    return s,s+2*z**41/(41*(1-z*z))
def lg(n):
    k=n.bit_length()-1
    return tuple(2*(k*a+b) for a,b in zip(series(F(2)),series(F(n,2**k))))
def add(A,B):return A[0]+B[0],A[1]+B[1]
def scale(c,A):return tuple(sorted([c*a for a in A]))
def prod(A,B):
    t=[a*b for a in A for b in B]
    return min(t),max(t)
z=list(map(lg,P))
s=(0,0)
for i in range(3):s=add(s,scale(v[i],z[i]))
y=[add(a,scale(F(-2*b,dot(v,v)),s)) for a,b in zip(z,v)]
assert min(a for a,b in y)>0
change=scale(2,add(prod(y[1],y[2]),scale(-1,prod(z[1],z[2]))))
assert F(22519,10**6)<change[0]<=change[1]<F(22520,10**6)
print("two-slot energy change strictly between 0.022519 and 0.022520")
