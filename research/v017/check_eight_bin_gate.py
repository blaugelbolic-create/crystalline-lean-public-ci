"""Rational certificate for the eight-bin real covariance gate.

All comparisons involving sine and pi use rational enclosures.
This verifies a multiplier inequality and a conditional zero-density
implication, NOT the arithmetic covariance hypothesis.
"""
from fractions import Fraction as F
from math import factorial

h = F(163, 100)
a = [F(x, 100) for x in [100, 115, 143, -637, 637, -143, -115, -100]]
assert sum(a) == 0
d = [-a[0]] + [a[j-1]-a[j] for j in range(1, len(a))] + [a[-1]]
c = [-sum(d[i]*d[i+k] for i in range(len(d)-k)) for k in range(1, len(d))]
E = sum(x*x for x in a)
assert sum(d) == 0
assert sum(k*x for k,x in enumerate(c, 1)) == E
assert c == [F(25341,125),-F(82743,1250),F(8073,500),-F(29023,1250),
             F(3879,250),-F(233,400),-F(3,10),-F(1)]
N = 1000
invfac = [F((-1)**k, factorial(2*k+1)) for k in range(30)]
def sine_interval(x):
    # Taylor through degree 60 (even term zero), remainder <= |x|^61/61!.
    xx = x*x
    p = invfac[-1]
    for v in invfac[-2::-1]:
        p = p*xx+v
    y = x*p
    err = abs(x)**61/factorial(61)
    return y-err,y+err

# Centered filter: |A'(z)| <= integral |t k(t)| dt.
# Each bin lies on one side of zero, so this is EXACT.
L = h*h*sum(abs(a[j])*abs(F(j)-F(7,2)) for j in range(8))
for i in range(N+1):
    z = 1+F(i,N)
    x = z*h/2
    sl,sh = sine_interval(x)
    lo = hi = F(0)
    for j in range(4):
        b,e = sine_interval((7-2*j)*x)
        p,q = sorted([a[j]*b,a[j]*e])
        lo += p
        hi += q
    v = [4*b*e/z for b in [sl,sh] for e in [lo,hi]]
    assert max(F(0),min(v),-max(v)) >= F(151,10), i
m = F(1506,100)
assert F(151,10)-L/(2*N)>m
# Classical strict pi upper bound.
Kfactor = F(355,113)*h*E/m**2
assert Kfactor == F(5201403839,2562880680)
assert Kfactor < F(203,100)
# v0.17 quartic witness from check_quartic_variance_gate.py:
J = F(1467939533937,1174250000000)
C = F(75107143140125325915849823,11235150858690400965750000000)
simple = 2-J-(3*Kfactor-1)*C
assert simple > F(7158748,10000000)
print("1001 rational grid enclosures and between-node Lipschitz bound passed")
print("exact covariance coefficients:",c)
print("transfer factor upper:",float(Kfactor))
print("conditional simple fraction, B <= 3:",float(simple))
print("relative error amplification:",float(sum(k*abs(x) for k,x in enumerate(c,1))/E))
