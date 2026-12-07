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
