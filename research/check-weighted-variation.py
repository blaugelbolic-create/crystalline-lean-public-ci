from fractions import Fraction as F
from random import Random
from math import lcm
r=Random(20261207)
count=0
for p in (2,3,5,13,31):
    for _ in range(600):
        n=r.randrange(1,20)
        w=[r.randrange(0,100) for _ in range(n)]
        g=list(range(n)); r.shuffle(g)
        V=sum(abs(w[i]-w[g[i]]) for i in range(n))
        exact=F(0)
        for i in range(n):
            orbit=[i]; j=g[i]
            while j!=i:
                orbit.append(j); j=g[j]
            period=lcm(len(orbit),2)
            for e in range(1,period+1,2):
                z=w[orbit[e%len(orbit)]]
                if z==0:
                    exact+=F(w[i],p**e)/(1-F(1,p**period))
                else:
                    while w[i]>z*p**e:
                        exact+=F(w[i],p**e)-z
                        e+=period
        assert exact<=F(p*(p*p+1),2*(p*p-1)**2)*V
        count+=1
print("Exact infinite-series weighted variation checks:",count)
