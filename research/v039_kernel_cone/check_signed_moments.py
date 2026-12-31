"""Exact rational regression for cancellation-aware Fourier amplitude bounds."""
from fractions import Fraction as Q
import random,json
from pathlib import Path
rng=random.Random(402026)
def moments(k):
    knots=sorted({Q(0)}|{a/2 for a,w in k})
    out=[Q(0),Q(0),Q(0)]
    for lo,hi in zip(knots,knots[1:]):
        p=(lo+hi)/2
        c=abs(sum(w/a for a,w in k if p<a/2))
        for j in range(3):out[j]+=2*c*(hi**(j+1)-lo**(j+1))/(j+1)
    return out
cases=[tuple((Q(a),Q(w)) for a,w in r['amplitude']) for r in json.load(open('gram-fine.json'))['results'][-1]['active']]
cases += [tuple((Q(rng.randrange(1,100),100),Q(rng.randrange(-100,101),100)) for k in range(rng.randrange(1,20))) for _ in range(1000)]
improvements=[]
for k in cases:
    m0,m1,m2=moments(k)
    a0=sum(abs(w) for a,w in k)
    a1=sum(abs(w)*a/4 for a,w in k)
    a2=sum(abs(w)*a*a/12 for a,w in k)
    assert 0<=m0<=a0 and 0<=m1<=a1 and 0<=m2<=a2
    old=Q(7,2)*a0*12*a2
    new=40*m0*m2
    assert new<=old
    if old:improvements.append(float(new/old))
print(json.dumps({'cases':len(cases),'all_exact_pass':True,'strict_improvements':sum(v<1 for v in improvements),'median_ratio':sorted(improvements)[len(improvements)//2],'minimum_ratio':min(improvements)}))
# An independent analytic cancellation example: identical widths opposite sign.
assert moments(((Q(1,2),Q(1)),(Q(1,2),Q(-1))))==[0,0,0]
