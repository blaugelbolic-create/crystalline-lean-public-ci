"""Exhaustive split-place check of the triangular substitution over Z/4.
Big rank 2, small rank 2, r=1, E=J=(1,0)^t, one test row.
All units Y congruent to 1 mod 2. Compare the full test, not just counts.
"""
from itertools import product
from collections import Counter

def mv(d,x):
    a,b,c,e = d
    u,v = x
    return ((a*u+b*v)%4,(c*u+e*v)%4)

def test(s,x,y):
    u,v,w,t = x
    return ((w*y)%4==1 and (t*y)%4==0 and
            (s[0]*(u*y-1)+s[1]*v*y)%4==0 and
            (u*y-1)%2==0 and (v*y)%2==0)

def run():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    rows=list(product(range(4), repeat=2))
    xs=list(product(range(4), repeat=4))
    units=[d for d in xs if (d[0]*d[3]-d[1]*d[2])%2]
    counts=Counter()
    for d in units:
        seen=set()
        for u,v,w,t in xs:
            a,b=mv(d,(u-w,v))
            xp=((a+w)%4,b,w,t)
            seen.add(xp)
            bad=(*mv(d,(u,v)),w,t)
            for s in rows:
                sd=mv((d[0],d[2],d[1],d[3]),s)
                for y in (1,3):
                    expect=test(sd,(u,v,w,t),y)
                    assert test(s,xp,y)==expect
                    counts["checks"]+=1
                    counts["true"]+=int(expect)
                    counts["no_correction_mismatch"]+=int(test(s,bad,y)!=expect)
        assert len(seen)==256
    assert len(units)==96 and counts["true"] and counts["no_correction_mismatch"]
    print(len(units), "invertible matrices",dict(counts))
if __name__=="__main__":
    run()
