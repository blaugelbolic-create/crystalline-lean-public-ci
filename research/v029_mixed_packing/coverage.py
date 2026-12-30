"""Verify the union of saved accepted rectangles, not mere job count."""
from pathlib import Path
from fractions import Fraction as Q
from collections import defaultdict,Counter
import json,argparse
p=argparse.ArgumentParser()
p.add_argument("--original",type=Path);p.add_argument("--taylor",type=Path);p.add_argument("--ulp",type=Path)
p.add_argument("--out",type=Path,required=True);args=p.parse_args()
patterns={(1,1,1),(1,1,2),(2,1,2),(1,2,1),(1,2,2),(2,2,2)}
needed={(x,b) for x in patterns for b in range(4)}
seen={}
def check(r):
    pat=tuple(r["pattern"]);box=r["box"];key=(pat,box);assert key in needed
    assert Q(r["minimum_margin"])>=0
    cut=[Q(0),Q(3),Q(12)];gi=box//2;hi=box%2
    g0,g1,h0,h1=cut[gi],cut[gi+1],cut[hi],cut[hi+1]
    ev=defaultdict(list);rects=r["leaves"];assert len(rects)==r["intervals"]
    for row in rects:
        x0,x1,y0,y1=map(Q,row)
        assert g0<=x0<x1<=g1 and h0<=y0<y1<=h1
        ev[x0].append((y0,y1,1));ev[x1].append((y0,y1,-1))
    xx=sorted(ev);assert xx[0]==g0 and xx[-1]==g1
    live=Counter()
    for i,x in enumerate(xx):
        for l,h,z in ev[x]:
            live[l,h]+=z
            assert live[l,h]>=0
            if live[l,h]==0:del live[l,h]
        if i+1<len(xx):
            y=h0
            for (l,h),num in sorted(live.items()):
                assert num==1 and l==y
                y=h
            assert y==h1
    assert not live
    return key,len(rects)
for name,folder in [("ulp",args.ulp),("taylor",args.taylor),("original",args.original)]:
    if folder is None or not folder.exists():continue
    for f in folder.rglob("result.json"):
        rec=json.loads(f.read_text());key,n=check(rec)
        seen[key]={"method":name,"rectangles":n}
missing=needed-set(seen)
D0=Q(85763152378920,100000000000000);a1=Q(475,100000);a2=Q(1522,100000);a=a2-a1;A=a1+3*a
beta=Q(4138,1000000);gam=[Q(2837,1000000),Q(487,1000000)];alph=[Q(3,4),Q(99,100)]
G=sum(gam);K=sum(g*(1/alpha+alpha/3-2) for g,alpha in zip(gam,alph))
lam=Q(3,1000000)
def target(C):return (2*(D0-a-beta-K-lam*C)-(1-A))/(1-A+4*a+2*G)
assert target(41)>Q(716089,1000000)
print("COVERAGE",len(seen),"/",len(needed),"missing",sorted(missing),flush=True)
print("RECTANGLES",sum(r["rectangles"] for r in seen.values()),flush=True)
print("CANDIDATE EXACT",str(target(41)),float(target(41)),"projected",str(target(31)),float(target(31)),flush=True)
r={"coverage":len(seen),"complete":not missing,"missing":[[list(x),b] for x,b in sorted(missing)],
   "entries":[{"pattern":list(x),"box":b,**rec} for (x,b),rec in sorted(seen.items())],
   "candidate41":str(target(41)),"candidate31":str(target(31))}
args.out.write_text(json.dumps(r,indent=2))
if missing:raise SystemExit(2)
