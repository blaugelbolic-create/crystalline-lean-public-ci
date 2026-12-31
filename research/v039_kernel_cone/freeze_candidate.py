"""Conservatively rationalize the numerical proposal for exact testing.
No bound claimed until the full intervals have been checked.
"""
import json,sys
from fractions import Fraction as Q
from decimal import Decimal
from math import floor,ceil
from pathlib import Path
src=json.load(open(sys.argv[1]));out=Path(sys.argv[2] if len(sys.argv)>2 else 'candidate39.json')
D=10**15
def q(x):return Q(str(x))
def down(x):return Q(floor(x*D),D)
def up(x):return Q(ceil(x*D),D)
# Additional room beyond observed off-grid violations; lowers rather than inflates claims.
a1=down(q(src['A1_safe'])-Q(8,10**6));a2=down(q(src['A2_safe'])-Q(8,10**6))
v=down(q(src['V']));beta=up(q(src['beta0']))
b,c,y=map(q,src['rank3_safe']);rank=[up(b),down(c-Q(2,10**7)),down(y)]
tails=[]
for i,(b,c,y) in enumerate(src['tails_safe'],4):
 b,c,y=map(q,(b,c,y));c=c-min(Q(1,10**9),abs(c)/10)
 tails.append((i,up(b),down(c),down(y)))
ks=[(tuple((Q(a),Q(w)) for a,w in r['amplitude']),up(q(r['gamma']))) for r in src['active']]
def R(a,b):
 a,b=max(a,b),min(a,b);return 1/a+a/4+b*b/(12*a)
G=sum(g*sum(w for a,w in k)**2 for k,g in ks)
K=sum(g*(sum(w*u*R(a,b) for a,w in k for b,u in k)-2*sum(w for a,w in k)**2) for k,g in ks)
A1=a1+rank[1]+sum(c for k,b,c,y in tails);A2=a2+rank[1]+2*rank[2]+sum(c+2*y for k,b,c,y in tails)
B=beta+3*rank[0]+sum(k*b for k,b,c,y in tails);A=A2-A1
assert A>2*G>0 and A2<1 and all(b>0 and c>=0 and y>=0 for _,b,c,y in tails)
base=Q(85763152378920,10**14)-Q(1,312500)*Q(304247,10000)-B-K
S=(2*base-1+A2)/(1+A2-2*A1+2*G)
def db(M):return (base+A+G+(2*G-A)*(M-3)/2)/(1-A1+2*A)
d=dict(status='exact rational candidate, continuous certificates pending',A1=a1,A2=a2,V=v,beta0=beta,rank3=rank,tails=tails,kernels=ks,a1=A1,a2=A2,beta=B,G=G,K=K,S=S,Dclass=db(Q(4,3)),DCGdL=db(Q(1651,1250)),DBatchelor=db(Q(12847927443521709385041,10000000000000000000001)))
def enc(x):
 if isinstance(x,Q):return str(x)
 if isinstance(x,(tuple,list)):return [enc(t) for t in x]
 if isinstance(x,dict):return {k:enc(v) for k,v in x.items()}
 return x
out.write_text(json.dumps(enc(d),indent=2))
for k in ('S','Dclass','DCGdL','DBatchelor'):print(k,d[k],float(d[k]))
