"""V026. Run from the repository with Python 3, no dependencies."""
from fractions import Fraction as F
from pathlib import Path
from runpy import run_path
from math import isqrt
if not __debug__: raise RuntimeError("Enable assertions")
data=run_path(str(Path(__file__).resolve().parents[1]/"v022"/"verify_cover.py"))
a,A,E,C,K,pairs=[data[key] for key in ("a","A","E","C","K","pairs")]
assert sum(b for r,b in pairs)==2980
C0=2*sum(x*(A**(i+1)-1)/(i+1) for i,x in enumerate(K))
assert C0==F(1023180178864382743633,160502155124148585225000)
ac=[sum(a[i]*a[i+k] for i in range(8-k)) for k in range(10)]
d=[ac[i-1]-2*ac[i]+ac[i+1] for i in range(1,9)]
assert sum(i*x for i,x in enumerate(d,1))==E
assert sum(i*i*x for i,x in enumerate(d,1))==0
def corr(x):
    k=int(x)
    return ac[k]+(x-k)*(ac[k+1]-ac[k]) if x<8 else F(0)
for k in range(1001):
    x=F(k,100)
    assert corr(x)==sum(c*max(i-x,0) for i,c in enumerate(d,1))
def mix(y):return sum(b*corr(r*y) for r,b in pairs)/(2980*E)
assert mix(0)==1 and mix(1)>F(38,100) and mix(2)<-F(21,100) and mix(4)>F(6,100)
print('C0/C',float(C0/C),'signed allowances',float(F(21,5)-C0/C),float(3-C0/C))
# Pairs of actual prime clusters. Use rational h/(sp) kernel and two orientations.
def prime(p):return all(p%k for k in range(2,isqrt(p)+1))
pools=[[p for p in range(n,n+100) if prime(p)] for n in (1000000,1200000)]
m=min(map(len,pools))
assert m>=4
p=pools[0][:m]+pools[1][:m]
v=[1]*m+[-1]*m
assert sum(v)==0
s=F(1,2500)
def entry(i,j):return mix(F(abs(i-j),min(i,j))/s)
ray=sum(x*y*entry(i,j) for i,x in zip(p,v) for j,y in zip(p,v))/(2*m)
assert ray>F(3,4)*m
print("cluster size",m,"signed test quotient",float(ray))
# Exact Fourier matrix kernel of one row, two columns over Z/25, residue characteristic 5.
# The q^-r weight differs from one only on the multiples of 5.
def kernel(u,v):
    return int(u==v)-(1-F(1,5))*F(1,25)*int(all((i-j)%5==0 for i,j in zip(u,v)))
for w in [(1,3),(5,10),(0,0)]:
    pts=[tuple((1+i*z)%25 for z in w) for i in range(5)]
    assert len({kernel(u,v) for i,u in enumerate(pts) for j,v in enumerate(pts) if i!=j})==1
print("affine Fourier controls passed")

