"""Exact total moment budget for the 68 real loc2 Hermitian coordinates at psi=1.
Uses the actual dyadic factor normalization and analytic pairing integrals."""
from fractions import Fraction as Q
import math,re,urllib.request,json
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).parent.parent/"v029_joint_neighborhood"))
from check import packet,URL
from math import factorial as fac,comb
with urllib.request.urlopen(URL,timeout=90) as f:s=f.read().decode()
src,_=packet(s,"text",True);ch=src.decode().split(chr(30))
part=ch[25]
rd=part[part.index("def Rd :"):part.index("def sd :")]
sd=part[part.index("def sd :"):part.index("end Distinct67.WPF.B16",part.index("def sd :"))]
def dyads(text):
    text=re.sub(r'\(\((-?\d+) : ℤ\),',r'(\1,',text)
    return [Q(int(a),2**int(b)) for a,b in re.findall(r'\((-?\d+), (\d+)\)',text)]
R=dyads(rd);S=dyads(sd);assert len(R)==81 and len(S)==39,(len(R),len(S))
R=[R[i*9:(i+1)*9] for i in range(9)]
assert R[0]==[1]+[0]*8
def dot(u,v):return sum(x*y for x,y in zip(u,v))
def poly_mul(a,b):
    c=[Q(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]+=x*y
    return c
def integ_poly(a,lo,hi):return sum(x*(hi**(i+1)-lo**(i+1))/(i+1) for i,x in enumerate(a))
def diag(f):
    ans=f[0][0]**2
    for r in range(1,4):
        for i,c in enumerate(poly_mul(f[r],f[r])):
            ans+=c*Q(1,fac(r)*fac(2*r-1))*(Q(1,2)**(i+2*r))/Q(i+2*r)
    # subtracted adjacent degrees from pairT2.
    ans-=2*f[0][0]*integ_poly([Q(0)]+f[1],Q(0),Q(1,2))
    for r in [1,2]:
        for m,b in enumerate(f[r]):
            for l,a in enumerate(f[r+1]):
                for j in range(l+1):
                    i=2*r-1+m+l-j;k=1+j
                    integ=Q(fac(i)*fac(k),fac(i+k+2))*Q(1,2)**(i+k+2)
                    ans-=2*b*a*comb(l,j)*integ/Q(fac(r)*fac(2*r-1))
    return ans
linear=[]
for row in R[1:]:
    f=[[row[0]],
       [row[1]+row[3],row[2]+Q(2,3)*row[3],-Q(4,3)*row[3],row[4]],
       [row[5],row[7]/2],[row[6],row[8]/3]]
    linear.append(diag(f))
def hat_parts(m):
    if m==0:return [(Q(0),Q(1,20),[Q(1),Q(-20)])]
    return [(Q(m-1,20),Q(m,20),[Q(1-m),Q(20)]),(Q(m,20),Q(m+1,20),[Q(m+1),Q(-20)])]
hats=[]
for i in range(18):
    m=i if i<9 else i+1
    hats.append([(lo,hi,[S[i]*z for z in p]) for lo,hi,p in hat_parts(m)])
def hpair(a,b):
    return sum(integ_poly([Q(0)]+poly_mul(p,q),max(l,r),min(h,s)) for l,h,p in a for r,s,q in b if max(l,r)<min(h,s))
linear+= [hpair(h,h) for h in hats]
assert len(linear)==26 and all(v>0 for v in linear)
# Kernel of two J letters is symmetrized product, so its squared moment
# is <h_i,h_i><h_j,h_j>+<h_i,h_j>^2 by the degree-two pairing.
products=[]
for i in range(4):
    for j in range(i,4):
        products.append(hpair(hats[i],hats[i])*hpair(hats[j],hats[j])+hpair(hats[i],hats[j])**2)
C=sum(linear)+sum(products)
print("exact normalized linear moments",[(i,float(v)) for i,v in enumerate(linear)])
print("exact normalized product moments",[float(v) for v in products])
print("exact real-coordinate second moment budget",str(C),float(C))
assert C<70
Path("exact_moment_budget.json").write_text(json.dumps({"linear":[str(v) for v in linear],"products":[str(v) for v in products],"budget":str(C),"budget_float":float(C)},indent=2))
