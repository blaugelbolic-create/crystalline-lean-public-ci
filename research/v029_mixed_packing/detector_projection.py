"""Independently decode detector Gram / mixed moment tables and project actual features.
Exact rationals throughout. Uses only public packet and polynomial basis."""
import urllib.request,sys,json,math
from fractions import Fraction as Q
from pathlib import Path
sys.path.insert(0,str(Path(__file__).parent.parent/"v029_joint_neighborhood"))
sys.path.insert(0,str(Path(__file__).parent.parent/"v029_moment_binding"))
from check import packet,Read,URL
from moment_budget import R,S,C,linear,products
with urllib.request.urlopen(URL,timeout=90) as f:original=f.read().decode()
tab,_=packet(original,"tables",True);r=Read(tab)
def word():return tuple(r.u() for _ in range(r.u()))
def skipword():r.skip(r.u())
def reduced(count,base):
    odd=base//(base&-base); ds=[r.u() for _ in range(r.u())];ns=[r.z() for _ in range(count)]
    ix=[r.u() if x else 0 for x in ns]
    out=[]
    for x,i in zip(ns,ix):
        if not x:out.append(0)
        else:
            assert odd%ds[i]==0
            out.append((x*(odd//ds[i]))<<r.u())
    return out
m,n,qo,od=[r.u() for _ in range(4)]
assert (m,n)==(247,237)
flatO=reduced(m*(m+1)//2,od)
OO=[[0]*m for _ in range(m)];k=0
for i in range(m):
    for j in range(i,m):OO[i][j]=OO[j][i]=flatO[k];k+=1
# transform and Lint, raw word registry
ef,nlin=r.u(),r.u()
for i in range(nlin):
    for _ in range(i+2):r.ent()
nsd=r.u()
for _ in range(nsd):r.ent()
mode,grid,dl=r.u(),r.u(),r.u();nw=r.u();r.skip(nw);r.skip(r.u())
raw_words=[word() for _ in range(m)];raw_index={w:i for i,w in enumerate(raw_words)}
assert len(raw_index)==m
for _ in range(n):
    skipword();r.u();r.z()
    if r.u():
        r.u();r.u()
        for _ in range(r.u()):r.u();r.ent()
shift,pm,fmode,nf=[r.u() for _ in range(4)]
if fmode==1:
    dims=[(r.u(),r.u()) for _ in range(nf)]
    r.skip(sum(c for w,c in dims))
else:
    for _ in range(nf):
        r.u();c=r.u()
        for __ in range(c):r.z()
# block tables
for _ in range(r.u()):
    wm=r.u()
    if wm<255:r.u()
    else:
        r.skip(2*r.u())
        for _ in range(r.u()):
            for _ in range(r.u()):
                for _ in range(r.u()):r.u();r.z()
    for _ in range(r.u()):
        for _ in range(r.u()):r.z();skipword();skipword()
        r.skip(2*r.u())
for _ in range(r.u()):
    skipword();skipword();r.skip(4)
ntap,ql,ld=[r.u() for _ in range(3)]
assert ntap==25
flatL=reduced(ntap*m,ld)
LL=[flatL[i*m:(i+1)*m] for i in range(ntap)]
for _ in range(r.u()):skipword();skipword();r.ent()
nmode,nn=r.u(),r.u()
if nmode==0:
    r.u()
    for _ in range(nn):
        skipword();kind=r.u();r.u()
        if kind==2:r.z()
        else:r.u();r.u();r.z()
elif nmode==1:
    for _ in range(nn):
        skipword();kind=r.u();r.u();r.u()
        if kind==2:r.z();r.u()
        else:r.u();r.u()
else:raise ValueError(nmode)
k,qdd,qd=r.u(),r.u(),r.u();assert k==25
D=[[Q(0)]*k for _ in range(k)]
for i in range(k):
    for j in range(i,k):D[i][j]=D[j][i]=Q(r.z(),qdd)
assert r.i==len(tab),(r.i,len(tab))
# Build selected actual factor polynomials.
factors=[]
for i in range(26):
    if i<8:
        rr=R[i+1];v={():rr[0]} if rr[0] else {}
        v.update({(j,):rr[j+1] for j in range(8) if rr[j+1]})
    else:v={(i,):S[i-8]}
    factors.append(v)
features=factors+[ {(i,j):S[i-8]*S[j-8]} for i in range(8,12) for j in range(i,12)]
idx=[]
for f in features:
    assert all(w in raw_index for w in f),[w for w in f if w not in raw_index]
    idx.append({raw_index[w]:c for w,c in f.items()})
G=[[sum(a*b*Q(OO[i][j],od) for i,a in p.items() for j,b in q.items()) for q in idx] for p in idx]
assert [G[i][i] for i in range(36)]==linear+products, "Independent moment integration disagrees with packed analytic table"
assert sum(G[i][i] for i in range(36))==C
L=[[sum(c*Q(LL[t][i],ld) for i,c in p.items()) for p in idx] for t in range(k)]
# Exact LDL positivity (real detector Gram) and rational inverse.
A=[row.copy() for row in D]
for i in range(k):
    assert A[i][i]>0,("nonpositive pivot",i)
    for j in range(i+1,k):
        for h in range(i+1,k):A[j][h]-=A[j][i]*A[i][h]/A[i][i]
# independent Gauss Jordan inverse
M=[D[i]+[Q(i==j) for j in range(k)] for i in range(k)]
for i in range(k):
    j=next(j for j in range(i,k) if M[j][i]);M[i],M[j]=M[j],M[i]
    p=M[i][i];M[i]=[x/p for x in M[i]]
    for j in range(k):
        if j!=i:
            p=M[j][i];M[j]=[x-p*y for x,y in zip(M[j],M[i])]
inv=[x[k:] for x in M]
P=[[sum(L[t][i]*inv[t][u]*L[u][j] for t in range(k) for u in range(k)) for j in range(36)] for i in range(36)]
res=[[G[i][j]-P[i][j] for j in range(36)] for i in range(36)]
for i in range(36):assert res[i][i]>=0
T=sum(res[i][i] for i in range(36))
print("PACKET EXACT independent moment integrals match all 36 diagonals")
print("detector projection trace",float(C-T),"remaining multiple budget",float(T))
print("residual diag",[float(res[i][i]) for i in range(36)])
Path("detector_projection.json").write_text(json.dumps({"budget":str(T),"budget_float":float(T),"total":str(C),"G":[[str(x) for x in row] for row in G],"projected":[[str(x) for x in row] for row in P],"residual":[[str(x) for x in row] for row in res]},indent=2))
