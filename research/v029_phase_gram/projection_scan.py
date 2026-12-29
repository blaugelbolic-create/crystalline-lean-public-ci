"""Explore smaller polynomial support by exact coefficient-space projections."""
import sys, urllib.request, re, json, math
from fractions import Fraction as Q
from pathlib import Path
sys.path.insert(0,str(Path(__file__).parent.parent/"v029_joint_neighborhood"))
from check import packet, read_factors, rank, URL
import numpy as np
with urllib.request.urlopen(URL, timeout=90) as f:s=f.read().decode()
src,_=packet(s,"text",True);raw,_=packet(s,"bits",False);tab,_=packet(s,"tables",True)
ch=src.decode().split(chr(30))
loc=next(x for x in ch if x.startswith("section Src_Distinct67_WPF_Data_Rowsloc2"))
refs={int(i):int(j) for i,j in re.findall(r"def loc2_r(\d+) : Nat := §(\d+)§",loc)}
groups=[]
for lo,a,b,rowtext in re.findall(r"⟨\(nat_lit (\d+)\), \[⟨false, \(nat_lit (\d+)\), \(nat_lit (\d+)\)⟩\], \[([^\]]+)\]⟩",loc):
    rr=[int(i) for i in re.findall(r"loc2_r(\d+)",rowtext)]
    if rr: groups.append((int(lo),int(a),int(b),rr))
assert len(groups)==69
A,wid,meta=read_factors(tab,raw,refs[0]-5,refs[719]-5)
W=np.zeros(720,dtype=int)
for lo,a,b,rr in groups:
    W[rr]=[wid[lo+j] for j in range(len(rr))]
assert np.all(W>0)
F=A.astype(float)/2**32
# Exact best certificate only if dropped rows are independent, else decline to certify.
def scan(keep):
    keep=set(keep)
    excluded=np.flatnonzero([i not in keep for i in W])
    if len(excluded)==0: return None
    r=rank(A[excluded])
    if r>=104:return None
    _,S,V=np.linalg.svd(F[excluded],full_matrices=True)
    U=V[r:]
    odd=[j for j in range(40) if W[j]%2 and W[j] in keep]
    if not odd:return None
    trace=float(np.linalg.norm(F[odd]@U.T)**2)
    if trace<1e-14:return None
    powers=[0]+sorted(keep)
    n=len(powers)
    C=sum((j-i)/30 for j in powers for i in powers if j>i)
    # variance <= n/(6L^2)+C/L; select tau=1/3 and L exactly later.
    # best relaxed bound approximately proportional trace / C.
    return {"keep":sorted(keep),"drop_count":len(excluded),"rank":r,"trace":trace,"C":C,"ratio":trace/C}
out=[]
for cap in range(2,40):
    result=scan(range(1,cap+1))
    if result:out.append(result)
# Greedy remove expensive powers in a 3-way search: prefix and arbitrary omitted rows.
for seed in range(3):
    K=set(range(1,40))
    for step in range(12):
        c=[r for k in sorted(K) if (r:=scan(K-{k}))]
        if not c:break
        c.sort(key=lambda x:x["ratio"],reverse=True)
        chosen=c[min(seed,len(c)-1)];out.append(chosen);K=set(chosen["keep"])
out.sort(key=lambda x:x["ratio"],reverse=True)
print("rows per width",[(i,int(np.sum(W==i))) for i in range(1,41)])
print(json.dumps(out[:12],indent=2))
Path("projection_scan.json").write_text(json.dumps(out,indent=2))

# Exact certificate of the selected five-row projection, independent of the scan optimizer.
keep=set(range(1,41))-{7,17,21,39,40}
excluded=np.flatnonzero([i not in keep for i in W])
assert len(excluded)==rank(A[excluded])==5
R=A[excluded].tolist(); odd=[A[j].tolist() for j in range(40) if W[j]%2 and W[j] in keep]
def dot(a,b):return sum(x*y for x,y in zip(a,b))
n=len(R);M=[[Q(dot(R[i],R[j])) for j in range(n)]+[Q(i==j) for j in range(n)] for i in range(n)]
for i in range(n):
    j=next(j for j in range(i,n) if M[j][i]); M[i],M[j]=M[j],M[i]
    x=M[i][i];M[i]=[v/x for v in M[i]]
    for j in range(n):
        if j!=i:
            x=M[j][i];M[j]=[a-x*b for a,b in zip(M[j],M[i])]
inv=[r[n:] for r in M]
trace=Q(0)
for a in odd:
    g=[dot(a,b) for b in R]
    trace+=(dot(a,a)-sum(g[i]*inv[i][j]*g[j] for i in range(n) for j in range(n)))/2**64
assert trace>0
powers=[0]+sorted(keep); L=2**17; d=Q(3539,25000); t=Q(1,3)
C=sum(Q(j-i,30) for i in powers for j in powers if j>i)
variance=Q(len(powers),6*L*L)+C/L
assert 7*variance <= ((Q(4,3)*d)*(1-t))**2
bound=d*trace/(81*L)
print("EXACT PROJECTED TRACE",str(trace),float(trace))
print("EXACT VARIANCE",str(variance),float(variance),"C",C)
print("EXACT CONDITIONAL SLACK",str(bound),float(bound))
