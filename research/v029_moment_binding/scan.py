"""Shared conjugate and 4x4 Hermitian constraints on the actual loc2 row factors.
Finite diagnostic, not a proof of an asymptotic fraction."""
import sys, urllib.request, re, json, math
from pathlib import Path
import numpy as np
from scipy.linalg import lstsq
sys.path.insert(0,str(Path(__file__).parent.parent/"v029_joint_neighborhood"))
from check import packet, read_factors, URL
with urllib.request.urlopen(URL,timeout=90) as f:s=f.read().decode()
src,_=packet(s,"text",True);raw,_=packet(s,"bits",False);tab,_=packet(s,"tables",True)
loc=next(x for x in src.decode().split(chr(30)) if x.startswith("section Src_Distinct67_WPF_Data_Rowsloc2"))
refs={int(i):int(j) for i,j in re.findall(r"def loc2_r(\d+) : Nat := §(\d+)§",loc)}
groups=[]
for lo,a,b,rowtext in re.findall(r"⟨\(nat_lit (\d+)\), \[⟨false, \(nat_lit (\d+)\), \(nat_lit (\d+)\)⟩\], \[([^\]]+)\]⟩",loc):
    rr=[int(i) for i in re.findall(r"loc2_r(\d+)",rowtext)]
    if rr:groups.append((int(lo),int(a),int(b),rr))
assert len(groups)==69
A,wid,meta=read_factors(tab,raw,refs[0]-5,refs[719]-5)
F=A.astype(float)/2**32; W=np.array(wid)/40
def index(n):
    k=0
    while n>1 and n%257==0:k+=1;n//=257
    assert n==1
    return k
keys=[(index(a) if a else -1,index(b) if b else -1) for _,a,b,_ in groups]
assert keys[0]==(-1,-1)
assert set(keys[1:])==set([(i,-1) for i in range(26)]+[(-1,i) for i in range(26)]+[(i,j) for i in range(8,12) for j in range(8,12)])
# 52 real linear coordinates + Hermitian 4x4: 4 diag and 6 complex off-diags.
cols=[]
def col(items):
    v=np.zeros(69,dtype=complex)
    for k,j in items:v[keys.index(k)]=j
    cols.append(v)
for i in range(26):
    col([((i,-1),1),((-1,i),1)])
    col([((i,-1),1j),((-1,i),-1j)])
for i in range(8,12):col([((i,i),1)])
for i in range(8,12):
    for j in range(i+1,12):
        col([((i,j),1),((j,i),1)])
        col([((i,j),1j),((j,i),-1j)])
B=np.stack(cols,axis=1);assert B.shape==(69,68)
def mat(x):
    v=W.astype(complex) if x==0 else np.exp(1j*np.pi*W*x)*W*np.sinc(W*x)
    return np.stack([v[lo:lo+len(rr)]@F[rr] for lo,_,_,rr in groups],axis=1)
def complex_fit(xs,weights):
    C=np.concatenate([math.sqrt(w)*mat(x) for x,w in zip(xs,weights)],axis=0)
    z=lstsq(C[:,1:],-C[:,0],cond=1e-10)[0]
    return np.linalg.norm(C[:,0]+C[:,1:]@z)**2
def realfit(xs,weights,full=False):
    C=np.concatenate([math.sqrt(w)*mat(x) for x,w in zip(xs,weights)],axis=0)
    CB=C@B;b=np.concatenate([C[:,0].real,C[:,0].imag])
    M=np.concatenate([CB.real,CB.imag],axis=0)
    z=lstsq(M,-b,cond=1e-10)[0]
    R=float(np.linalg.norm(b+M@z)**2)
    if full:return C,z,M,b
    return R
def sdpfit(xs,weights):
    import cvxpy as cp
    C,z,M,b=realfit(xs,weights,True)
    p=cp.Variable(68)
    z4=cp.reshape(p[16:24],(4,2),order="C")[:,0]+1j*cp.reshape(p[16:24],(4,2),order="C")[:,1]
    Q=cp.diag(p[52:56]); k=56
    for i in range(4):
        for j in range(i+1,4):
            E=np.zeros((4,4)); E[i,j]=1
            Q=Q+p[k]*(E+E.T)+1j*p[k+1]*(E-E.T);k+=2
    P=cp.bmat([[np.ones((1,1)),cp.reshape(cp.conj(z4),(1,4),order="C")],[cp.reshape(z4,(4,1),order="C"),Q]])
    prob=cp.Problem(cp.Minimize(cp.sum_squares(b+M@p)),[P >> 0])
    try:prob.solve(solver="CLARABEL",max_iter=150,tol_gap_abs=1e-10,tol_feas=1e-9,tol_gap_rel=1e-8)
    except Exception:prob.solve(solver="SCS",eps=1e-6,max_iters=5000)
    return {"objective":prob.value,"status":prob.status,"p":None if p.value is None else p.value.tolist(),"min_eig":None if P.value is None else float(np.min(np.linalg.eigvalsh(P.value)))}
if __name__=='__main__':
    out=[]
    for x in np.linspace(.05,24,480):
        co=complex_fit([float(x)],[1]);re=realfit([float(x)],[1])
        out.append({"x":float(x),"complex":float(co),"hermitian":re})
    g=1/.14156
    cases={
    "one_1":[1.],"one_3":[3.],"one_7":[7.],"one_10":[10.],"one_20":[20.],"two_double":[-g,g],"four_double":[-2*g,-g,g,2*g],"mixed":[-g,-3,-2,-1,1,2,3,g],"close":[-.4,.4],"asymmetric":[-.4,1.3,4,10]}
    results={}
    for k,xs in cases.items():
        weights=[2 if abs(abs(x)-g)<1e-8 or abs(abs(x)-2*g)<1e-8 else 1 for x in xs]
        a=complex_fit(xs,weights);b=realfit(xs,weights)
        c=sdpfit(xs,weights)
        results[k]={"gaps":xs,"complex":float(a),"hermitian":b,"psd":c}
        print(k,"complex",a,"hermitian",b,"psd",c["objective"],"status",c["status"],"min_eig",c["min_eig"])
    print("grid median",np.median([r["hermitian"] for r in out]),"complex",np.median([r["complex"] for r in out]))
    print("grid ratios",[(x["x"],x["hermitian"],x["complex"]) for x in out[::40]])
    Path("moment_binding_results.json").write_text(json.dumps({"key_order":keys,"grid":out,"cases":results},indent=2))
    