#!/usr/bin/env python3
"""Independent reproduction of the public, packed Knausgard 29 Dec certificate.
No Lean compilation, no claim of a bound on actual zero neighborhoods."""
import argparse, hashlib, json, lzma, math, re, urllib.request
from fractions import Fraction as Q
from pathlib import Path
import numpy as np

PIN = "6c5798669c947e9f76fda4c888e5a3658e4a00c4"
URL = f"https://raw.githubusercontent.com/josusanmartin/riemann/{PIN}/submissions/knausgard-rh-two-level-hats-distinct/proof/Solution.lean"
P = 65521
assert all(P % k for k in range(2, math.isqrt(P)+1))
def fnv(b):
    h = 2166136261
    for v in b: h = ((h ^ v) * 16777619) & 0xffffffff
    return h
def packet(text, name, compressed):
    lines = text.splitlines()
    start = next(i for i,l in enumerate(lines) if l.startswith("#board_"+name+" "))
    _, n, expected = lines[start].split()
    n, expected = int(n), int(expected)
    data = []
    for line in lines[start+1:]:
        if not (line.startswith('"') and line.endswith('"')): break
        data.append(line[1:-1])
    s = "".join(data).encode("ascii")
    assert len(s)%16 == 0
    packed = bytearray()
    for i in range(0,len(s),16):
        v=0
        for c in s[i:i+16]:
            v = 93*v + c-32-(c>34)-(c>92)
        packed.extend(v.to_bytes(13,"little"))
    if compressed:
        d=lzma.LZMADecompressor(format=lzma.FORMAT_RAW, filters=[{
            "id":lzma.FILTER_LZMA1,"dict_size":1<<25,"lc":4,"lp":0,"pb":0}])
        b=d.decompress(bytes(packed),max_length=n)
    else: b=bytes(packed[:n])
    assert len(b)==n and fnv(b)==expected, (name,len(b),fnv(b),expected)
    return b, {"bytes":n,"fnv32":expected}
class Read:
    def __init__(self,b): self.b=b;self.i=0
    def u(self):
        n=s=0
        while True:
            x=self.b[self.i];self.i+=1;n |= (x&127)<<s
            if x<128:return n
            s+=7
    def z(self):
        n=self.u();return n//2 if n%2==0 else -1-n//2
    def skip(self,n):
        for _ in range(n):self.u()
    def ent(self):return self.z(),self.u()
def read_factors(buf,raw,start,end):
    r=Read(buf);m,n,qo,od=[r.u() for _ in range(4)]
    r.skip(r.u())
    nz=sum(r.z()!=0 for _ in range(m*(m+1)//2))
    r.skip(2*nz)
    ef,nlin=r.u(),r.u()
    for i in range(nlin):
        for _ in range(i+2):r.ent()
    nsd=r.u()
    for _ in range(nsd):r.ent()
    mode,grid,dl=r.u(),r.u(),r.u()
    nw=r.u();wid=[r.u() for _ in range(nw)]
    ng=r.u();r.skip(ng)
    assert (m,n,mode,grid,nw)==(247,237,2,40,40)
    for _ in range(m):r.skip(r.u())
    for _ in range(n):
        r.skip(r.u());r.u();r.z()
        if r.u():
            r.u();r.u()
            for _ in range(r.u()):r.u();r.ent()
    shift,pm,fmode,nf=[r.u() for _ in range(4)]
    assert (shift,fmode,nf)==(0,1,2048)
    dims=[(r.u(),r.u()) for _ in range(nf)]
    bit=0
    def readbits(k):
        nonlocal bit
        val=0;s=0
        while k:
            off=bit&7;t=min(8-off,k)
            val |= ((raw[bit>>3]>>off)&((1<<t)-1))<<s
            bit+=t;s+=t;k-=t
        return val
    out=[]
    for i,(w,c) in enumerate(dims):
        vals=[]
        for _ in range(c):
            bl=r.u();v=0
            if bl:
                q=readbits(bl);v=(1<<(bl-1))|(q>>1)
                if q&1:v=-v
            if start<=i<=end:vals.append(v)
        if start<=i<=end:out.append(vals+[0]*(w-c))
    assert (bit+7)//8==len(raw)
    return np.array(out,dtype=np.int64),wid,{"grid":grid,"raw_coordinates":m,
        "moment_coordinates":n,"transform_scale":ef,"factor_count":nf,"window_letters":ng}
def rank(A):
    M=np.array(A,dtype=np.int64)%P
    r=0
    for c in range(M.shape[1]):
        k=np.flatnonzero(M[r:,c])
        if not len(k):continue
        k=int(k[0])+r;M[[r,k]]=M[[k,r]]
        M[r,c:]=M[r,c:]*pow(int(M[r,c]),-1,P)%P
        M[r+1:,c:]=(M[r+1:,c:]-M[r+1:,c,None]*M[None,r,c:])%P
        r+=1
        if r==M.shape[0]:break
    return r
def inverse_trace_lower(a):
    # G=A A^T / 2^64, exact 20x20 Gauss-Jordan in Q.
    rows=a.tolist();n=len(rows)
    M=[[Q(sum(x*y for x,y in zip(rows[i],rows[j])),2**64) for j in range(n)]
        +[Q(i==j) for j in range(n)] for i in range(n)]
    for k in range(n):
        j=next(j for j in range(k,n) if M[j][k])
        M[k],M[j]=M[j],M[k];t=M[k][k];M[k]=[x/t for x in M[k]]
        for j in range(n):
            if j==k:continue
            t=M[j][k]
            if t:M[j]=[x-t*y for x,y in zip(M[j],M[k])]
    trace=sum(M[i][n+i] for i in range(n))
    assert trace>0
    return 1/trace
def finite_pack():
    d=Q(3539,25000)
    p=Q(49,121)*d**3*sum(1/(j+d)**2 for j in [1,2])
    assert p==Q(81576599561548516699,72063826118780526112500)
    assert p>Q(113,100000)
    return str(p),float(p)
def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--source",type=Path)
    parser.add_argument("--out",type=Path,default=Path("result.json"))
    args=parser.parse_args()
    if args.source: original=args.source.read_bytes()
    else:
        with urllib.request.urlopen(URL,timeout=60) as f:original=f.read()
    code=original.decode("utf8")
    src,p1=packet(code,"text",True);raw,p2=packet(code,"bits",False);tab,p3=packet(code,"tables",True)
    ch=src.decode("utf8").split(chr(30))
    loc=next(x for x in ch if x.startswith("section Src_Distinct67_WPF_Data_Rowsloc2"))
    refs={int(i):int(j) for i,j in re.findall(r"def loc2_r(\d+) : Nat := §(\d+)§",loc)}
    assert list(refs)==list(range(720))
    assert [refs[i] for i in range(720)]==list(range(1070,1790))
    groups=[]
    for lo,a,b,rowtext in re.findall(r"⟨\(nat_lit (\d+)\), \[⟨false, \(nat_lit (\d+)\), \(nat_lit (\d+)\)⟩\], \[([^\]]+)\]⟩",loc):
        rr=[int(i) for i in re.findall(r"loc2_r(\d+)",rowtext)]
        if rr:groups.append((int(lo),int(a),int(b),rr))
    assert len(groups)==69 and groups[0]==(0,0,0,list(range(40)))
    assert [i for g in groups for i in g[3]]==list(range(720))
    assert len({(a,b) for _,a,b,_ in groups})==69
    # table catalog has 5 entries before factor rows.
    A,wid,meta=read_factors(tab,raw,refs[0]-5,refs[719]-5)
    assert A.shape==(720,104)
    assert sorted(wid)==list(range(1,41))
    assert all(wid[lo+j]%2==0 for lo,_,_,rr in groups[1:] for j in range(len(rr)))
    odd=[j for j,w in enumerate(wid) if w%2]
    assert len(odd)==20
    # exactly original scale: lVec² = DL / Sloc = 2^-64.
    table_text=next(x for x in ch if x.startswith("section Src_Distinct67_WPF_Data_Tables"))
    dl=int(re.search(r"def DL : Nat := \(nat_lit (\d+)\)",table_text)[1])
    sloc=int(re.search(r"def Sloc : Nat := \(nat_lit (\d+)\)",table_text)[1])
    assert dl*2**64==sloc
    ranks={"all":rank(A),"nonconstant":rank(A[40:]),"constant":rank(A[:40]),"odd":rank(A[odd])}
    assert ranks=={"all":104,"nonconstant":104,"constant":40,"odd":20}
    lb=inverse_trace_lower(A[odd])
    print("Ranks",ranks,"exact positive Gram lambda lower",float(lb))
    F=A.astype(float)/2**32
    W=np.array(wid,dtype=float)/40
    def mat(x):
        if x==0: v=W.astype(complex)
        else:v=np.exp(1j*np.pi*W*x)*W*np.sinc(W*x)
        return np.stack([v[lo:lo+len(rr)]@F[rr] for lo,_,_,rr in groups],axis=1)
    def joint(xs,weights=None):
        xs=list(xs);weights=[1]*len(xs) if weights is None else list(weights)
        C=np.concatenate([math.sqrt(w)*mat(x) for x,w in zip(xs,weights)],axis=0)
        rhs=C[:,0];Z=C[:,1:]
        coeff,res,rnk,sv=np.linalg.lstsq(Z,rhs,rcond=1e-10)
        r=float(np.linalg.norm(rhs-Z@coeff)**2)
        return r,int(rnk)
    def test(xs,weights=None):
        weights=[1]*len(xs) if weights is None else list(weights)
        j,rnk=joint(xs,weights)
        sep=sum(joint([x],[w])[0] for x,w in zip(xs,weights))
        assert j+1e-11>=sep
        return {"gaps":list(xs),"weights":weights,"joint":j,"separate":sep,"rank":rnk,
            "ratio":j/sep if sep>1e-26 else None}
    g=1/.14156
    cases={
      "near_equal_two":test([-g,g]),
      "near_equal_four":test([-2*g,-g,g,2*g]),
      "near_equal_six":test([-3*g,-2*g,-g,g,2*g,3*g]),
      "four_double_weighted":test([-2*g,-g,g,2*g],[2]*4),
      "mixed":test([-g,.5,1.5,2.5,g],[2,1,1,1,2]),
      "mixed2":test([-g,-3,-2,-1,1,2,3,g],[2,1,1,1,1,1,1,2]),
      "alias_exact":test([-8,12]),
      "period_degenerate":test([40,80]),
    }
    assert abs(cases["near_equal_four"]["joint"]-8.88824071776489e-5)<1e-9
    assert cases["period_degenerate"]["joint"]<1e-25
    rng=np.random.default_rng(20261229)
    samples=[]
    for _ in range(32):
        # two gaps on each side, varying independently in positive range.
        q=rng.uniform(.25,14.0,4)
        xs=[-q[0]-q[1],-q[0],q[2],q[2]+q[3]]
        samples.append(test(xs,[2]*4))
    # Phase separation conditional lower. V is first 22 monomials,
    # use a unit vector orthogonal to the span of even evaluations.
    phase_cases={}
    for label,xx in {
        "regular_22":np.arange(22)*40/22-19.7,
        "irregular_22":np.linspace(-18,18,22)+rng.uniform(-.2,.2,22),
        "clustered_22":np.linspace(1,1.001,22),
    }.items():
        z=np.exp(2j*np.pi*xx/40)
        # min phase distance for all pairs
        dist=np.abs(z[:,None]-z[None,:]);np.fill_diagonal(dist,np.inf)
        V=z[:,None]**np.arange(22)
        sig=float(np.linalg.svd(V,compute_uv=False)[-1])
        j,rnk=joint(xx)
        # Formula uses exact lower for odd matrix, numerical sigma and L.
        # It is a numerical diagnostic, not interval-certified.
        conditional=float(lb)*sig**2/(4*math.pi**2*max(abs(xx))**2)
        assert j+1e-10>=conditional
        phase_cases[label]={"min_phase_chord":float(dist.min()),"V_sigma_min":sig,
            "conditional_numerical_lower":conditional,"actual_joint_relaxation":j,
            "rnk":rnk}
    pack,pval=finite_pack()
    report={"scope":"Pinned public certificate coefficients; synthetic neighborhoods, not actual zero distributions or new zero bounds.",
        "source":URL,"source_sha256":hashlib.sha256(original).hexdigest(),
        "packet_checks": {"text":p1,"bits":p2,"tables":p3}, "metadata":meta,
        "ranks_mod_65521":ranks,"odd_gram_eigenvalue_lower_exact":str(lb),
        "odd_gram_eigenvalue_lower_float":float(lb),"finite_pack_exact":pack,
        "finite_pack_float":pval, "cases":cases,"random_cases":samples,
        "phase_cases":phase_cases}
    args.out.write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps({k:report[k] for k in ["ranks_mod_65521","odd_gram_eigenvalue_lower_float","finite_pack_float","cases","phase_cases"]},indent=2))
    print("PASS: packet checks, shape, exact modular ranks, inverse-trace certificate, finite packing, joint versus separate, phase controls")
if __name__=="__main__":main()
