#!/usr/bin/env python3
"""V029 actual-coefficient campaign. All forced multiplicities are counterfactual.
No claim of a numerical or asymptotic result about real double zeros."""
import argparse, gzip, hashlib, json, math, re, sys, urllib.request
from pathlib import Path
import numpy as np
from scipy.optimize import minimize
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"v029_joint_neighborhood"))
import check as origcheck

BASE="https://www-users.cse.umn.edu/~odlyzko/zeta_tables/"
def fetch(url):
    with urllib.request.urlopen(url,timeout=60) as f:return f.read()
def source():
    original=fetch(origcheck.URL);t=original.decode("utf8")
    src,p=origcheck.packet(t,"text",True);raw,q=origcheck.packet(t,"bits",False);tab,r=origcheck.packet(t,"tables",True)
    ch=src.decode("utf8").split(chr(30))
    loc=next(x for x in ch if x.startswith("section Src_Distinct67_WPF_Data_Rowsloc2"))
    refs={int(i):int(j) for i,j in re.findall(r"def loc2_r(\d+) : Nat := §(\d+)§",loc)}
    assert list(refs)==list(range(720))
    groups=[]
    for lo,a,b,rowtext in re.findall(r"⟨\(nat_lit (\d+)\), \[⟨false, \(nat_lit (\d+)\), \(nat_lit (\d+)\)⟩\], \[([^\]]+)\]⟩",loc):
        rr=[int(i) for i in re.findall(r"loc2_r(\d+)",rowtext)]
        if rr:groups.append((int(lo),int(a),int(b),rr))
    A,wid,meta=origcheck.read_factors(tab,raw,refs[0]-5,refs[719]-5)
    assert A.shape==(720,104) and len(groups)==69 and sorted(wid)==list(range(1,41))
    table=next(x for x in ch if x.startswith("section Src_Distinct67_WPF_Data_Tables"))
    dl=int(re.search(r"def DL : Nat := \(nat_lit (\d+)\)",table)[1]);sl=int(re.search(r"def Sloc : Nat := \(nat_lit (\d+)\)",table)[1])
    assert dl*2**64==sl
    ranks=[origcheck.rank(A),origcheck.rank(A[40:]),origcheck.rank(A[[j for j,w in enumerate(wid) if w%2]])]
    assert ranks==[104,104,20]
    F=np.zeros((40,69,104))
    for k,(lo,a,b,rr) in enumerate(groups):F[lo:lo+len(rr),k,:]=A[rr]/2**32
    return F.reshape(40,-1).astype(complex),np.array(wid)/40,{"sha256":hashlib.sha256(original).hexdigest(),"packet_checks":[p,q,r],"ranks":ranks}

def columns(xs,F,W):
    xs=np.asarray(xs)
    v= W[None,:]*np.sinc(xs[:,None]*W[None,:])*np.exp(1j*np.pi*xs[:,None]*W[None,:])
    return (v@F).reshape(len(xs),69,104).transpose(0,2,1)
def res(C,weights):
    C=(C*np.sqrt(weights)[:,None,None]).reshape(-1,69)
    # SVD of original matrix, not a normal-equation estimate.
    rhs=C[:,0];Z=C[:,1:]
    coeff,_,_,_=np.linalg.lstsq(Z,rhs,rcond=1e-10)
    return float(np.linalg.norm(rhs-Z@coeff)**2)
def compare(xs,w,F,W):
    if not len(xs):return {"n":0,"phase22":False,"phase_sep22":False,"joint10":0.0,"joint25":0.0,"separate10":0.0}
    C=columns(xs,F,W)
    ii=np.abs(xs)<=10
    j25=res(C,w);j10=res(C[ii],w[ii]) if ii.any() else 0.
    # A separate minimum is only computed for the smaller radius.
    sep=sum(res(C[k:k+1],w[k:k+1]) for k in np.flatnonzero(ii))
    assert j10+1e-10>=sep and j25+1e-10>=j10
    phase=np.sort((xs+20)%40);phase=phase[(phase>=.125)&(phase<=39.875)]
    # Greedy explicit separated subset by at least .25 units; wrap gap >=.25.
    chosen=[]
    for x in phase:
        if not chosen or x-chosen[-1]>=.25:chosen.append(x)
    return {"n":len(xs),"phase22":len(np.unique(np.round((xs+20)%40,10)))>=22,
            "phase_sep22":len(chosen)>=22,"joint10":j10,"joint25":j25,"separate10":sep}
def summary(rows):
    out={"count":len(rows)}
    for k in ("n","phase22","phase_sep22","joint10","joint25","separate10"):
        a=np.array([r[k] for r in rows],dtype=float)
        out[k]={"mean":float(a.mean()),"min":float(a.min()),"p01":float(np.quantile(a,.01)),
          "p10":float(np.quantile(a,.1)),"median":float(np.median(a)),"max":float(a.max())}
    return out
def data_set(name):
    if name=="zeros1":
        try: raw=fetch(BASE+"zeros1.gz");b=gzip.decompress(raw);url=BASE+"zeros1.gz"
        except Exception: raw=b=fetch(BASE+"zeros1");url=BASE+"zeros1"
        off=0;n=100000
    else:
        raw=b=fetch(BASE+name);url=BASE+name
        off={"zeros3":267653395647,"zeros4":144176897509546973000,"zeros5":1370919909931995300000}[name];n=10000
    vals=[float(s) for s in b.decode("ascii").splitlines() if re.fullmatch(r"\s*\d+\.\d+\s*",s)]
    a=np.array(vals);assert len(a)==n and np.all(np.diff(a)>0),(name,len(a))
    if off==0:
        u=(a*np.log(a/(2*np.pi))-a)/(2*np.pi)
    else:
        # Keep small offsets; never subtract rounded huge ordinates.
        u=a*(math.log(off/(2*math.pi))/(2*math.pi))
    u-=u[0]
    return u,{"url":url,"sha256":hashlib.sha256(raw).hexdigest(),"count":n,"offset":str(off),
        "data_accuracy_note":"zeros4/5 author says probably within 1e-6, not guaranteed"}
def merge(x,mode,rng):
    n=len(x);target=math.ceil(.1421*n)
    idx=np.arange(n-1);gap=np.diff(x)
    if mode=="smallest":order=np.argsort(gap)
    elif mode=="largest":order=np.argsort(-gap)
    elif mode=="random":order=rng.permutation(idx)
    elif mode=="periodic":order=np.lexsort((idx,np.abs((idx%7)-3)))
    elif mode=="clustered":order=np.lexsort((gap,(idx//500)%4))
    elif mode=="phase":order=np.argsort(np.minimum((x[:-1]+x[1:])/2%20,20-(x[:-1]+x[1:])/2%20))
    else:raise ValueError(mode)
    used=np.zeros(n,dtype=bool);take=np.zeros(n,dtype=bool)
    taken=0
    for i in order:
        if not used[i] and not used[i+1]:
            used[i:i+2]=True;take[i]=True;taken+=1
            if taken>=target:break
    assert take.sum()==target
    y=x.copy();y[:-1]=np.where(take[:-1],(x[:-1]+x[1:])/2,x[:-1])
    ww=np.where(take,2,1);keep=np.ones(n,dtype=bool);keep[1:]=~take[:-1]
    y=y[keep];ww=ww[keep];assert ww.sum()==n and np.all(np.diff(y)>0)
    return y,ww
def phase_population(x,idx):
    # On every selected site, count nearby phase representatives and an explicit separated subset.
    counts=[];sep=[]
    for i in idx:
        l=np.searchsorted(x,x[i]-20);r=np.searchsorted(x,x[i]+20)
        y=x[l:r]-x[i];y=y[y!=0]
        phase=np.sort((y+20)%40);phase=phase[(phase>=.125)&(phase<=39.875)]
        c=0;last=-1.
        for p in phase:
            if p-last>=.25:c+=1;last=p
        counts.append(len(phase));sep.append(c)
    return {"eligible_centers":len(idx),"fraction_22_count":float(np.mean(np.array(counts)>=22)),
        "fraction_22_greedy_separated":float(np.mean(np.array(sep)>=22)),
        "median_greedy":float(np.median(sep))}
def energy(x,w,R=50):
    # Truncated positive pair sum per counted zero; no tail completion.
    n=w.sum();alphas=np.array([.25,.5,.75,1.]);b=float(np.sum(w*w)/n);E=np.zeros(4)+b
    for j in range(1,len(x)):
        gap=x[j:]-x[:-j];keep=gap<=R
        if not keep.any():break
        d=gap[keep];m=(w[j:]*w[:-j])[keep]
        E += 2*(np.sinc(d[:,None]*alphas[None,:])**2).T@m/n
    # Expected full short-law value of normalized sinc² kernel.
    return {"B":b,"alphas":alphas.tolist(),"truncated_pair":E.tolist(),
            "short_law_full":(1/alphas+alphas/3).tolist(),"radius":R}
def choose_centers(x,idx,k,rng):
    ii=idx[(x[idx]>=x[0]+25)&(x[idx]<=x[-1]-25)]
    if not len(ii):raise ValueError("no interior")
    # stratify across ordered centers; one per stratum, deterministic seed.
    if len(ii)>k:
        ii=np.array([a[rng.integers(len(a))] for a in np.array_split(ii,k)])
    return ii
def real_campaign(name,F,W,seed):
    rng=np.random.default_rng(seed);x,info=data_set(name);out={}
    for mode in ["original","smallest","largest","random","periodic","clustered","phase"]:
        if mode=="original":y=x;w=np.ones(len(x),dtype=int);idx=np.arange(len(x))
        else:y,w=merge(x,mode,rng);idx=np.flatnonzero(w==2)
        eligible=idx[(y[idx]>=y[0]+25)&(y[idx]<=y[-1]-25)]
        pop=phase_population(y,eligible)
        ii=choose_centers(y,idx,160,rng);rows=[]
        for i in ii:
            lo=np.searchsorted(y,y[i]-25);hi=np.searchsorted(y,y[i]+25,side="right")
            js=np.arange(lo,hi);js=js[js!=i]
            row=compare(y[js]-y[i],w[js],F,W);row["site_index"]=int(i);rows.append(row)
        s=summary(rows);s["counted_simple_fraction"]=float(np.sum(w==1)/w.sum())
        s["counterfactual_slack25_if_mean_representative"]=float(np.sum(w[idx])/w.sum()*s["joint25"]["mean"]) if mode!="original" else None
        out[mode]={"summary":s,"population_phase":pop,"energy":energy(y,w),"rows":rows}
        print(name,mode,len(rows),"joint25 mean",s["joint25"]["mean"],"B",out[mode]["energy"]["B"],flush=True)
    return {"dataset":info,"modes":out}

def periodic_spectral(x,w,L):
    k=np.arange(1,int(L)+1);v=2j*np.pi*k[:,None]*x[None,:]/L
    S=np.exp(v)@w
    vals=abs(S)**2/L**2
    bins=np.minimum(9,np.floor((k/L-1e-12)*10).astype(int))
    mass=np.bincount(bins,weights=vals,minlength=10)
    target=(np.arange(1,11)**2-np.arange(10)**2)/200.
    return k,vals,mass,target
def spectral_loss(x,w,L):
    k=np.arange(1,int(L)+1);Z=np.exp(2j*np.pi*k[:,None]*x[None,:]/L);S=Z@w
    vals=abs(S)**2/L**2
    bins=np.minimum(9,np.floor((k/L-1e-12)*10).astype(int))
    mass=np.bincount(bins,weights=vals,minlength=10)
    target=(np.arange(1,11)**2-np.arange(10)**2)/200.
    err=(mass-target)/target
    J=np.sum(err**2)/10.
    # derivative of each |S_k|², then aggregate.
    v=2*np.real(np.conj(S)[:,None]*Z*(2j*np.pi*k[:,None]/L)*w[None,:])/L**2
    grad=(2/10.)*((err/target)[bins]@v)
    return float(J),grad
def periodic_centers(x,w,L,F,W):
    rows=[]
    for i in np.flatnonzero(w==2):
        gaps=(x-x[i]+L/2)%L-L/2
        ok=(np.abs(gaps)<=25)&(np.arange(len(x))!=i)
        row=compare(gaps[ok],w[ok],F,W);row["site_index"]=int(i);rows.append(row)
    s=summary(rows);s["slack25_over_all_counted_zeros"]=float(np.sum(w==2)*2/w.sum()*s["joint25"]["mean"])
    return s,rows
def periodic_campaign(shard,F,W,seed):
    rng=np.random.default_rng(seed);L=169;D=24;n=L-D
    result=[]
    for j in range(10):
        mode=["random","balanced","clustered","alternating","phase"][j%5]
        if mode=="random":where=rng.choice(n,D,replace=False)
        elif mode=="balanced":where=(np.arange(D)*n//D+rng.integers(n))%n
        elif mode=="clustered":where=(np.arange(D)+rng.integers(n))%n
        elif mode=="alternating":where=(2*np.arange(D)+rng.integers(n))%n
        else:where=np.argsort(np.abs((np.arange(n)*L/n)%20-10))[:D]
        w=np.ones(n,dtype=int);w[where]=2
        assert w.sum()==L
        # Initial midpoint of each counted cell; allow moving each site
        # within 0.48 of its own counted cell, hence no crossings.
        x0=np.cumsum(w)-w/2.
        init=x0+rng.uniform(-.35,.35,n)*w
        bounds=[(x-.48*wi,x+.48*wi) for x,wi in zip(x0,w)]
        before=spectral_loss(init,w,L)[0]
        opt=minimize(spectral_loss,init,args=(w,L),jac=True,method="L-BFGS-B",bounds=bounds,
                     options={"maxiter":250,"ftol":1e-12,"gtol":1e-8})
        x=opt.x;after=spectral_loss(x,w,L)[0]
        assert after<=before+1e-9 and np.all(np.diff(x)>0)
        k,vals,mass,target=periodic_spectral(x,w,L)
        # Exact periodic Fourier formula, numerically evaluated (not an exact arithmetic certificate).
        alphas=np.array([.25,.5,.75,1.])
        e=1/alphas+2*np.maximum(alphas[:,None]-k[None,:]/L,0)@vals/alphas**2
        s,rows=periodic_centers(x,w,L,F,W)
        s0,_=periodic_centers(init,w,L,F,W)
        rec={"mode":mode,"seed":seed,"B":float(np.sum(w*w)/L),"simple":float(np.sum(w==1)/L),
          "distinct":len(w)/L,"before_spectral_loss":before,"after_spectral_loss":after,"iters":int(opt.nit),
          "bins":mass.tolist(),"target_bins":target.tolist(),"pair_energy":e.tolist(),
          "predicted_short_law":(1/alphas+alphas/3).tolist(),"initial":s0,"optimized":s,"rows":rows,
          "positions":x.tolist(),"multiplicities":w.tolist()}
        result.append(rec)
        print("periodic",shard,j,mode,"spectral",before,after,"slack",s["slack25_over_all_counted_zeros"],flush=True)
    return {"period":L,"double_sites":D,"models":result}
def main():
    p=argparse.ArgumentParser();p.add_argument("--case",required=True);p.add_argument("--out",required=True,type=Path);args=p.parse_args()
    F,W,meta=source()
    if args.case.startswith("zeros"):
        r=real_campaign(args.case,F,W,20261229+int(args.case[-1]))
    else:r=periodic_campaign(args.case,F,W,20261300+int(args.case[-1]))
    out={"case":args.case,"source":meta,"scope":"Synthetic multiplicities and finite observations, not proof of actual double-zero positions or asymptotic estimates.","result":r}
    args.out.write_text(json.dumps(out,indent=2)+"\n")
    print("PASS campaign "+args.case,flush=True)
if __name__=="__main__":main()
