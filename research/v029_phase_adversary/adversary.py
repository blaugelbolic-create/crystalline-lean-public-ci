#!/usr/bin/env python3
"""Optimize the actual shared-neighbor slack under ten fixed spectral-bin equalities.
Numerical adversarial search, NOT a global optimum or admissible zeta process."""
import argparse,json,math,sys
from pathlib import Path
import numpy as np
from scipy.optimize import minimize
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"v029_neighborhood_campaign"))
import campaign as c

def constraints(x,w,L):
    k=np.arange(1,int(L)+1);Z=np.exp(2j*np.pi*k[:,None]*x[None,:]/L);S=Z@w
    vals=abs(S)**2/L**2
    bins=np.minimum(9,np.floor((k/L-1e-12)*10).astype(int))
    mass=np.bincount(bins,weights=vals,minlength=10)
    target=(np.arange(1,11)**2-np.arange(10)**2)/200.
    v=2*np.real(np.conj(S)[:,None]*Z*(2j*np.pi*k[:,None]/L)*w[None,:])/L**2
    J=np.stack([v[bins==b].sum(axis=0)/target[b] for b in range(10)])
    return (mass-target)/target,J

def constraints_full(x,w,L):
    e,J=constraints(x,w,L)
    k=np.arange(1,int(L)+1);Z=np.exp(2j*np.pi*k[:,None]*x[None,:]/L);S=Z@w
    vals=abs(S)**2/L**2
    v=2*np.real(np.conj(S)[:,None]*Z*(2j*np.pi*k[:,None]/L)*w[None,:])/L**2
    a=np.array([.25,.5,.75,1.]);K=np.maximum(a[:,None]-k[None,:]/L,0)
    target=a**3/6.
    return np.concatenate([e,(K@vals-target)/target]),np.concatenate([J,(K@v)/target[:,None]],axis=0)

def restore_near(candidate,w,L,bounds,full):
    con=constraints_full if full else constraints
    def obj(y):
        d=y-candidate
        return float(d@d/2),d
    return minimize(obj,candidate,method="SLSQP",jac=True,bounds=bounds,
        constraints=[{"type":"eq","fun":lambda y:con(y,w,L)[0],"jac":lambda y:con(y,w,L)[1]}],
        options={"maxiter":120,"ftol":1e-12,"disp":False})

def smoothed_slack(x,w,L,F,W):
    # Support [-25,25], equal to original per-neighbor weight on [-12,12].
    out=0.;grad=np.zeros_like(x)
    for i in np.flatnonzero(w==2):
        d=(x-x[i]+L/2)%L-L/2
        js=np.flatnonzero((np.abs(d)<25)&(np.arange(len(x))!=i));g=d[js]
        ax=np.abs(g);a=np.clip((ax-12)/13,0,1)
        chi=.5*(1+np.cos(np.pi*a))
        chip=np.where(ax>12,-.5*np.pi/13*np.sin(np.pi*a)*np.sign(g),0.)
        V=W[None,:]*np.sinc(g[:,None]*W[None,:])*np.exp(1j*np.pi*g[:,None]*W[None,:])
        Vp=(W[None,:]*np.exp(2j*np.pi*g[:,None]*W[None,:])-V)/g[:,None]
        C=(V@F).reshape(len(g),69,104).transpose(0,2,1)
        Cp=(Vp@F).reshape(len(g),69,104).transpose(0,2,1)
        Cw=(C*np.sqrt(w[js]*chi)[:,None,None]).reshape(-1,69)
        coef,*_=np.linalg.lstsq(Cw[:,1:],Cw[:,0],rcond=1e-10)
        u=np.concatenate(([1.+0j],-coef))
        z=C@u;zp=Cp@u
        norm=np.sum(abs(z)**2,axis=1)
        der=2*np.real(np.sum(np.conj(z)*zp,axis=1))
        scale=w[i]/w.sum()
        out+=scale*float(np.sum(w[js]*chi*norm))
        gg=scale*w[js]*(chip*norm+chi*der)
        grad[js]+=gg;grad[i]-=gg.sum()
    return out,grad

def optimize(model,F,W,shard,idx,iters):
    x=np.array(model["positions"],dtype=float);w=np.array(model["multiplicities"],dtype=int);L=int(w.sum())
    mids=np.cumsum(w)-w/2;bounds=list(zip(mids-.48*w,mids+.48*w))
    assert np.all(x>=np.array(bounds)[:,0]-1e-8) and np.all(x<=np.array(bounds)[:,1]+1e-8)
    base,g=smoothed_slack(x,w,L,F,W);h=1e-5
    errs=[]
    for j in [5,71]:
        delta=np.zeros(len(x));delta[j]=h
        fd=(smoothed_slack(x+delta,w,L,F,W)[0]-smoothed_slack(x-delta,w,L,F,W)[0])/(2*h)
        errs.append(abs(fd-g[j]))
    assert max(errs)<1e-7, ("objective gradient",errs)
    er,J=constraints(x,w,L);v=np.zeros(len(x));v[13]=h
    assert np.max(np.abs((constraints(x+v,w,L)[0]-constraints(x-v,w,L)[0])/(2*h)-J[:,13]))<1e-6
    best=[base,x.copy()];near=[base,x.copy()];hist=[]
    def obj(y):
        a,b=smoothed_slack(y,w,L,F,W);return 1000*a,1000*b
    def callback(y):
        e,_=constraints(y,w,L);s,_=smoothed_slack(y,w,L,F,W)
        ermax=float(np.max(abs(e)))
        hist.append([s,ermax])
        if ermax<=1e-5 and s<best[0]:best[:]=[s,y.copy()]
        if ermax<=.01 and s<near[0]:near[:]=[s,y.copy()]
        if len(hist)%10==0:print("iteration",shard,idx,len(hist),"smooth",s,"spectral max",ermax,flush=True)
    opt=minimize(obj,x,method="SLSQP",jac=True,bounds=bounds,
        constraints=[{"type":"eq","fun":lambda y:constraints(y,w,L)[0],
                       "jac":lambda y:constraints(y,w,L)[1]}],callback=callback,
        options={"maxiter":iters,"ftol":1e-10,"disp":False})
    callback(opt.x)
    y=best[1];e,_=constraints(y,w,L)
    assert np.max(abs(e))<=1e-5
    s,rows=c.periodic_centers(y,w,L,F,W)
    print("TARGETED",shard,idx,"mode",model["mode"],"initial smooth",base,"lowest smooth",best[0],
          "hard25",s["slack25_over_all_counted_zeros"],"bins",float(np.max(abs(e))),"iter",int(opt.nit),flush=True)
    restored=[]
    for full in [False,True]:
        con=constraints_full if full else constraints
        rt=restore_near(near[1],w,L,bounds,full)
        ermax=float(np.max(abs(con(rt.x,w,L)[0])))
        if ermax<=1e-6:
            smooth,_=smoothed_slack(rt.x,w,L,F,W)
            ss,rr=c.periodic_centers(rt.x,w,L,F,W)
            item={"full":full,"feasible":True,"near_smooth":near[0],"restored_smooth":smooth,
                  "restored_hard25":ss["slack25_over_all_counted_zeros"],"err":ermax,
                  "positions":rt.x.tolist(),"summary":ss,"rows":rr,"status":str(rt.message)}
            print("RESTORED",shard,idx,"full",full,"near",near[0],"smooth",smooth,"hard25",item["restored_hard25"],"err",ermax,flush=True)
        else:
            item={"full":full,"feasible":False,"err":ermax,"status":str(rt.message)}
            print("RESTORE_FAILED",shard,idx,full,ermax,flush=True)
        restored.append(item)
    return {"restored":restored,"mode":model["mode"],"initial_hard25":model["optimized"]["slack25_over_all_counted_zeros"],
        "initial_smooth":base,"best_smooth":best[0],"best_hard25":s["slack25_over_all_counted_zeros"],
        "bin_max_rel_error":float(np.max(abs(e))),"iterations":int(opt.nit),
        "optimizer_status":str(opt.message),"gradient_errors":errs,"trace":hist,"positions":y.tolist(),
        "multiplicities":w.tolist(),"summary":s,"rows":rows}
def main():
    p=argparse.ArgumentParser();p.add_argument("--input",required=True,type=Path);p.add_argument("--out",required=True,type=Path);p.add_argument("--iterations",type=int,default=60);a=p.parse_args()
    dat=json.loads(a.input.read_text());shard=dat["case"];models=dat["result"]["models"]
    F,W,meta=c.source()
    first=min(models,key=lambda m:m["optimized"]["slack25_over_all_counted_zeros"])
    # Second independent labeling family, not a random restart of the same model.
    second=min([m for m in models if m["mode"]!=first["mode"]],key=lambda m:m["optimized"]["slack25_over_all_counted_zeros"])
    ans=[]
    for i,m in enumerate([first,second]):ans.append(optimize(m,F,W,shard,i,a.iterations))
    a.out.write_text(json.dumps({"scope":"numerical adversarial search only, 10 spectral bins and finite support","case":shard,"meta":meta,"models":ans},indent=2)+"\n")
    print("PASS targeted "+shard,flush=True)
if __name__=="__main__":main()
