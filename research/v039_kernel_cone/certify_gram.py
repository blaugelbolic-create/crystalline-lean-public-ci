"""Exact outward-rational interval certificate for a frozen mixed-amplitude cone.
All acceptance tests are rational; floating point in inherited dual_taylor is
only used for rational witness proposing. Full source-retention theorem remains
a separate hypothesis. No claim until all 24 triple / rank / tail domains pass.
"""
from pathlib import Path
from fractions import Fraction as Q
import hashlib,io,sys,json,os,urllib.request,math
from functools import lru_cache
import argparse
ROOT=Path(os.environ.get('ZETA_SRC',Path(__file__).resolve().parents[2]))
class C:
    def __init__(self,path):
        z=json.loads(path.read_text())
        self.gam=[(tuple((Q(a),Q(w)) for a,w in k),Q(g)) for k,g in z['kernels']]
        self.A={1:Q(z['A1']),2:Q(z['A2'])};v=Q(z['V']);self.pot={(1,1):Q(0),(2,2):Q(0),(1,2):-v,(2,1):v}
        self.B=Q(z['beta0']);self.rank=list(map(Q,z['rank3']));self.tails=[(int(k),Q(b),Q(c),Q(y)) for k,b,c,y in z['tails']]
        assert all(g>=0 and all(0<a<=1 for a,w in k) for k,g in self.gam)
        assert all(self.B*6>=self.A[c]+self.pot[l,c]-self.pot[c,r] for l in (1,2) for c in (1,2) for r in (1,2))
def engine():
    sys.path.insert(0,str(ROOT/'research/v029_mixed_packing'))
    sys.path.insert(0,str(ROOT/'research/v029_moment_binding'))
    sys.path.insert(0,str(ROOT/'research/v029_joint_neighborhood'))
    from check import URL
    f=ROOT/'upstream/Solution.lean'
    if f.is_file():raw=f.read_bytes()
    else:
        with urllib.request.urlopen(URL,timeout=120) as a:raw=a.read()
    assert hashlib.sha256(raw).hexdigest()=="0da025d6566551886ec217c4c19f2c8335ae256cb6a81e5a0130c8b0d25c5784"
    opener=urllib.request.urlopen
    def pinned(url,*a,**kw):
        assert url==URL
        return io.BytesIO(raw)
    urllib.request.urlopen=pinned
    try:
        g={}
        s=(ROOT/'research/v029_mixed_packing/v035_rational_replay.py').read_text()
        exec(compile(s[:s.index('p=argparse.ArgumentParser()')],'inherited Taylor','exec'),g)
        r={}
        s=(ROOT/'research/v029_mixed_packing/v035_rank3_cert.py').read_text()
        exec(compile(s[:s.index('p=argparse.ArgumentParser()')],'inherited rank 3','exec'),r)
    finally:urllib.request.urlopen=opener
    return g,r
def install(g,r,c):
    qi=g['qi'];qadd=g['qadd'];qscale=g['qscale'];qmul=g['qmul'];qsquare=g['qsquare']
    trig=g['trig'];div=g['div'];scale=g['scale'];IP=g['IP'];enc=g['enc'];sub=g['sub'];P=g['P'];toQ=g['interval_to_q']
    @lru_cache(maxsize=512)
    def abs_moments(k):
        # Integrate the actual signed step density, not the sum of absolute
        # component weights. Piecewise constant on the positive half-axis.
        knots=sorted({Q(0)}|{a/2 for a,w in k})
        out=[Q(0),Q(0),Q(0)]
        for lo,hi in zip(knots,knots[1:]):
            mid=(lo+hi)/2
            c=abs(sum(w/a for a,w in k if mid<a/2))
            for j in range(3):out[j]+=2*c*(hi**(j+1)-lo**(j+1))/(j+1)
        return out
    @lru_cache(maxsize=16384)
    def sinc(a,t):
        if not t:return qi(1),qi(0)
        co,si=trig(a*t/2);v=div(si,scale(IP,a*t));dv=div(sub(co,v),enc(t))
        return toQ(v,P),toQ(dv,P)
    @lru_cache(maxsize=16384)
    def amplitude(k,t):
        v=qi(0);d=qi(0)
        for a,w in k:
            x,y=sinc(a,t);v=qadd(v,qscale(x,w));d=qadd(d,qscale(y,w))
        return v,d
    @lru_cache(maxsize=16384)
    def lower(k,lo,hi):
        t=(lo+hi)/2;delta=(hi-lo)/2
        v,_=amplitude(k,t)
        m=Q(0) if v[0]<=0<=v[1] else min(abs(v[0]),abs(v[1]))
        L=sum(abs(w)*min(Q(11,7)*a,1/lo+1/(3*a*lo**2)) if lo>0 else abs(w)*Q(11,7)*a for a,w in k)
        L=min(L,Q(44,7)*abs_moments(k)[1])
        return max(Q(0),m-L*delta)**2
    @lru_cache(maxsize=16384)
    def tay(k,t,delta):
        v,d=amplitude(k,t)
        # |f''| <= (pi^2/3)*sum_ij |w_i*w_j|*(a_i^2+a_j^2)
        # < 7*(sum_i|w_i|)*(sum_i|w_i|a_i^2).
        # Follows from the second moment of the signed convolution measure.
        R=Q(7,2)*sum(abs(w) for a,w in k)*sum(abs(w)*a*a for a,w in k)*delta*delta
        a0,_,a2=abs_moments(k)
        # Taylor remainder <= 4*pi^2*A0*A2*delta^2 < 40*A0*A2*delta^2,
        # because the actual absolute density is even.
        R=min(R,40*a0*a2*delta*delta)
        return qsquare(v),qscale(qmul(v,d),2),R
    g.update(Acl=c.A,Pot=c.pot,BETA=c.B,GAM=c.gam,pair_lower=lower,sinc_sq_taylor=tay)
    r.update(GAM=c.gam,pair_lower=lower,sinc_sq_taylor=tay,BC=c.rank[0],CC=c.rank[1],YC=c.rank[2],MU=Q(1,10**7))
    return lower,tay
def main():
    p=argparse.ArgumentParser()
    p.add_argument('--candidate',type=Path,required=True);p.add_argument('--mode',choices=['triple','rank','tails','smoke'],required=True)
    p.add_argument('--pattern',default='111');p.add_argument('--region',type=int,default=0);p.add_argument('--output',type=Path,required=True)
    p.add_argument('--max-checks',type=int,default=10**9);a=p.parse_args()
    c=C(a.candidate);g,r=engine();low,tay=install(g,r,c)
    minima=None;leaves=[];checks=0
    def accept(box,depth,margin):
        nonlocal minima
        assert margin>=0
        minima=margin if minima is None else min(minima,margin)
        leaves.append([list(map(str,box)),str(margin)])
    if a.mode in ('triple','smoke'):
        l,m,r0=map(int,a.pattern)
        cut=[Q(0),Q(3),Q(12)];i,j=divmod(a.region,2)
        todo=[((cut[i],cut[i+1],cut[j],cut[j+1]),0)]
        while todo:
            box,dep=todo.pop();v,ok=g['bound2'](l,m,r0,box);checks+=1
            if ok:accept(box,dep,v)
            else:
                assert dep<44,(a.pattern,a.region,box,float(v))
                x,X,y,Y=box
                if X-x>=Y-y:t=(x+X)/2;todo.extend([((t,X,y,Y),dep+1),((x,t,y,Y),dep+1)])
                else:t=(y+Y)/2;todo.extend([((x,X,t,Y),dep+1),((x,X,y,t),dep+1)])
            if checks%2000==0:print('PROGRESS',a.pattern,a.region,checks,len(leaves),len(todo),flush=True)
            if checks>=a.max_checks:
                a.output.write_text(json.dumps({'status':'partial','pattern':a.pattern,'region':a.region,'accepted':leaves,'pending':[[list(map(str,b)),dep] for b,dep in todo],'minimum_margin':str(minima),'checks':checks}))
                print('PARTIAL',a.pattern,a.region,len(leaves),len(todo),flush=True);return
    elif a.mode=='rank':
        for l,r0 in [(1,1),(1,2),(2,2)]:
            bc,cc,yc=c.rank;end=(cc+yc*((l==2)+(r0==2)))/bc
            todo=[((Q(0),end),0)]
            while todo:
                box,dep=todo.pop();v,ok=r['bound_rank'](l,r0,*box);checks+=1
                if ok:accept((l,r0,*box),dep,v)
                else:
                    assert dep<45;lo,hi=box;t=(lo+hi)/2;todo.extend([((t,hi),dep+1),((lo,t),dep+1)])
    elif a.mode=='tails':
        for k,b,cc,y in c.tails:
            assert b>0 and cc>=0 and y>=0
            for j in range(3):
                rhs=cc+j*y;top=rhs/b
                if top==0:continue
                todo=[((Q(0),top),0)]
                while todo:
                    box,dep=todo.pop();lo,hi=box;t=(lo+hi)/2;delta=(hi-lo)/2
                    v=b*lo-rhs+2*(2**j)*sum(w*low(K,lo,hi) for K,w in c.gam)
                    if v<0:
                        f=Q(0);df=b;err=Q(0)
                        for K,w in c.gam:
                            p,q,e=tay(K,t,delta);w*=2*2**j
                            f+=w*p[0];df+=w*(q[0]+q[1])/2
                            err+=w*(e+delta*(q[1]-q[0])/2)
                        v=b*t-rhs+f-abs(df)*delta-err
                    checks+=1
                    if v>=0:accept((k,j,*box),dep,v)
                    else:
                        assert dep<45,(k,j,lo,hi,float(v))
                        todo.extend([((t,hi),dep+1),((lo,t),dep+1)])
    a.output.parent.mkdir(parents=True,exist_ok=True)
    a.output.write_text(json.dumps({'status':'complete','mode':a.mode,'pattern':a.pattern,'region':a.region,'checks':checks,'minimum_margin':str(minima),'leaves':leaves,'candidate_sha256':hashlib.sha256(a.candidate.read_bytes()).hexdigest()}))
    print('PASS',a.mode,a.pattern,a.region,'checks',checks,'leaves',len(leaves),'margin',float(minima) if minima is not None else None,flush=True)
if __name__=='__main__':main()
