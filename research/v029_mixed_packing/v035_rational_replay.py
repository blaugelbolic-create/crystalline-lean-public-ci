"""Joint Taylor bounds: preserve cancellation of derivatives across all local terms.
Conservative constants still give a simple-zero candidate above V029's target.
All accepted rectangle inequalities are rational interval bounds."""
from mix_core import *
Acl={1:Q(475,100000),2:Q(1522,100000)}

def qneg(a):return (-a[1],-a[0])
def qsub(a,b):return qadd(a,qneg(b))
def qmul(a,b):
    v=[x*y for x in a for y in b];return min(v),max(v)
def qsquare(a):
    if a[0]<=0<=a[1]:return Q(0),max(a[0]**2,a[1]**2)
    return min(a[0]**2,a[1]**2),max(a[0]**2,a[1]**2)
def qi(x):return Q(x),Q(x)

# Independent rational recheck, no IEEE interval comparisons.
from functools import lru_cache
import interval_core as IC
import mix_core as MC
IC.trig=lru_cache(maxsize=16384)(IC.trig)
trig=IC.trig;MC.trig=trig
MC.numeric_mat=lru_cache(maxsize=4096)(MC.numeric_mat)
pair_lower=lru_cache(maxsize=8192)(pair_lower)
@lru_cache(maxsize=4096)
def val3(t):
    t0=abs(t);v,d=v_dv_signed(t0);dd=[]
    for j,(dr,di) in zip(wid,d):
        w=Q(int(j),40)
        if t0==0:rr=scale(mul(IP,IP),-4*w**3/3);ii=enc(0)
        else:
            c,s=trig(w*t0)
            rr=div(sub(neg(scale(mul(IP,s),2*w*w)),scale(dr,2)),enc(t0))
            ii=div(sub(scale(mul(IP,c),2*w*w),scale(di,2)),enc(t0))
        dd.append((rr,neg(ii) if t<0 else ii))
    if t<0:
        v=[(a,neg(b)) for a,b in v];d=[(neg(a),b) for a,b in d]
    return v,d,dd

def stats3(witness,vt,dt,ddt,delta):
    bits,Y=witness
    assert 104*int(np.max(np.abs(A)))*max(abs(int(x)) for x in Y)<(1<<62)
    U=A@Y[:104];V=-(A@Y[104:])
    denom=2**(32+bits);Fden=denom*P
    z=[[] for _ in range(3)];K=[[] for _ in range(3)]
    for offset,_,_,rr in groups:
        a=[(0,0)]*3;b=[(0,0)]*3;k1=k2=k3=0
        for j,r in enumerate(rr):
            k=offset+j;u=int(U[r]);v=int(V[r]);wi=int(wid[k]);mag=abs(u)+abs(v)
            for s,values in enumerate((vt,dt,ddt)):
                e,f=scale_dot(values[k],(u,v));a[s]=add(a[s],e);b[s]=add(b[s],f)
            k1+=4*mag*wi**2;k2+=14*mag*wi**3;k3+=63*mag*wi**4
        for s in range(3):z[s].append((a[s],b[s]))
        K[0].append(Q(k1,denom*40**2));K[1].append(Q(k2,denom*40**3));K[2].append(Q(k3,denom*40**4))
    def conv(z):
        out=[interval_to_q(z[0][0],Fden)]
        for col in cols:
            v=(0,0)
            for u,a,b in col:v=add(v,sub(intmul(z[u][0],a),intmul(z[u][1],b)))
            out.append(interval_to_q(v,Fden))
        return out
    def convabs(q):
        return [q[0]]+[sum((abs(a)+abs(b))*q[u] for u,a,b in col) for col in cols]
    v,vp,vpp=map(conv,z);k1,k2,k3=map(convabs,K)
    return v,vp,[min(a,qabs(b)+delta*c) for a,b,c in zip(k1,vp,k2)],[min(a,qabs(b)+delta*c) for a,b,c in zip(k2,vpp,k3)]

def dual_taylor(ts,weights,pen,gm,hm,dg,dh):
    ws=choose(ts,weights,pen,gm,hm,True)
    s0=[qzero() for _ in range(69)];sg=s0.copy();sh=s0.copy();rem=[Q(0)]*69
    n0=ng=nh=nr=Q(0)
    for (a,b),w,(y,yg,yh) in zip(ts,weights,ws):
        t=a*gm+b*hm;delta=abs(a)*dg+abs(b)*dh
        vt,dt,ddt=val3(t)
        v,vp,k1,k2=stats3(y,vt,dt,ddt,delta)
        vg,_,gk1,_=stats3(yg,vt,dt,ddt,delta);vh,_,hk1,_=stats3(yh,vt,dt,ddt,delta)
        for i in range(69):
            s0[i]=qadd(s0[i],qscale(v[i],w))
            sg[i]=qadd(sg[i],qscale(qadd(qscale(vp[i],a),vg[i]),w))
            sh[i]=qadd(sh[i],qscale(qadd(qscale(vp[i],b),vh[i]),w))
            rem[i]+=w*(delta**2*k2[i]/2+dg*delta*gk1[i]+dh*delta*hk1[i])
        n0+=w*qdot(y,y);ng+=2*w*qdot(y,yg);nh+=2*w*qdot(y,yh)
        nr+=w*(dg**2*qdot(yg,yg)+dh**2*qdot(yh,yh)+2*dg*dh*abs(qdot(yg,yh)))
    r0=rg=rh=qzero();rr=Q(0)
    for i in range(1,69):
        r0=qadd(r0,qsquare(s0[i]))
        rg=qadd(rg,qscale(qmul(s0[i],sg[i]),2))
        rh=qadd(rh,qscale(qmul(s0[i],sh[i]),2))
        var=dg*qabs(sg[i])+dh*qabs(sh[i]);base=qabs(s0[i])
        rr+=var**2+2*(base+var)*rem[i]+rem[i]**2
    c0=qsub(qsub(qscale(s0[0],4),qi(2*n0)),qscale(r0,2/pen))
    cg=qsub(qsub(qscale(sg[0],4),qi(2*ng)),qscale(rg,2/pen))
    ch=qsub(qsub(qscale(sh[0],4),qi(2*nh)),qscale(rh,2/pen))
    er=4*rem[0]+2*nr+2*rr/pen
    return c0,cg,ch,er

def sinc_sq_taylor(alpha,t,delta):
    if t==0:return qi(1),qi(0),Q(7,2)*alpha**2*delta**2
    co,si=trig(alpha*t/2)
    s=div(si,scale(IP,alpha*t));sp=div(sub(co,s),enc(t))
    # K'' <= (2*pi*alpha)^2 E[(u-v)^2] = 2*pi^2*alpha^2/3 <7 alpha^2.
    v=interval_to_q(mul(s,s),P);d=interval_to_q(scale(mul(s,sp),2),P)
    return v,d,Q(7,2)*alpha**2*delta**2

def bound2(l,c,r,box):
    g0,g1,h0,h1=box;rhs=Acl[c]+Pot[l,c]-Pot[c,r]
    val=BETA*(g0+h0)/2-rhs
    if val>=0:return val,True
    # Inexpensive exact pair-only test first.
    for alpha,ga in GAM:
        val+=ga*(l*c*pair_lower(alpha,g0,g1)+c*r*pair_lower(alpha,h0,h1)+2*l*r*pair_lower(alpha,g0+h0,g1+h1))
    if val>=0:return val,True
    gm=(g0+g1)/2;hm=(h0+h1)/2;dg=(g1-g0)/2;dh=(h1-h0)/2
    v=qi(BETA*(gm+hm)/2-rhs);vg=qi(BETA/2);vh=vg;err=Q(0)
    for alpha,ga in GAM:
        for aa,bb,w in [(1,0,l*c),(0,1,c*r),(1,1,2*l*r)]:
            k,kp,er=sinc_sq_taylor(alpha,aa*gm+bb*hm,abs(aa)*dg+abs(bb)*dh)
            v=qadd(v,qscale(k,ga*w));vg=qadd(vg,qscale(kp,ga*w*aa));vh=qadd(vh,qscale(kp,ga*w*bb));err+=ga*w*er
    def lower():return v[0]-dg*qabs(vg)-dh*qabs(vh)-err
    if lower()>=0:return lower(),True
    terms=[]
    if c==2:terms.append(([(-1,0),(0,1)],[Q(l,2),Q(r,2)],LAMBDA/2))
    if l==2:terms.append(([(1,0),(1,1)],[Q(c,2),Q(r)],LAMBDA/4))
    if r==2:terms.append(([(0,-1),(-1,-1)],[Q(c,2),Q(l)],LAMBDA/4))
    for ts,ws,pen in terms:
        a,b,d,e=dual_taylor(ts,ws,pen,gm,hm,dg,dh)
        # Discard this term if zero is an everywhere stronger lower bound.
        if a[1]+dg*qabs(b)+dh*qabs(d)-e<0:continue
        v=qadd(v,a);vg=qadd(vg,b);vh=qadd(vh,d);err+=e
        if lower()>=0:return lower(),True
    return lower(),lower()>=0
# For outside the square the length term alone certifies the inequality.
assert all(BETA*12/2>=Acl[c]+Pot[l,c]-Pot[c,r] for l in [1,2] for c in [1,2] for r in [1,2])
p=argparse.ArgumentParser()
p.add_argument('--artifact',type=Path,required=True);p.add_argument('--shard',type=int,required=True);p.add_argument('--parts',type=int,default=4);p.add_argument('--out',type=Path,required=True)
a=p.parse_args()
r=json.loads(a.artifact.read_text());l,c,rr=r['pattern'];rows=r['leaves'];n=0;refined=0;min_margin=None
import hashlib
sha=hashlib.sha256(a.artifact.read_bytes()).hexdigest()
idx=list(range(a.shard,len(rows),a.parts))
for ix in idx:
    todo=[(tuple(map(Q,rows[ix])),0)]
    while todo:
        box,dep=todo.pop();m,ok=bound2(l,c,rr,box)
        if ok:
            n+=1;min_margin=m if min_margin is None else min(min_margin,m)
        else:
            assert dep<6,("rational witness refinement failed",r['pattern'],r["box"],ix,box,float(m))
            refined+=1;g0,g1,h0,h1=box
            if g1-g0>=h1-h0:
                mid=(g0+g1)/2;todo.extend([((g0,mid,h0,h1),dep+1),((mid,g1,h0,h1),dep+1)])
            else:
                mid=(h0+h1)/2;todo.extend([((g0,g1,h0,mid),dep+1),((g0,g1,mid,h1),dep+1)])
    if (ix//a.parts)%100==0:print("RATIONAL RECHECK",r['pattern'],r['box'],a.shard,ix,len(rows),"certified",n,"refined",refined,flush=True)
out={"pattern":r["pattern"],"box":r["box"],"original_sha256":sha,"original_leaves":len(rows),"shard":a.shard,"parts":a.parts,"assigned":len(idx),"certified":n,"refined":refined,"min_margin":str(min_margin)}
print("RATIONAL REPLAY PASS",json.dumps(out),flush=True);a.out.write_text(json.dumps(out))
