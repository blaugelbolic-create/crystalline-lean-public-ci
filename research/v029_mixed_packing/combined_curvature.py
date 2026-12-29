"""Accelerated outward-rounded IEEE-754 interval replay of the same dual proof.
The only matrix products trusted in bounds are overflow-checked integer row dots.
All real interval arithmetic uses nextafter after each binary operation;
floating point optimization only chooses witnesses. Trig bounds remain rational.
"""
from mix_core import *
Acl={1:Q(475,100000),2:Q(1522,100000)}

def dn(x):return np.nextafter(x,-np.inf)
def up(x):return np.nextafter(x,np.inf)
def fi(q):
    q=Q(q);f=float(q);v=Q(f)
    return (np.float64(dn(f) if v>q else f),np.float64(up(f) if v<q else f))
def fq(a):return fi(a[0])[0],fi(a[1])[1]
def ia(a,b):return dn(a[0]+b[0]),up(a[1]+b[1])
def ng(a):return -a[1],-a[0]
def subf(a,b):return ia(a,ng(b))
def im(a,b):
    v=np.stack(np.broadcast_arrays(a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]))
    return dn(np.min(v,axis=0)),up(np.max(v,axis=0))
def sc(a,q):return im(a,fi(q))
def ab(a):return np.maximum(np.abs(a[0]),np.abs(a[1]))
def sq(a):
    x=a[0]*a[0];y=a[1]*a[1]
    return np.where((a[0]<=0)&(a[1]>=0),0,dn(np.minimum(x,y))),up(np.maximum(x,y))
def isump(a):
    lo=np.float64(0);hi=np.float64(0)
    for x,y in zip(np.ravel(a[0]),np.ravel(a[1])):lo=dn(lo+x);hi=up(hi+y)
    return lo,hi
def positive_sum(x):
    v=np.float64(0)
    for a in np.ravel(x):v=up(v+a)
    return v
def addp(a,b):return up(a+b)
def mulp(a,b):return up(a*b)

# Row slots padded to 40 entries; all exact integer indexing.
slots=np.zeros((69,40),dtype=int);valid=np.zeros((69,40),dtype=bool)
win=np.zeros(720,dtype=int)
for k,(offset,_,_,rr) in enumerate(groups):
    slots[k,:len(rr)]=rr;valid[k,:len(rr)]=True
    for j,r in enumerate(rr):win[r]=offset+j
# coordinate map from complex group dot to real coordinates
ix=np.zeros((69,2),dtype=int);part=np.zeros((69,2),dtype=bool);sign=np.zeros((69,2),dtype=int)
ix[0,0]=0;sign[0,0]=1
for i,col in enumerate(cols,1):
    for j,(u,a,b) in enumerate(col):
        ix[i,j]=u;part[i,j]=bool(b);sign[i,j]=a if a else -b
assert np.max(np.sum(sign!=0,axis=1))<=2

def groupsum(iv):
    l=np.zeros(69);h=np.zeros(69)
    for j in range(40):
        mask=valid[:,j];idx=slots[:,j]
        l=np.where(mask,dn(l+iv[0][idx]),l);h=np.where(mask,up(h+iv[1][idx]),h)
    return l,h
def grouppos(x):
    y=np.zeros(69)
    for j in range(40):
        mask=valid[:,j];idx=slots[:,j];y=np.where(mask,up(y+x[idx]),y)
    return y
def mapcols(re,imv):
    out=(np.zeros(69),np.zeros(69))
    for j in range(2):
        i=ix[:,j];s=sign[:,j];p=part[:,j]
        l=np.where(p,imv[0][i],re[0][i]);h=np.where(p,imv[1][i],re[1][i])
        v=(np.where(s>0,l,np.where(s<0,-h,0)),np.where(s>0,h,np.where(s<0,-l,0)))
        out=ia(out,v)
    return out
def mapabs(x):
    return up(np.where(sign[:,0]!=0,x[ix[:,0]],0)+np.where(sign[:,1]!=0,x[ix[:,1]],0))
wK=np.array([float(Q(int(wid[i]),40)) for i in win])
w1=np.array([fi(4*Q(int(wid[i]),40)**2)[1] for i in win])
w2=np.array([fi(14*Q(int(wid[i]),40)**3)[1] for i in win])

def from_fixed(vs):
    # Every integer endpoint is converted outward, then scaled by exact power of two.
    arr=np.array(vs,dtype=object)
    real=(np.array([float(x[0][0]/P) for x in vs]),np.array([float(x[0][1]/P) for x in vs]))
    imag=(np.array([float(x[1][0]/P) for x in vs]),np.array([float(x[1][1]/P) for x in vs]))
    return (dn(real[0][win]),up(real[1][win])),(dn(imag[0][win]),up(imag[1][win]))
# Cache only deterministic data; all certification arithmetic remains outward.
from functools import lru_cache
import interval_core as IC
import mix_core as MC
IC.trig=lru_cache(maxsize=16384)(IC.trig)
trig=IC.trig
pair_lower=lru_cache(maxsize=8192)(pair_lower)
MC.trig=trig
# Fast numerical witness selection; this is not trusted proof arithmetic.
T=np.zeros((40,104,69),dtype=np.float64)
for k,(offset,_,_,rr) in enumerate(groups):
    for j,r in enumerate(rr):
        T[int(wid[offset+j])-1,:,k]+=A[r].astype(float)/2**32
TF=T.reshape(40,-1)
WW=np.arange(1,41)/40
@lru_cache(maxsize=2048)
def numer(t):
    vv=WW*np.sinc(WW*t)*np.exp(1j*np.pi*WW*t)
    vp=1j*np.pi*WW**2 if t==0 else (WW*np.exp(2j*np.pi*WW*t)-vv)/t
    def transform(v):
        C=(v@TF).reshape(104,69);CB=C@B
        return np.r_[C[:,0].real,C[:,0].imag],np.r_[CB.real,CB.imag]
    b,M=transform(vv);bp,Mp=transform(vp)
    return b,M,bp,Mp
MC.numeric_mat=numer
@lru_cache(maxsize=4096)
def vdd(t):
    t0=abs(t);v,d=v_dv_signed(t0);dd=[]
    for j,(dr,di) in zip(wid,d):
        w=Q(int(j),40)
        if t0==0:
            rr=scale(mul(IP,IP),-4*w**3/3);ii=enc(0)
        else:
            c,s=trig(w*t0)
            rr=div(sub(neg(scale(mul(IP,s),2*w*w)),scale(dr,2)),enc(t0))
            ii=div(sub(scale(mul(IP,c),2*w*w),scale(di,2)),enc(t0))
        dd.append((rr,neg(ii) if t<0 else ii))
    if t<0:
        v=[(a,neg(b)) for a,b in v];d=[(neg(a),b) for a,b in d]
    return from_fixed(v),from_fixed(d),from_fixed(dd)
w3=np.array([fi(63*Q(int(wid[i]),40)**4)[1] for i in win])

def astats(witness,vt,dt,ddt,Delta):
    bits,Y=witness
    U=A@Y[:104];V=-(A@Y[104:])
    denom=float(2**(32+bits))
    u=U.astype(np.float64)/denom;v=V.astype(np.float64)/denom
    Uiv=(dn(u),up(u));Viv=(dn(v),up(v))
    def combine(values):
        re,imv=values
        r=subf(im(re,Uiv),im(imv,Viv));i=ia(im(re,Viv),im(imv,Uiv))
        return mapcols(groupsum(r),groupsum(i))
    mag=up(ab(Uiv)+ab(Viv));k1=mapabs(grouppos(up(mag*w1)));k2=mapabs(grouppos(up(mag*w2)))
    k3=mapabs(grouppos(up(mag*w3)))
    v=combine(vt);vp=combine(dt);vpp=combine(ddt)
    # Taylor bounds on the sum AFTER cancellation within each row/coordinate.
    k1=np.minimum(k1,up(ab(vp)+up(Delta*k2)))
    k2=np.minimum(k2,up(ab(vpp)+up(Delta*k3)))
    return v,vp,k1,k2

def exactdot_iv(y,z):return fi(qdot(y,z))

def dual_fast(ts,weights,pen,gm,hm,dg,dh):
    ws=choose(ts,weights,pen,gm,hm,True)
    zz=np.zeros(69);s0=(zz,zz);sg=(zz,zz);sh=(zz,zz);rem=zz
    n0=ng=nh=qi_fast(Q(0));nr=np.float64(0)
    Dg=fi(dg)[1];Dh=fi(dh)[1]
    for (a,b),w,(y,yg,yh) in zip(ts,weights,ws):
        t=a*gm+b*hm;delta=abs(a)*dg+abs(b)*dh;Delta=fi(delta)[1]
        vt,dt,ddt=vdd(t)
        v,vp,k1,k2=astats(y,vt,dt,ddt,Delta);vg,_,gk1,_=astats(yg,vt,dt,ddt,Delta);vh,_,hk1,_=astats(yh,vt,dt,ddt,Delta)
        s0=ia(s0,sc(v,w));sg=ia(sg,sc(ia(sc(vp,Q(a)),vg),w));sh=ia(sh,sc(ia(sc(vp,Q(b)),vh),w))
        rr=addp(addp(mulp(fi(delta**2/2)[1],k2),mulp(fi(dg*delta)[1],gk1)),mulp(fi(dh*delta)[1],hk1))
        rem=addp(rem,mulp(fi(w)[1],rr))
        n0=ia(n0,sc(exactdot_iv(y,y),w));ng=ia(ng,sc(exactdot_iv(y,yg),2*w));nh=ia(nh,sc(exactdot_iv(y,yh),2*w))
        nr=addp(nr,fi(w*(dg**2*qdot(yg,yg)+dh**2*qdot(yh,yh)+2*dg*dh*abs(qdot(yg,yh))))[1])
    S0=(s0[0][1:],s0[1][1:]);Sg=(sg[0][1:],sg[1][1:]);Sh=(sh[0][1:],sh[1][1:])
    r0=isump(sq(S0));rg=sc(isump(im(S0,Sg)),Q(2));rh=sc(isump(im(S0,Sh)),Q(2))
    var=addp(mulp(Dg,ab(Sg)),mulp(Dh,ab(Sh)))
    rr=positive_sum(addp(addp(mulp(var,var),mulp(2.,mulp(addp(ab(S0),var),rem[1:]))),mulp(rem[1:],rem[1:])))
    c0=subf(subf(sc((s0[0][0],s0[1][0]),Q(4)),sc(n0,Q(2))),sc(r0,2/pen))
    cg=subf(subf(sc((sg[0][0],sg[1][0]),Q(4)),sc(ng,Q(2))),sc(rg,2/pen))
    ch=subf(subf(sc((sh[0][0],sh[1][0]),Q(4)),sc(nh,Q(2))),sc(rh,2/pen))
    er=addp(addp(mulp(4.,rem[0]),mulp(2.,nr)),mulp(fi(2/pen)[1],rr))
    return c0,cg,ch,er

def qi_fast(x):return fi(x)
def sinc_sq(alpha,t,delta):
    if t==0:return fi(1),fi(0),fi(Q(7,2)*alpha**2*delta**2)[1]
    co,si=trig(alpha*t/2);s=div(si,scale(IP,alpha*t));sp=div(sub(co,s),enc(t))
    return fq(interval_to_q(mul(s,s),P)),fq(interval_to_q(scale(mul(s,sp),2),P)),fi(Q(7,2)*alpha**2*delta**2)[1]

def bound3(l,c,r,box):
    g0,g1,h0,h1=box;rhs=Acl[c]+Pot[l,c]-Pot[c,r]
    val=BETA*(g0+h0)/2-rhs
    if val>=0:return float(fi(val)[0]),True
    for alpha,ga in GAM:
        val+=ga*(l*c*pair_lower(alpha,g0,g1)+c*r*pair_lower(alpha,h0,h1)+2*l*r*pair_lower(alpha,g0+h0,g1+h1))
    if val>=0:return float(fi(val)[0]),True
    gm=(g0+g1)/2;hm=(h0+h1)/2;dg=(g1-g0)/2;dh=(h1-h0)/2
    v=fi(BETA*(gm+hm)/2-rhs);vg=fi(BETA/2);vh=vg;err=np.float64(0)
    for alpha,ga in GAM:
        for aa,bb,w in [(1,0,l*c),(0,1,c*r),(1,1,2*l*r)]:
            k,kp,er=sinc_sq(alpha,aa*gm+bb*hm,abs(aa)*dg+abs(bb)*dh)
            v=ia(v,sc(k,ga*w));vg=ia(vg,sc(kp,ga*w*aa));vh=ia(vh,sc(kp,ga*w*bb));err=addp(err,mulp(fi(ga*w)[1],er))
    Dg=fi(dg)[1];Dh=fi(dh)[1]
    def lower():return dn(dn(dn(v[0]-mulp(Dg,ab(vg)))-mulp(Dh,ab(vh)))-err)
    if lower()>=0:return float(lower()),True
    terms=[]
    if c==2:terms.append(([(-1,0),(0,1)],[Q(l,2),Q(r,2)],LAMBDA/2))
    if l==2:terms.append(([(1,0),(1,1)],[Q(c,2),Q(r)],LAMBDA/4))
    if r==2:terms.append(([(0,-1),(-1,-1)],[Q(c,2),Q(l)],LAMBDA/4))
    for ts,ws,pen in terms:
        a,b,d,e=dual_fast(ts,ws,pen,gm,hm,dg,dh)
        v=ia(v,a);vg=ia(vg,b);vh=ia(vh,d);err=addp(err,e)
        if lower()>=0:return float(lower()),True
    return float(lower()),bool(lower()>=0)

# IEEE assumptions: finite float64, nearest multiplication/division then one outward ULP.
assert np.finfo(np.float64).nmant==52
assert dn(np.float64(1))<1<up(np.float64(1))
p=argparse.ArgumentParser()
p.add_argument("--l",type=int,required=True);p.add_argument("--c",type=int,required=True);p.add_argument("--r",type=int,required=True)
p.add_argument("--box",type=int,required=True);p.add_argument("--out",type=Path,required=True);p.add_argument('--strong',action='store_true');a=p.parse_args()
if a.strong:Acl=Aclass
cut=[Q(0),Q(3),Q(12)]
gi=a.box//2;hi=a.box%2
first=(cut[gi],cut[gi+1],cut[hi],cut[hi+1])
todo=[(first,0)];n=0;deep=0;min_margin=None;leaves=[]
while todo:
    box,dep=todo.pop();m,ok=bound3(a.l,a.c,a.r,box)
    if ok:
        assert math.isfinite(m) and m>=0
        n+=1;deep=max(deep,dep);min_margin=m if min_margin is None else min(min_margin,m)
        leaves.append([str(z) for z in box])
        if n%500==0:print("CERTIFIED LOCAL CURVATURE",a.l,a.c,a.r,a.box,n,"depth",deep,flush=True)
    else:
        if dep>=28:raise AssertionError(("unproved box",[float(v) for v in box],m))
        g0,g1,h0,h1=box
        if g1-g0>=h1-h0:
            mid=(g0+g1)/2;todo.append(((mid,g1,h0,h1),dep+1));todo.append(((g0,mid,h0,h1),dep+1))
        else:
            mid=(h0+h1)/2;todo.append(((g0,g1,mid,h1),dep+1));todo.append(((g0,g1,h0,mid),dep+1))
print("PASS LOCAL CURVATURE",a.l,a.c,a.r,a.box,n,"depth",deep,"margin",min_margin,flush=True)
a.out.write_text(json.dumps({"pattern":[a.l,a.c,a.r],"box":a.box,"intervals":n,"depth":deep,"minimum_margin":str(Q(min_margin)),"leaves":leaves},separators=(",",":")))
