"""Outward-rounded fixed-point proof of a uniform affine bound for the adjacent-double ridge.
No floating point inequality is trusted: floats only choose a dual vector and subdivisions.
Uses rational Machin pi enclosure, interval Taylor trigonometry and exact integer factor rows."""
import argparse,math,json,sys
from fractions import Fraction as Q
import numpy as np
from pathlib import Path
from scan import A,wid,groups,W,B,mat,keys
# Target 2||b+Mp||²+(lambda/2)||p||² >= A0-B0*t.
LAM=Q(1,10_000_000); PEN=LAM/2
A0=Q(30,1_000_000); B0=Q(18,10_000_000)
P=1<<65
def atan_inv(n,terms):
    s=sum((Q((-1)**k,(2*k+1)*n**(2*k+1)) for k in range(terms)),Q(0))
    e=Q((-1)**terms,(2*terms+1)*n**(2*terms+1))
    return min(s,s+e),max(s,s+e)
l,h=atan_inv(5,60);l2,h2=atan_inv(239,20)
pi=(16*l-4*h2,16*h-4*l2)
assert pi[1]-pi[0]<Q(1,P)
def floor(q):return q.numerator//q.denominator
def ceil(q):return -floor(-q)
def enc(lo,hi=None):
    if hi is None:hi=lo
    return floor(Q(lo)*P),ceil(Q(hi)*P)
def add(a,b):return a[0]+b[0],a[1]+b[1]
def neg(a):return -a[1],-a[0]
def sub(a,b):return add(a,neg(b))
def mul(a,b):
    v=[x*y for x in a for y in b];return min(v)//P,-((-max(v))//P)
def divn(a,n):assert n>0;return a[0]//n,-((-a[1])//n)
def div(a,b):
    assert b[0]>0
    q=[Q(x*P,y) for x in a for y in b]
    return floor(min(q)),ceil(max(q))
def scale(a,q):return mul(a,enc(q))
IP=enc(*pi)
def trig(turns):
    turns-=floor(turns+Q(1,2))
    t=scale(IP,turns*2);t2=mul(t,t)
    c=enc(1);ss=t;ct=enc(1);st=t
    for k in range(1,26):
        ct=neg(divn(mul(ct,t2),(2*k-1)*(2*k)))
        st=neg(divn(mul(st,t2),(2*k)*(2*k+1)))
        c=add(c,ct);ss=add(ss,st)
    # Taylor remainder <= pi^52/52! (cos) and pi^53/53! (sin), both < 1/P.
    assert Q(22,7)**52/math.factorial(52)<Q(1,P)
    return (c[0]-1,c[1]+1),(ss[0]-1,ss[1]+1)
def v_dv(t):
    denom=scale(IP,2*t)
    vt=[];dt=[]
    for j in wid:
        j=int(j);w=Q(j,40);c,s=trig(w*t)
        vr=div(s,denom);vi=div(sub(enc(1),c),denom)
        dr=div(sub(scale(c,w),vr),enc(t))
        di=div(sub(scale(s,w),vi),enc(t))
        vt.append((vr,vi));dt.append((dr,di))
    return vt,dt
def intmul(a,k):return (a[0]*k,a[1]*k) if k>=0 else (a[1]*k,a[0]*k)
def scale_dot(vals,xy):
    a,b=vals;u,v=xy
    return sub(intmul(a,u),intmul(b,v)),add(intmul(a,v),intmul(b,u))
# B has exact integer real and imaginary entries. For each real coordinate, a list of ±1 / ±i combinations.
cols=[[(u,int(B[u,k].real),int(B[u,k].imag)) for u in range(69) if B[u,k]!=0] for k in range(68)]
def abs_interval(a):return max(abs(a[0]),abs(a[1]))
def certificate(lo,hi,witness=None):
    t=(lo+hi)/2;delta=(hi-lo)/2
    maxa=int(np.max(np.abs(A)))
    if witness is None:
        C=mat(float(t));CM=C@B;b=np.concatenate([C[:,0].real,C[:,0].imag]);M=np.concatenate([CM.real,CM.imag],axis=0)
        alpha=float(PEN/2)
        x=np.linalg.solve(M.T@M+alpha*np.eye(68),-M.T@b)
        y=b+M@x
        bits=40
        while True:
            Y=np.rint(y*2**bits).astype(np.int64)
            maxy=int(np.max(np.abs(Y)))
            if 104*maxa*maxy < (1<<62):break
            bits-=1
        assert bits>=22
    else:
        bits=int(witness["bits"]);Y=np.array(witness["Y"],dtype=np.int64)
        assert Y.shape==(208,) and bits>=22
        assert 104*maxa*max(abs(int(y)) for y in Y)<(1<<62)
    U=A@Y[:104];V=-(A@Y[104:])
    vt,dt=v_dv(t);s0=[];s1=[];q2=[]
    den=2**(32+bits);Fden=den*P
    for offset,_,_,rr in groups:
        a0=(0,0);b0=(0,0);a1=(0,0);b1=(0,0);q=0
        for j,r in enumerate(rr):
            k=offset+j;u=int(U[r]);v=int(V[r])
            a,b1i=scale_dot(vt[k],(u,v));c,d=scale_dot(dt[k],(u,v))
            a0=add(a0,a);b0=add(b0,b1i);a1=add(a1,c);b1=add(b1,d)
            q+=14*(abs(u)+abs(v))*int(wid[k])**3
        s0.append((a0,b0));s1.append((a1,b1));q2.append(Q(q,den*40**3))
    # derivative bounds: |v_j''| <= 4*pi^2*w_j^3/3 < 14*w_j^3.
    yl=Q(s0[0][0][0],Fden)-delta*Q(abs_interval(s1[0][0]),Fden)-delta**2*q2[0]/2
    normY=Q(sum(int(a)*int(a) for a in Y),2**(2*bits))
    r2=Q(0)
    for col in cols:
        r0=(0,0);r1=(0,0);q=Q(0)
        for u,a,b in col:
            r0=add(r0,sub(intmul(s0[u][0],a),intmul(s0[u][1],b)))
            r1=add(r1,sub(intmul(s1[u][0],a),intmul(s1[u][1],b)))
            q+=(abs(a)+abs(b))*q2[u]
        R=Q(abs_interval(r0),Fden)+delta*Q(abs_interval(r1),Fden)+delta**2*q/2
        r2+=R*R
    # 2||b+Mp||² + PEN||p||² >= 4<b,y> -2||y||² - 4||M^T y||²/PEN.
    low=4*yl-2*normY-4*r2/PEN
    return low-(A0-B0*lo),bits,Y
p=argparse.ArgumentParser()
p.add_argument("--shard",type=int,required=True);p.add_argument("--shards",type=int,default=8)
p.add_argument("--out",type=Path,required=True);p.add_argument("--verify",type=Path);a=p.parse_args()
stop=A0/B0
lo=stop*a.shard/a.shards;hi=stop*(a.shard+1)/a.shards
if a.verify:
    prior=json.loads(a.verify.read_text())
    assert Q(prior["lo"])==lo and Q(prior["hi"])==hi and prior["shard"]==a.shard
    assert (Q(prior["lambda"]),Q(prior["A"]),Q(prior["B"]))==(LAM,A0,B0)
    end=lo
    for leaf in prior["leaves"]:
        l,h=Q(leaf["lo"]),Q(leaf["hi"])
        assert l==end and l<h
        m,_,_=certificate(l,h,leaf)
        assert m>=0 and m==Q(leaf["margin"])
        end=h
    assert end==hi
    a.out.write_text(json.dumps({"shard":a.shard,"verified":len(prior["leaves"]),"lo":str(lo),"hi":str(hi)}))
    print("REPLAY PASS",a.shard,len(prior["leaves"]));sys.exit(0)
todo=[(lo,hi,0)];n=0;deep=0;min_margin=None;leaves=[]
while todo:
    l,h,dep=todo.pop();m,bits,Y=certificate(l,h)
    if m>=0:
        leaves.append({"lo":str(l),"hi":str(h),"bits":bits,"Y":Y.tolist(),"margin":str(m)})
        n+=1;deep=max(deep,dep);min_margin=m if min_margin is None else min(min_margin,m)
        if n%1000==0:print("certified",n,"depth",deep,flush=True)
    else:
        if dep>=24:raise AssertionError(("unproved interval",float(l),float(h),float(m)))
        mid=(l+h)/2;todo.append((mid,h,dep+1));todo.append((l,mid,dep+1))
report={"shard":a.shard,"lo":str(lo),"hi":str(hi),"intervals":n,"max_depth":deep,"minimum_margin":str(min_margin),"lambda":str(LAM),"A":str(A0),"B":str(B0)}
print("PASS",report,flush=True); report["leaves"]=sorted(leaves,key=lambda x:Q(x["lo"]));a.out.write_text(json.dumps(report,separators=(",",":")))
