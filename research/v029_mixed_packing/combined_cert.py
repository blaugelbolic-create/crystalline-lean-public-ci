"""Exact interval proof of combined symmetric and same-direction neighbor inequality.

Numerical linear solves only choose affine dual witnesses. The subsequent
outward-rounded rational interval inequalities alone authorize accepted boxes.
"""
import argparse,json,math,sys
from fractions import Fraction as Q
from pathlib import Path
import numpy as np
from interval_core import *

Aclass={1:Q(480,100000),2:Q(1527,100000)}
Pot={(1,1):Q(0),(1,2):Q(-3557,1000000),(2,1):Q(3557,1000000),(2,2):Q(0)}
BETA=Q(4138,1000000)
GAM=[(Q(3,4),Q(2837,1000000)),(Q(99,100),Q(487,1000000))]
LAMBDA=Q(3,1000000)
# psi-scaled unfolded gaps: fixed psi affects length and short-law budgets, handled in the analytic aggregation.
# Pair weights are actual multiplicity lower bounds; non-double label is 1.

def v_dv_signed(t):
    if t>0:return v_dv(t)
    if t<0:
        v,d=v_dv(-t)
        return [(a,neg(b)) for a,b in v],[(neg(a),b) for a,b in d]
    v=[];d=[]
    for j in wid:
        w=Q(int(j),40);v.append((enc(w),enc(0)));d.append((enc(0),scale(IP,w*w)))
    return v,d

def pair_lower(alpha,lo,hi):
    t=(lo+hi)/2;delta=(hi-lo)/2
    if not t:return Q(1)
    # sinc(pi*alpha*t): trig takes turns = alpha*t/2.
    _,si=trig(alpha*t/2)
    mid=div(si,scale(IP,alpha*t))
    # |sinc'| <= pi*alpha/2 by the integral of |u| on [-1/2,1/2].
    ab=0 if mid[0]<=0<=mid[1] else min(abs(mid[0]),abs(mid[1]))
    lower=max(Q(0),Q(ab,P)-Q(11,7)*alpha*delta)
    return lower*lower

def signed_interval_scale(a,k):
    return (a[0]*k,a[1]*k) if k>=0 else (a[1]*k,a[0]*k)

def interval_to_q(a,d):return Q(a[0],d),Q(a[1],d)

def qadd(a,b):return a[0]+b[0],a[1]+b[1]
def qscale(a,k):return (a[0]*k,a[1]*k) if k>=0 else (a[1]*k,a[0]*k)
def qabs(a):return max(abs(a[0]),abs(a[1]))
def qzero():return (Q(0),Q(0))

def quant(y):
    maxa=int(np.max(np.abs(A)));bits=40
    while True:
        Y=np.rint(y*2**bits).astype(np.int64)
        maxy=max(abs(int(x)) for x in Y)
        if 104*maxa*maxy < (1<<62):break
        bits-=1
    assert bits>=15
    return bits,Y

def qdot(X,Y):
    b1,x=X;b2,y=Y
    return Q(sum(int(a)*int(b) for a,b in zip(x,y)),2**(b1+b2))

def stats(witness,vt,dt):
    bits,Y=witness
    U=A@Y[:104];V=-(A@Y[104:])
    z0=[];z1=[];k1=[];k2=[]
    den=2**(32+bits);Fden=den*P
    for offset,_,_,rr in groups:
        a0=(0,0);b0=(0,0);a1=(0,0);b1=(0,0);q1=0;q2=0
        for j,r in enumerate(rr):
            k=offset+j;u=int(U[r]);v=int(V[r]);wi=int(wid[k]);mag=abs(u)+abs(v)
            e,f=scale_dot(vt[k],(u,v));g,h=scale_dot(dt[k],(u,v))
            a0=add(a0,e);b0=add(b0,f);a1=add(a1,g);b1=add(b1,h)
            q1+=4*mag*wi**2
            q2+=14*mag*wi**3
        z0.append((a0,b0));z1.append((a1,b1));k1.append(Q(q1,den*40**2));k2.append(Q(q2,den*40**3))
    # Output arrays include constant followed by real-coordinate columns.
    def conv(z):
        out=[interval_to_q(z[0][0],Fden)]
        for col in cols:
            v=(0,0)
            for u,a,b in col:v=add(v,sub(intmul(z[u][0],a),intmul(z[u][1],b)))
            out.append(interval_to_q(v,Fden))
        return out
    def convabs(q):
        return [q[0]]+[sum((abs(a)+abs(b))*q[u] for u,a,b in col) for col in cols]
    return conv(z0),conv(z1),convabs(k1),convabs(k2)

def numeric_mat(t):
    v=W*np.sinc(W*t)*np.exp(1j*np.pi*W*t)
    vp=1j*np.pi*W**2 if t==0 else (W*np.exp(2j*np.pi*W*t)-v)/t
    def transform(vals):
        C=np.stack([vals[lo:lo+len(rr)]@(A[rr].astype(float)/2**32) for lo,_,_,rr in groups],axis=1)
        CB=C@B
        return np.r_[C[:,0].real,C[:,0].imag],np.r_[CB.real,CB.imag]
    b,M=transform(v);bp,Mp=transform(vp)
    return b,M,bp,Mp

def choose(ts,weights,pen,gm,hm,linear=True):
    data=[numeric_mat(float(a*gm+b*hm)) for a,b in ts]
    H=np.eye(68)*float(pen);q=np.zeros(68)
    Hg=np.zeros((68,68));Hh=Hg.copy();qg=np.zeros(68);qh=qg.copy()
    for (a,b),w,(v,M,vp,Mp) in zip(ts,weights,data):
        w=float(w);H+=w*M.T@M;q+=w*M.T@v
        if linear:
            Hd=w*(M.T@Mp+Mp.T@M);qd=w*(Mp.T@v+M.T@vp)
            Hg+=a*Hd;Hh+=b*Hd;qg+=a*qd;qh+=b*qd
    p=np.linalg.solve(H,-q)
    pg=np.linalg.solve(H,-qg-Hg@p) if linear else np.zeros(68)
    ph=np.linalg.solve(H,-qh-Hh@p) if linear else np.zeros(68)
    witnesses=[]
    for (a,b),(v,M,vp,Mp) in zip(ts,data):
        y=v+M@p
        yg=a*(vp+Mp@p)+M@pg if linear else np.zeros(208)
        yh=b*(vp+Mp@p)+M@ph if linear else np.zeros(208)
        witnesses.append((quant(y),quant(yg),quant(yh)))
    return witnesses

def residual_bound(ts,weights,pen,gm,hm,dg,dh,linear=True):
    ws=choose(ts,weights,pen,gm,hm,linear)
    s0=[qzero() for _ in range(69)];sg=s0.copy();sh=s0.copy();rem=[Q(0)]*69
    norm=Q(0)
    for (a,b),w,(y,yg,yh) in zip(ts,weights,ws):
        t=a*gm+b*hm;delta=abs(a)*dg+abs(b)*dh
        vt,dt=v_dv_signed(t)
        v,vp,k1,k2=stats(y,vt,dt)
        if linear:
            vg,_,gk1,_=stats(yg,vt,dt)
            vh,_,hk1,_=stats(yh,vt,dt)
        else:
            vg=[qzero()]*69;vh=vg;gk1=[Q(0)]*69;hk1=gk1
        for i in range(69):
            s0[i]=qadd(s0[i],qscale(v[i],w))
            sg[i]=qadd(sg[i],qscale(qadd(qscale(vp[i],a),vg[i]),w))
            sh[i]=qadd(sh[i],qscale(qadd(qscale(vp[i],b),vh[i]),w))
            rem[i]+=w*(delta**2*k2[i]/2+dg*delta*gk1[i]+dh*delta*hk1[i])
        norm+=w*(qdot(y,y)+2*dg*abs(qdot(y,yg))+2*dh*abs(qdot(y,yh))+
                 dg**2*qdot(yg,yg)+dh**2*qdot(yh,yh)+2*dg*dh*abs(qdot(yg,yh)))
    by=s0[0][0]-dg*qabs(sg[0])-dh*qabs(sh[0])-rem[0]
    r2=sum((qabs(s0[i])+dg*qabs(sg[i])+dh*qabs(sh[i])+rem[i])**2 for i in range(1,69))
    # For 2*(sum weights||residual||^2 + pen||p||^2), exact dual lower.
    return max(Q(0),4*by-2*norm-2*r2/pen)

def bound(l,c,r,box,linear):
    g0,g1,h0,h1=box
    rhs=Aclass[c]+Pot[l,c]-Pot[c,r]
    val=BETA*(g0+h0)/2-rhs
    if val>=0:return val,True
    for alpha,ga in GAM:
        val+=ga*(l*c*pair_lower(alpha,g0,g1)+c*r*pair_lower(alpha,h0,h1)+2*l*r*pair_lower(alpha,g0+h0,g1+h1))
    if val>=0:return val,True
    if l==c==r==1:return val,False
    gm=(g0+g1)/2;hm=(h0+h1)/2;dg=(g1-g0)/2;dh=(h1-h0)/2
    if c==2:val+=residual_bound([(-1,0),(0,1)],[Q(l,2),Q(r,2)],LAMBDA/2,gm,hm,dg,dh,linear)
    if val>=0:return val,True
    if l==2:val+=residual_bound([(1,0),(1,1)],[Q(c,2),Q(r)],LAMBDA/4,gm,hm,dg,dh,linear)
    if val>=0:return val,True
    if r==2:val+=residual_bound([(0,-1),(-1,-1)],[Q(c,2),Q(l)],LAMBDA/4,gm,hm,dg,dh,linear)
    return val,val>=0
# For all g or h >=12 the length term alone dominates all possible A + potential differences.
assert all(BETA*12/2>=Aclass[c]+Pot[l,c]-Pot[c,r] for l in [1,2] for c in [1,2] for r in [1,2])

p=argparse.ArgumentParser()
p.add_argument("--l",type=int,required=True);p.add_argument("--c",type=int,required=True);p.add_argument("--r",type=int,required=True)
p.add_argument("--box",type=int,required=True);p.add_argument("--out",type=Path,required=True);a=p.parse_args()
# Four rectangles cover [0,12]^2, retaining actual boundary points.
cut=[Q(0),Q(3),Q(12)]
gi=a.box//2;hi=a.box%2
first=(cut[gi],cut[gi+1],cut[hi],cut[hi+1])
todo=[(first,0)];n=0;deep=0;min_margin=None;leaves=[]
while todo:
    box,dep=todo.pop()
    val,ok=bound(a.l,a.c,a.r,box,True)
    if ok:
        n+=1;deep=max(deep,dep);min_margin=val if min_margin is None else min(min_margin,val)
        leaves.append([str(z) for z in box])
        if n%500==0:print("CERTIFIED",a.l,a.c,a.r,a.box,n,"depth",deep,flush=True)
    else:
        if dep>=28:raise AssertionError(("unproved box",[float(v) for v in box],float(val)))
        g0,g1,h0,h1=box
        if g1-g0>=h1-h0:
            mid=(g0+g1)/2;todo.append(((mid,g1,h0,h1),dep+1));todo.append(((g0,mid,h0,h1),dep+1))
        else:
            mid=(h0+h1)/2;todo.append(((g0,g1,mid,h1),dep+1));todo.append(((g0,g1,h0,mid),dep+1))
print("PASS",a.l,a.c,a.r,a.box,n,"depth",deep,"margin",float(min_margin),flush=True)
a.out.write_text(json.dumps({"pattern":[a.l,a.c,a.r],"box":a.box,"intervals":n,"depth":deep,"minimum_margin":str(min_margin),"leaves":leaves},separators=(",",":")))
