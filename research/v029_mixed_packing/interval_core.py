"""Outward-rounded fixed-point proof of a uniform affine bound for the adjacent-double ridge.
No floating point inequality is trusted: floats only choose a dual vector and subdivisions.
Uses rational Machin pi enclosure, interval Taylor trigonometry and exact integer factor rows."""
import argparse,math,json,sys
from fractions import Fraction as Q
import numpy as np
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).parent.parent/'v029_moment_binding'))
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
