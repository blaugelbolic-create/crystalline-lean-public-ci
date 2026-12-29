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

def dual_taylor(ts,weights,pen,gm,hm,dg,dh):
    ws=choose(ts,weights,pen,gm,hm,True)
    s0=[qzero() for _ in range(69)];sg=s0.copy();sh=s0.copy();rem=[Q(0)]*69
    n0=ng=nh=nr=Q(0)
    for (a,b),w,(y,yg,yh) in zip(ts,weights,ws):
        t=a*gm+b*hm;delta=abs(a)*dg+abs(b)*dh
        vt,dt=v_dv_signed(t)
        v,vp,k1,k2=stats(y,vt,dt)
        vg,_,gk1,_=stats(yg,vt,dt);vh,_,hk1,_=stats(yh,vt,dt)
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
p.add_argument("--l",type=int,required=True);p.add_argument("--c",type=int,required=True);p.add_argument("--r",type=int,required=True)
p.add_argument("--box",type=int,required=True);p.add_argument("--out",type=Path,required=True);a=p.parse_args()
cut=[Q(0),Q(3),Q(12)]
gi=a.box//2;hi=a.box%2
first=(cut[gi],cut[gi+1],cut[hi],cut[hi+1])
todo=[(first,0)];n=0;deep=0;min_margin=None;leaves=[]
while todo:
    box,dep=todo.pop();m,ok=bound2(a.l,a.c,a.r,box)
    if ok:
        n+=1;deep=max(deep,dep);min_margin=m if min_margin is None else min(min_margin,m)
        leaves.append([str(z) for z in box])
        if n%500==0:print("CERTIFIED",a.l,a.c,a.r,a.box,n,"depth",deep,flush=True)
    else:
        if dep>=28:raise AssertionError(("unproved box",[float(v) for v in box],float(m)))
        g0,g1,h0,h1=box
        if g1-g0>=h1-h0:
            mid=(g0+g1)/2;todo.append(((mid,g1,h0,h1),dep+1));todo.append(((g0,mid,h0,h1),dep+1))
        else:
            mid=(h0+h1)/2;todo.append(((g0,g1,mid,h1),dep+1));todo.append(((g0,g1,h0,mid),dep+1))
print("PASS FAST",a.l,a.c,a.r,a.box,n,"depth",deep,"margin",float(min_margin),flush=True)
a.out.write_text(json.dumps({"pattern":[a.l,a.c,a.r],"box":a.box,"intervals":n,"depth":deep,"minimum_margin":str(min_margin),"leaves":leaves},separators=(",",":")))
