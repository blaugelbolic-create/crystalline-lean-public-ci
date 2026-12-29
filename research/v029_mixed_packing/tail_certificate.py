"""Reserve the pair budget beyond second neighbors, with exact 1D certificates.
No source-dependent optimizations or numerical inequalities in acceptance.
"""
from mix_core import *
from fractions import Fraction as Q
def lower(alpha,lo,hi):
    t=(lo+hi)/2;delta=(hi-lo)/2
    if not t:return Q(1)
    _,si=trig(alpha*t/2);mid=div(si,scale(IP,alpha*t))
    ab=0 if mid[0]<=0<=mid[1] else min(abs(mid[0]),abs(mid[1]))
    L=Q(11,7)*alpha
    if lo>0:L=min(L,1/lo+1/(3*alpha*lo*lo))
    return max(Q(0),Q(ab,P)-L*delta)**2
def cert(w,b,c):
    todo=[(Q(0),c/b,0)];n=0;deep=0;loall=None;leaves=[]
    while todo:
        lo,hi,dep=todo.pop()
        v=b*lo-c+2*w*sum(ga*lower(al,lo,hi) for al,ga in GAM)
        if v>=0:
            n+=1;deep=max(deep,dep);loall=v if loall is None else min(loall,v)
            leaves.append([str(lo),str(hi),str(v)])
        else:
            assert dep<40,(w,b,c,lo,hi,v)
            m=(lo+hi)/2;todo.extend([(m,hi,dep+1),(lo,m,dep+1)])
    print("PAIR TAIL PASS",w,"b",b,"c",c,"leaves",n,"depth",deep,"margin",float(loall),flush=True)
    return dict(w=w,b=str(b),c=str(c),leaves=leaves)
def agg(C,x,y,b):
    a1=Q(475,100000)+x;a2=Q(1522,100000)+x+2*y;a=a2-a1
    G=sum(g for _,g in GAM);K=sum(g*(1/alpha+alpha/3-2) for alpha,g in GAM)
    D=1-a2+2*(a+G);BETA2=BETA+b
    base=(2*(Q(85763152378920,10**14)-BETA2-K-LAMBDA*C)-(1-a2))/D
    vals=[base,(1-a2+6*G-2*a)/D,2*a/D,2*G/D,2/D]
    print("EXACT S,STABILITY",C,[(str(v),float(v)) for v in vals],flush=True)
    return [str(v) for v in vals]
if __name__=='__main__':
    b3,c3,y3=Q(854,10**8),Q(339,10**7),Q(25,10**8)
    bt,ct,yt=Q(1,10**8),Q(12,10**8),Q(8,10**8)
    rows=[]
    for b,c,y in [(b3,c3,y3),(bt,ct,yt)]:
        for w,i in [(1,0),(2,1),(4,2)]:rows.append(cert(w,b,c+i*y))
    x=c3+7*ct;y=y3+7*yt;b=3*b3+sum(range(4,11))*bt
    results={C:agg(C,x,y,b) for C in (41,31)}
    Path("tail-proof.json").write_text(json.dumps(dict(rectangles=rows,results=results),separators=(",",":")))
