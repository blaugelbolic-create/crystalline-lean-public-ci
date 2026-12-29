"""Independent exact mixed-edge fallback, simpler than the full 2D proof."""
from mix_joint_core import *
import argparse,json
p=argparse.ArgumentParser();p.add_argument("--type",type=int,required=True);p.add_argument("--out",type=Path,required=True);a=p.parse_args()
m,n=[(1,1),(1,2),(2,2)][a.type]
aa=[Q(966,1000000),Q(2258,1000000),Q(3550,1000000)][a.type]
be=Q(903,1000000);ga=Q(497,1000000);alpha=Q(3,4);lam=Q(1,1000000)
assert 4*be>=aa
def check(lo,hi):
    x=be*lo+2*m*n*ga*pair_lower(alpha,lo,hi)-aa
    if x>=0:return x
    mid=(lo+hi)/2;delta=(hi-lo)/2
    k,kp,er=sinc_sq_taylor(alpha,mid,delta)
    v=qadd(qi(be*mid-aa),qscale(k,2*m*n*ga))
    vg=qadd(qi(be),qscale(kp,2*m*n*ga));err=2*m*n*ga*er
    if a.type:
        b,d,_,e=dual_taylor([(1,0)],[Q(m)],lam/2,mid,Q(0),delta,Q(0))
        w=1 if a.type==1 else 2
        v=qadd(v,qscale(b,w));vg=qadd(vg,qscale(d,w));err+=w*e
    return v[0]-delta*qabs(vg)-err
todo=[(Q(0),Q(4),0)];leaves=[];min_margin=None
while todo:
    l,h,dep=todo.pop();v=check(l,h)
    if v>=0:
        leaves.append([str(l),str(h)]);min_margin=v if min_margin is None else min(min_margin,v)
    else:
        if dep>=24:raise AssertionError((float(l),float(h),float(v)))
        mid=(l+h)/2;todo.append((mid,h,dep+1));todo.append((l,mid,dep+1))
print("PASS EDGE",a.type,len(leaves),float(min_margin),flush=True)
a.out.write_text(json.dumps({"type":a.type,"intervals":len(leaves),"minimum_margin":str(min_margin),"leaves":leaves}))
