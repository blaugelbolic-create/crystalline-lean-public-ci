"""Numerical off-grid adversarial test of the amplitude-cone candidate.
Conservative shifts cover observed violations only, not a proof over all gaps.
"""
import json,sys,os
from pathlib import Path
from fractions import Fraction as Q
import numpy as np
from scipy.optimize import minimize,minimize_scalar
from cone import K,data,budget,diag
from cone_engine import J_cont,Grid
z=json.load(open(sys.argv[1]))['results'][-1]
kernels=[(tuple((Q(a),Q(w)) for a,w in r['amplitude']),r['gamma']) for r in z['active']]
f=lambda t:sum(w*K(k,t) for k,w in kernels)
A={1:z['A1'],2:z['A2']};V={(1,1):0.,(1,2):-z['V'],(2,1):z['V'],(2,2):0.}
B=z['beta0'];b3,c3,y3=z['rank3']
def slack(l,c,r,x,y):
    if x<0 or y<0:return 1+abs(min(x,y))
    e=0.
    if c==2:e+=2*J_cont([-x,y],[l/2,r/2],1.5e-6)
    if l==2:e+=2*J_cont([x,x+y],[c/2,r],.75e-6)
    if r==2:e+=2*J_cont([-y,-x-y],[c/2,l],.75e-6)
    return e+B*(x+y)/2 + l*c*f(x)+c*r*f(y)+2*l*r*f(x+y)-A[c]-V[l,c]+V[c,r]
gs,t3,j3=data(.04);minima={};bad={1:0.,2:0.}
for l,c,r,x,y,e in gs:
    s=e+B*(x+y)/2+l*c*f(x)+c*r*f(y)+2*l*r*f(x+y)-A[c]-V[l,c]+V[c,r]
    # Choose spatially distinct low minima; independently evaluate continuous primal.
    chosen=[]
    for i in np.argsort(s):
        if all(np.hypot(x[i]-a,y[i]-b)>.12 for a,b in chosen):chosen.append((x[i],y[i]))
        if len(chosen)==10:break
    best=float(s.min());point=(float(x[s.argmin()]),float(y[s.argmin()]))
    for xy in chosen:
        m=minimize(lambda q:slack(l,c,r,*q),xy,method='Nelder-Mead',options={'xatol':1e-8,'fatol':1e-12,'maxiter':220})
        if m.fun<best:best=float(m.fun);point=tuple(map(float,m.x))
    minima[f'{l}{c}{r}']=dict(slack=best,point=point);bad[c]=max(bad[c],-best)
    print('TRIPLE',l,c,r,best,point,flush=True)
rankbad=0.
for (l,r),v in j3.items():
    jj=(l==2)+(r==2)
    def h(t):
        t=abs(t);e=0.
        if l==2:e+=2*J_cont([t],[r],1e-7)
        if r==2:e+=2*J_cont([-t],[l],1e-7)
        return 2*l*r*f(t)+b3*t-c3-y3*jj+e
    vals=v+2*l*r*f(t3)+b3*t3-c3-y3*jj
    best=float(vals.min())
    for i in np.argsort(vals)[:8]:
        t=float(t3[i]);m=minimize_scalar(h,bounds=(max(0.,t-.04),t+.04),method='bounded',options={'xatol':1e-11});best=min(best,float(m.fun))
    rankbad=max(rankbad,-best);minima[f'rank_{l}{r}']=best;print('RANK',l,r,best,flush=True)
tailbad=[];tt=np.arange(0,45.001,.001)
for k,(b,c,y) in enumerate(z['tails'],4):
    vbad=0.
    for j in range(3):
        def h(t):return 2*2**j*f(t)+b*t-c-y*j
        vals=h(tt);best=float(vals.min())
        for i in np.argsort(vals)[:3]:
            t=float(tt[i]);m=minimize_scalar(h,bounds=(max(0,t-.005),t+.005),method='bounded',options={'xatol':1e-11});best=min(best,float(m.fun))
        vbad=max(vbad,-best)
    tailbad.append(vbad)
print('TAIL WORST',max(tailbad),flush=True)
# Use the same conservative observed-margin convention as V038; extra safety
# on the triple constants because the final rigorous proof will use intervals.
z['A1_safe']=A[1]-bad[1]-2e-7;z['A2_safe']=A[2]-bad[2]-2e-7
z['rank3_safe']=[b3,c3-rankbad-1e-9,y3]
z['tails_safe']=[[b,c-v-1e-10 if c>0 else c,y] for (b,c,y),v in zip(z['tails'],tailbad)]
beta=B+3*b3+sum(k*b for k,(b,c,y) in enumerate(z['tails_safe'],4))
a1=z['A1_safe']+z['rank3_safe'][1]+sum(c for b,c,y in z['tails_safe'])
a2=z['A2_safe']+z['rank3_safe'][1]+2*y3+sum(c+2*y for b,c,y in z['tails_safe'])
G=sum(w*float(diag(k)) for k,w in kernels);KK=sum(w*float(budget(k)-2*diag(k)) for k,w in kernels)
d0=.85763152378920-3.2e-6*30.4247;b=d0-beta-KK;a=a2-a1
S=(2*b-1+a2)/(1+a2-2*a1+2*G)
D=lambda M:(b+a+G+(2*G-a)*(M-3)/2)/(1-a1+2*a)
z.update(worst=minima,observed_violations={'triple':bad,'rank3':rankbad,'tails':tailbad},S_safe=S,Dclass_safe=D(4/3),DCGdL_safe=D(1.3208),DBatchelor_safe=D(1.284792744352171),proof_status='numerical off-grid falsification and observed-margin shift; not continuous certification')
assert a>2*G>0
print('SHIFTED',S,D(4/3),D(1.3208),D(1.284792744352171),flush=True)
Path('cone-falsified-shifted.json').write_text(json.dumps(z,indent=2))
