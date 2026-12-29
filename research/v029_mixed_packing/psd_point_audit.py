"""V033: exact dyadic PSD multipliers for the actual shared rank-one factor.
Diagnostic at selected hard points, not uniform interval coverage.
"""
import json,sys
from pathlib import Path
import cvxpy as cp
from mix_core import *
from functools import lru_cache

# X(p)=[1,z*;z,Q] is an outer product for the actual factor values.
# Relaxation X>=0. A Gram multiplier S>=0 preserves validity.
def gram_coeff(R):
    # S=R*R, exact dyadic complex arithmetic; no eigenvalue assertion is used.
    bits=30;U=np.rint(R.real*2**bits).astype(np.int64);V=np.rint(R.imag*2**bits).astype(np.int64)
    def dot(i,j):
        return (Q(sum(int(u)*int(v)+int(a)*int(b) for u,v,a,b in zip(U[:,i],U[:,j],V[:,i],V[:,j])),2**(2*bits)),
                Q(sum(int(u)*int(b)-int(a)*int(v) for u,v,a,b in zip(U[:,i],U[:,j],V[:,i],V[:,j])),2**(2*bits)))
    c=[Q(0)]*68
    for i in range(4):
        r,j=dot(0,i+1);c[16+2*i]=2*r;c[17+2*i]=-2*j
        c[52+i]=dot(i+1,i+1)[0]
    k=56
    for i in range(4):
        for j in range(i+1,4):
            re,im=dot(i+1,j+1);c[k]=2*re;c[k+1]=2*im;k+=2
    return dot(0,0)[0],c
def solve(ts,ws,pen,g,h):
    data=[numeric_mat(float(a*g+b*h))[:2] for a,b in ts]
    H=np.eye(68)*float(pen);q=np.zeros(68)
    for w,(b,M) in zip(ws,data):
        H+=float(w)*M.T@M;q+=float(w)*M.T@b
    p0=np.linalg.solve(H,-q)
    base=2*(sum(float(w)*np.linalg.norm(b+M@p0)**2 for w,(b,M) in zip(ws,data))+float(pen)*np.linalg.norm(p0)**2)
    p=cp.Variable(68)
    z=p[16:24:2]+1j*p[17:24:2]
    Qm=cp.diag(p[52:56]);k=56
    for i in range(4):
        for j in range(i+1,4):
            C=np.zeros((4,4));C[i,j]=1
            Qm=Qm+p[k]*(C+C.T)+1j*p[k+1]*(C-C.T);k+=2
    X=cp.bmat([[np.ones((1,1)),cp.reshape(cp.conj(z),(1,4),order='C')],[cp.reshape(z,(4,1),order='C'),Qm]])
    constraint=X>>0
    prob=cp.Problem(cp.Minimize(2*(sum(float(w)*cp.sum_squares(b+M@p) for w,(b,M) in zip(ws,data))+float(pen)*cp.sum_squares(p))),[constraint])
    prob.solve(solver='CLARABEL',tol_gap_abs=1e-10,tol_gap_rel=1e-10,tol_feas=1e-10,max_iter=150)
    assert constraint.dual_value is not None
    S=constraint.dual_value;S=(S+S.conj().T)/2
    ev,V=np.linalg.eigh(S);R=np.sqrt(np.maximum(ev,0))[:,None]*V.conj().T
    # Certify point lower bound via exact arithmetic with the original fixed-point row intervals.
    best=None
    for scale0 in (0.,1.,2.):
        s0,L=gram_coeff(np.sqrt(scale0)*R);Lc=np.array([float(x) for x in L])
        p1=np.linalg.solve(H,-q+Lc/4)
        ss=[qzero() for _ in range(69)];ns=Q(0)
        for (a,b),w,(v,M) in zip(ts,ws,data):
            Y=quant(v+M@p1)
            vt,dt=v_dv_signed(a*g+b*h)
            vv,_,_,_=stats(Y,vt,dt)
            ss=[qadd(x,qscale(y,w)) for x,y in zip(ss,vv)]
            ns+=w*qdot(Y,Y)
        r2=sum(qabs(qadd(x,(-l/4,-l/4)))**2 for x,l in zip(ss[1:],L))
        cert=4*ss[0][0]-2*ns-2*r2/pen-s0
        if best is None or cert>best[0]:best=(cert,scale0)
    return base,float(prob.value),float(best[0]),best[1]
def terms(l,c,r):
    a=[]
    if c==2:a.append(([(-1,0),(0,1)],[Q(l,2),Q(r,2)],LAMBDA/2))
    if l==2:a.append(([(1,0),(1,1)],[Q(c,2),Q(r)],LAMBDA/4))
    if r==2:a.append(([(0,-1),(-1,-1)],[Q(c,2),Q(l)],LAMBDA/4))
    return a
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--pattern',required=True);p.add_argument('--out',type=Path,required=True);ar=p.parse_args()
    l,c,r=map(int,ar.pattern)
    # First locate low-margin points while preserving both nearest and second neighbors.
    xx=np.linspace(0,6,25);cand=[]
    for gf in xx:
        for hf in xx:
            base=0
            for ts,ws,pen in terms(l,c,r):
                data=[numeric_mat(a*gf+b*hf)[:2] for a,b in ts]
                H=np.eye(68)*float(pen);q=np.zeros(68)
                for w,(b,M) in zip(ws,data):H+=float(w)*M.T@M;q+=float(w)*M.T@b
                v=np.linalg.solve(H,-q)
                base+=2*(sum(float(w)*np.linalg.norm(b+M@v)**2 for w,(b,M) in zip(ws,data))+float(pen)*np.linalg.norm(v)**2)
            pair=sum(float(ga)*(l*c*np.sinc(float(al)*gf)**2+c*r*np.sinc(float(al)*hf)**2+2*l*r*np.sinc(float(al)*(gf+hf))**2) for al,ga in GAM)
            margin=base+float(BETA)*(gf+hf)/2+pair-float(Aclass[c]+Pot[l,c]-Pot[c,r])
            cand.append((margin,gf,hf))
    chosen=sorted(cand)[:32];rows=[]
    for m,gf,hf in chosen:
        g,h=Q(gf),Q(hf);a=[solve(ts,ws,pen,g,h) for ts,ws,pen in terms(l,c,r)]
        delta=sum(x[2]-x[0] for x in a)
        row={'g':gf,'h':hf,'old_margin':m,'certified_delta_from_numerical_base':delta,'parts':a}
        rows.append(row);print(ar.pattern,row,flush=True)
    ar.out.write_text(json.dumps(rows,indent=2))
    print("PSD POINT AUDIT",ar.pattern,"min sampled delta",min(x['certified_delta_from_numerical_base'] for x in rows),"max",max(x['certified_delta_from_numerical_base'] for x in rows),flush=True)
