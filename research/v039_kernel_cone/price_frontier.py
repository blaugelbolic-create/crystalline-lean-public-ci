"""Exploratory paired Fourier energy cone for retained localizers.
All candidate kernels are globally nonnegative squares of real bandlimited
amplitudes; exact rational Montgomery budgets. Grid LP and local numerical
falsification are NOT a continuous interval proof or a zeta theorem.
"""
from fractions import Fraction as Q
import itertools,json,os,sys,time
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from scipy import sparse
# For an amplitude phi = sum_i w_i unif[-a_i/2,a_i/2], f=|F phi|^2.
# R_ab = int phi_a phi_b + double int |u-v| phi_a(u)phi_b(v) du dv.
def R(a,b):
    a,b=max(a,b),min(a,b)
    return 1/a+a/4+b*b/(12*a)
def budget(k):
    return sum(w*v*R(a,b) for a,w in k for b,v in k)
def diag(k):return sum(w for a,w in k)**2
def K(k,t):
    return sum(float(w)*np.sinc(float(a)*np.asarray(t)) for a,w in k)**2
def families():
    widths=list(map(Q,['1/4','2/5','1/2','3/5','7/10','3/4','4/5','7/8','47/50','99/100']))
    old=[((a,Q(1)),) for a in widths]
    # Two-width amplitudes. Both positive and signed mixture coefficients are
    # allowed because it is the entire amplitude that is squared.
    new=[]
    for a,b in itertools.combinations(map(Q,['2/5','1/2','3/5','7/10','4/5','9/10','99/100']),2):
        for w in [Q(-1,2),Q(1,4),Q(1,2),Q(3,4),Q(3,2)]:
            new.append(((a,w),(b,1-w)))
    # Difference modes are positive and zero at origin.
    new += [((a,Q(1)),(b,Q(-1))) for a,b in itertools.combinations(map(Q,['1/2','3/4','99/100']),2)]
    return old,new
# Exact sanity checks on the cost formula: independently integrate the polynomial
# inner primitive by direct rational piecewise quadrature.
def integral_abs(a,b):
    # For |x|<=b/2, avg_y |x-y| = x^2/b+b/4; elsewhere = |x|.
    A=max(a,b);B=min(a,b)
    return 2/A*(B*B/24+B*B/8+(A*A-B*B)/8)
def sanity():
    old,new=families()
    for k in old+new:
        for a,w in k:
            for b,v in k:assert R(a,b)==1/max(a,b)+integral_abs(a,b)
        assert all(0<a<=1 for a,w in k)
        assert budget(k)>0
    assert all(budget(k)==1/k[0][0]+k[0][0]/3 for k in old)
    # This kernel is globally admissible and has a strictly smaller budget
    # than all normalized single Fejer kernels with width <=1.
    k=((Q(1,2),Q(1,10)),(Q(1),Q(9,10)))
    assert diag(k)==1 and budget(k)<Q(4,3)
    print('EXACT kernel budget demo',budget(k),'vs',Q(4,3),flush=True)
    return old,new
def load_engine():
    root=Path(os.environ['ZETA_SRC']).resolve()
    # Localizer module may be bundled beside this file; local private test uses
    # the independently supplied audit engine. Never rely on unsafe pickle.
    sys.path.insert(0,str(Path(os.environ.get('LOCALIZER_ENGINE',Path(__file__).parent))))
    from cone_engine import Grid,J_cont
    return Grid,J_cont
def data(step):
    Grid,J_cont=load_engine();N=round(12/step);step=12/N
    t=time.monotonic();G=Grid(step,2*N)
    i,j=np.meshgrid(np.arange(N+1),np.arange(N+1),indexing='ij')
    i=i.ravel();j=j.ravel();x=i*step;y=j*step
    groups=[]
    for l,c,r in itertools.product((1,2),repeat=3):
        if l>r:continue
        f=np.zeros(len(i))
        if c==2:f+=2*G.J([-i,j],[l/2,r/2],1.5e-6)
        if l==2:f+=2*G.J([i,i+j],[c/2,r],.75e-6)
        if r==2:f+=2*G.J([-j,-i-j],[c/2,l],.75e-6)
        groups.append((l,c,r,x,y,f))
    # Rank 3: grid cached at step/3 (always include 0).
    tt=np.arange(0,20,step/3);J={}
    H=Grid(step/3,len(tt)-1)
    for l,r in [(1,1),(1,2),(2,2)]:
        idx=np.arange(len(tt));v=np.zeros(len(tt))
        if l==2:v+=2*H.J([idx],[r],1e-7)
        if r==2:v+=2*H.J([-idx],[l],1e-7)
        J[l,r]=v
    # Add adversarial continuous gap locations and a small neighbourhood
    # directly to the shared LP rather than lowering every local constant.
    adversary=os.environ.get('CONE_ADVERSARY')
    if adversary:
        problems=json.load(open(adversary))['worst']
        more=[]
        for l,c,r,x,y,f in groups:
            key=f'{l}{c}{r}';point=problems.get(key,{}).get('point')
            if point:
                xx=[];yy=[];ee=[]
                for dx,dy in itertools.product((-.02,-.01,0,.01,.02),repeat=2):
                    u,v=max(0,point[0]+dx),max(0,point[1]+dy);q=0.
                    if c==2:q+=2*J_cont([-u,v],[l/2,r/2],1.5e-6)
                    if l==2:q+=2*J_cont([u,u+v],[c/2,r],.75e-6)
                    if r==2:q+=2*J_cont([-v,-u-v],[c/2,l],.75e-6)
                    xx.append(u);yy.append(v);ee.append(q)
                x=np.r_[x,xx];y=np.r_[y,yy];f=np.r_[f,ee]
            more.append((l,c,r,x,y,f))
        groups=more
    print('PRECOMPUTED',step,len(x),len(tt),'s',time.monotonic()-t,flush=True)
    return groups,tt,J
def solve(kernels,dat, label):
    groups,t3,J=dat;m=len(kernels);U=1e-6;Kmax=28
    i3=4+m;it=i3+3;nv=it+3*(Kmax-3)
    # Row counts are large: separate cuts rather than materialize all constraints.
    # Each block stores dense kernel evaluations, plus sparse few nonkernel entries.
    blocks=[];features=[];vv={(1,1):0,(1,2):-1,(2,1):1,(2,2):0}
    for l,c,r,x,y,e in groups:
        M=np.empty((len(x),m))
        for z,k in enumerate(kernels):M[:,z]=-(l*c*K(k,x)+c*r*K(k,y)+2*l*r*K(k,x+y))
        features.append([(x,l*c),(y,c*r),(x+y,2*l*r)])
        blocks.append((M,{c-1:np.ones(len(x)),2:np.full(len(x),vv[l,c]-vv[c,r]),3:-(x+y)/2},e/U))
    for (l,r),v in J.items():
        M=np.column_stack([-2*l*r*K(k,t3) for k in kernels])
        features.append([(t3,2*l*r)])
        blocks.append((M,{i3:-t3,i3+1:np.ones(len(t3)),i3+2:np.full(len(t3),(l==2)+(r==2))},v/U))
    tt=np.linspace(0,45,1801)
    base=np.column_stack([K(k,tt) for k in kernels]);zeros=np.zeros(len(tt))
    for k in range(4,Kmax+1):
        a=it+3*(k-4)
        for j in range(3):
            features.append([(tt,2*2**j)])
            blocks.append((-2*(2**j)*base,{a:-tt,a+1:np.ones(len(tt)),a+2:np.full(len(tt),j)},zeros))
    # nonkernel finite-domain tail controls; beta length alone beyond 12.
    fixed=[];bfix=[]
    for j in (0,1):
        for z in (-2,2):
            row=np.zeros(nv);row[j]=1;row[2]=z;row[3]=-6;fixed.append(row);bfix.append(0)
    # All local constants for b and c positive except potentials and y.
    # High t tail radii may exceed grid; enforce b*45>=c+2y and c.
    for k in range(4,Kmax+1):
        a=it+3*(k-4)
        for j in (0,2):
            row=np.zeros(nv);row[a]=-45;row[a+1]=1;row[a+2]=j;fixed.append(row);bfix.append(0)
    for j in (0,2):
        row=np.zeros(nv);row[i3]=-float(t3[-1]);row[i3+1]=1;row[i3+2]=j;fixed.append(row);bfix.append(0)
    coeff=[np.zeros(nv) for _ in range(5)]
    beta,KK,a1,a2,G=coeff
    beta[3]=1;beta[i3]=3;a1[0]=1;a1[i3+1]=1;a2[1]=1;a2[i3+1]=1;a2[i3+2]=2
    for j,k in enumerate(kernels):KK[4+j]=float(budget(k)-2*diag(k));G[4+j]=float(diag(k))
    for k in range(4,Kmax+1):
        a=it+3*(k-4);beta[a]=k;a1[a+1]=1;a2[a+1]=1;a2[a+2]=2
    # A finite bounded LP search, all coefficients in micro units. Restrict
    # bounds liberally to avoid unbounded relaxed cut iterations.
    bd=[(-1e5,1e5)]*3+[(0,1e5)]+[(0,1e5)]*m+[(0,1e5),(0,1e5),(-1e5,1e5)]*(Kmax-2)
    assert len(bd)==nv
    act=[set(np.linspace(0,len(b)-1,min(20,len(b)),dtype=int)) for _,_,b in blocks]
    d0=.85763152378920-3.2e-6*30.4247
    target=os.environ.get('TARGET','S');Mtarget=1.3208
    lam=.716 if target=='S' else .858
    def aggregate(x):
        B,F,A1,A2,GG=[float(c@x)*U for c in coeff]
        b=d0-B-F;a=A2-A1;S=(2*b-1+A2)/(1+A2-2*A1+2*GG)
        D=lambda M:(b+a+GG+(2*GG-a)*(M-3)/2)/(1-A1+2*a)
        return S,D(4/3),D(1.3208),D(1.284792744352171),dict(a1=A1,a2=A2,beta=B,K=F,G=GG)
    for itn in range(220):
        rr=[np.asarray(fixed)];bb=[np.asarray(bfix)]
        for (mat,cs,br),a in zip(blocks,act):
            ii=np.array(sorted(a));r=np.zeros((len(ii),nv));r[:,4:4+m]=mat[ii,:]
            for j,v in cs.items():r[:,j]=v[ii]
            rr.append(r);bb.append(br[ii])
        obj= -U*(-2*beta-2*KK+a2-lam*(a2-2*a1+2*G)) if target=='S' else -U*(-beta-KK+(5-Mtarget)/2*(a2-a1)+(Mtarget-2)*G-lam*(2*a2-3*a1))
        res=linprog(obj,A_ub=sparse.csr_matrix(np.vstack(rr)),b_ub=np.concatenate(bb),bounds=bd,method='highs',options={'primal_feasibility_tolerance':1e-8,'dual_feasibility_tolerance':1e-8})
        if not res.success:raise RuntimeError(res.message)
        x=res.x;ss=aggregate(x);worst=-1e30;extra=0
        for (mat,cs,br),a in zip(blocks,act):
            v=mat@x[4:4+m]-br
            for j,w in cs.items():v+=w*x[j]
            worst=max(worst,float(v.max()))
            for i in np.argpartition(v,-min(4,len(v)))[-min(4,len(v)):]:
                if v[i]>1e-7 and int(i) not in a:a.add(int(i));extra+=1
        if itn%10==0 or not extra:print(label,'iter',itn,'S',ss[0],'worst grid violation micro',worst,'new cuts',extra,'rows',sum(map(len,act)),flush=True)
        val=ss[0] if target=='S' else ss[2]
        if not extra and abs(val-lam)<1e-11:break
        lam=val
    else: raise RuntimeError('cut-loop limit')
    assert worst<1e-5
    out=dict(label=label,grid_only=True,iterations=itn+1,worst_grid_violation=worst,S=ss[0],Dclass=ss[1],DCGdL=ss[2],DBatchelor=ss[3],aggregate=ss[4],active=[{'amplitude':[[str(a),str(w)] for a,w in k],'budget':str(budget(k)),'diagonal':str(diag(k)),'gamma':float(x[4+j]*U)} for j,k in enumerate(kernels) if x[4+j]>1e-6],A1=float(x[0]*U),A2=float(x[1]*U),V=float(x[2]*U),beta0=float(x[3]*U),rank3=list(map(float,x[i3:i3+3]*U)),tails=[list(map(float,x[it+3*j:it+3*j+3]*U)) for j in range(Kmax-3)])
    # Reduced-cost separation over the entire PSD Gram cone on the fixed width basis.
    # For x=gamma of the additional square, reduced cost = c - y^T A.
    # Dual multipliers y <= 0. No claims of continuous optimality from grid.
    widths=list(map(Q,['1/5','1/4','3/10','7/20','2/5','9/20','1/2','11/20','3/5','13/20','7/10','3/4','4/5','17/20','9/10','19/20','99/100']))
    cost=np.array([[float(R(a,b)) for b in widths] for a in widths])
    P=2*U*(cost+(lam-2)*np.ones((len(widths),len(widths)))) if target=='S' else U*(cost-Mtarget*np.ones((len(widths),len(widths))))
    pos=len(fixed);dual=res.ineqlin.marginals
    for fs,a in zip(features,act):
        ii=np.array(sorted(a));d=dual[pos:pos+len(ii)];pos+=len(ii)
        for t,w in fs:
            M=np.sinc(np.outer(t[ii],list(map(float,widths))))
            P+=w*M.T@(d[:,None]*M)
    assert pos==len(dual)
    vals,vecs=np.linalg.eigh((P+P.T)/2)
    # Check against actual LP reduced cost of existing columns when they are expressible on this basis.
    for j,k in enumerate(kernels):
        if all(a in widths for a,w in k):
            v=np.zeros(len(widths))
            for a,w in k:v[widths.index(a)]+=float(w)
            direct=obj[4+j]-dual@np.vstack(rr)[:,4+j]
            assert abs(v@P@v-direct)<2e-10,(j,v@P@v,direct)
    new=[]
    for val,v in zip(vals,vecs.T):
        if val>=-1e-10:continue
        v=v/max(abs(v))
        w=tuple((a,Q(round(z*10000),10000)) for a,z in zip(widths,v) if round(z*10000))
        vv=np.array([float(dict(w).get(a,0)) for a in widths])
        if vv@P@vv < -1e-10:new.append(w)
    out.update(target=target,pricing_eigenvalues=vals.tolist(),pricing_columns=[[[str(a),str(w)] for a,w in k] for k in new])
    print('GRAM_PRICING',label,vals[:5],len(new),flush=True)
    # Preserve checked conditions used by the existing count projection.
    assert out['aggregate']['a2']-out['aggregate']['a1']>2*out['aggregate']['G']>0
    return out
if __name__=='__main__':
    old,new=sanity()
    previous=json.load(open(os.environ.get('CONE_ACTIVE','cone-exchange-results.json')))['results'][-1]
    chosen=[tuple((Q(a),Q(w)) for a,w in c['amplitude']) for c in previous['active']]
    chosen=list(dict.fromkeys(old+chosen))
    dat=data(float(os.environ.get('CONE_STEP','0.12')))
    results=[]
    for j in range(int(os.environ.get('PRICING_ROUNDS','8'))):
        x=solve(chosen,dat,f'gram-{j}');results.append(x)
        Path(os.environ.get('CONE_OUTPUT','gram-results.json')).write_text(json.dumps({'grid_only':True,'results':results},indent=2))
        additional=[tuple((Q(a),Q(w)) for a,w in k) for k in x['pricing_columns']]
        added=[k for k in additional if k not in chosen]
        print('PRICING_ROUND',j,'S',x['S'],'new',len(added),flush=True)
        if not added:break
        chosen+=added
