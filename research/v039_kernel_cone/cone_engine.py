"""Public-source numerical localizer engine for the mixed-amplitude experiment.
Use the independently pinned public row-factor decoder in the repository.
All floating point calculations are proposal generation only.
"""
import io,sys,hashlib,urllib.request,os
from pathlib import Path
import numpy as np
root=Path(os.environ.get('ZETA_SRC',Path(__file__).resolve().parents[2]))
base=root/'research'
sys.path.insert(0,str(base/'v029_moment_binding'))
sys.path.insert(0,str(base/'v029_joint_neighborhood'))
from check import URL
local=root/'upstream'/'Solution.lean'
if local.is_file():raw=local.read_bytes()
else:
    with urllib.request.urlopen(URL,timeout=120) as f:raw=f.read()
assert hashlib.sha256(raw).hexdigest()=="0da025d6566551886ec217c4c19f2c8335ae256cb6a81e5a0130c8b0d25c5784"
original_open=urllib.request.urlopen
def pinned(url,*args,**kw):
    assert url==URL
    return io.BytesIO(raw)
urllib.request.urlopen=pinned
try:import scan
finally:urllib.request.urlopen=original_open
def moments(t):
    M=scan.mat(float(t));v=M[:,0];D=M@scan.B
    A=(D.conj().T@D).real;z=(D.conj().T@v).real;b=float(np.vdot(v,v).real)
    return A,z,b
def J_cont(ts,weights,pen):
    mom=[moments(t) for t in ts]
    H=pen*np.eye(68);v=np.zeros(68);b=0.
    for (a,z,c),w in zip(mom,weights):H+=w*a;v+=w*z;b+=w*c
    return b-v@np.linalg.solve(H,v)
class Grid:
    def __init__(self,step,kmax):
        self.kmax=kmax;n=2*kmax+1
        self.H=np.empty((n,68,68));self.v=np.empty((n,68));self.b=np.empty(n)
        for k in range(-kmax,kmax+1):
            self.H[k+kmax],self.v[k+kmax],self.b[k+kmax]=moments(k*step)
    def J(self,ks,ws,pen):
        N=len(ks[0]);y=np.empty(N);eye=np.eye(68)
        for lo in range(0,N,1500):
            hi=min(N,lo+1500);k=[np.asarray(z[lo:hi])+self.kmax for z in ks]
            H=pen*np.broadcast_to(eye,(hi-lo,68,68)).copy();v=np.zeros((hi-lo,68));b=np.zeros(hi-lo)
            for ii,w in zip(k,ws):
                H+=w*self.H[ii];v+=w*self.v[ii];b+=w*self.b[ii]
            y[lo:hi]=b-np.einsum('bi,bi->b',v,np.linalg.solve(H,v[...,None])[...,0])
        return y
