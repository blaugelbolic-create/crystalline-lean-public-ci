"""Exact rational regression of the common compression and leakage rank.
Not a proof of the Lean candidate, the actual crystalline supply, or GRH.
Requires SymPy.
"""
import sympy as s
from random import Random
r=Random(1708)
count=0
noninv=0
for n in range(2,7):
    for d in range(1,n):
        for _ in range(6):
            def mat(a,b):
                return s.Matrix(a,b,lambda i,j:r.randrange(-4,5))
            def inj(a,b):
                while True:
                    M=mat(a,b)
                    if M.rank()==b:
                        return M
            U1=inj(d+1,d)
            U2=inj(n-d+1,n-d)
            u=s.diag(U1,U2)
            while True:
                A=mat(n,n+1)
                if A.rank()==n:
                    break
            gamma=s.Rational(r.randrange(1,8),r.randrange(1,6))
            k=s.Integer(r.randrange(1,7))
            G=u.T*u
            X=u*G.inv()*gamma*A+(s.eye(n+2)-u*G.inv()*u.T)*mat(n+2,n+1)
            L=u[:,:d]
            B=u[:,d:]
            Gs=L.T*L
            C=k*Gs.inv()*L.T*X*X.T*L
            AA=A*A.T
            assert Gs.det()*C.det()==(gamma**2)**d*k**d*AA[:d,:d].det()
            assert (B.T*X*X.T*L).rank()==AA[d:,:d].rank()
            noninv+=int(AA[d:,:d]!=s.zeros(n-d,d))
            count+=1
assert count==noninv==90
# Metric compatibility cannot be omitted from identification of the
# transported complement with the genuine orthogonal complement.
u=s.Matrix([[1,1],[0,1]])
A=s.eye(2)
X=u.T.inv()*A
L=u[:,0]
W=s.eye(2)-L*(L.T*L).inv()*L.T
assert (W*X*X.T*L).rank()==1
assert (A*A.T)[1:,:1].rank()==0
print("90 exact rational regressions passed, all non-invariant common Grams.")
print("Metric counterexample: actual leakage rank 1, source rank 0.")
