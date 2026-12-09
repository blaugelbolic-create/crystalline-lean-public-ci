"""Exact rational group-ring tests. Cyclic finite models, not automorphic data."""
from itertools import combinations
from math import gcd,lcm
from functools import reduce
from sympy import Matrix, divisors, mobius
from sympy.matrices.normalforms import hermite_normal_form

def subsets(a):
    for k in range(len(a)+1):
        yield from combinations(a,k)

def ramanujan(d,k):
    return sum(int(a*mobius(d//a)) for a in divisors(gcd(d,k)))

def coeff(n,ds):
    return Matrix([sum(ramanujan(d,k) for d in ds) for k in range(n)])

def absden(n,v):
    return n//reduce(gcd,[n]+[int(x) for x in v])

def basis(n,good):
    v=coeff(n,good)
    M=Matrix(n,n,lambda i,j:v[(i-j)%n])
    H=hermite_normal_form(M)
    if H.cols==0: return H, [], None
    rows=list(H.T.rref()[1])
    return H,rows,H.extract(rows,list(range(H.cols))).inv()

def relative(n,good,cut,bas=None):
    H,rows,inv=bas or basis(n,good)
    v=coeff(n,cut)
    if not rows:
        assert v==Matrix.zeros(n,1)
        return 1
    x=inv*v.extract(rows,[0])
    assert H*x==v
    return lcm(*[int(t.q) for t in x])

def main():
    tests=0; improvements=0; maxfactor=1; example=None; gcd_improve=0
    for n in range(2,25):
        for good in subsets(divisors(n)):
            if not good: continue
            bas=basis(n,good)
            for cut in subsets(good):
                comp=tuple(d for d in good if d not in cut)
                r=relative(n,good,cut,bas)
                ar=absden(n,coeff(n,cut)); ac=absden(n,coeff(n,comp))
                assert n%r==0 and gcd(ar,ac)%r==0
                assert r==relative(n,good,comp,bas)
                tests+=1
                if r<ar and cut and comp:
                    improvements+=1
                    if ar//r>maxfactor: maxfactor=ar//r;example=(n,good,cut,ar,r)
                if r<gcd(ar,ac):gcd_improve+=1
    assert relative(6,(1,2),(1,))==2
    assert absden(6,coeff(6,(1,)))==6
    print('exact relative-lattice comparisons:',tests)
    print('nontrivial cuts with strictly smaller absolute denominator:',improvements)
    print('strict improvement over gcd of complementary absolute denominators:',gcd_improve)
    print('largest factor and example:',maxfactor,example)
    print('C6 trivial/sign absolute=6, relative=2')
    def gl(n,q):return q**(n*(n-1)//2)*__import__('math').prod(q**i-1 for i in range(1,n+1))
    for q in (2,3,5,7,11,101):
        for r in range(1,7):
            for t in range(1,5):
                assert gl(r*t,q)%gl(r,q)==0
    print('GL order divisibility checks:',6*6*4)
if __name__=='__main__':main()
