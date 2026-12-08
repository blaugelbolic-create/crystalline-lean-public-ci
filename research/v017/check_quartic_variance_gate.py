"""Exact arithmetic for two positive quartic lag-density witnesses.
Requires sympy. Uses v0.17 Thm 8.1 and the interval multiplier (6);
does not establish the analytic variance input.
"""
import sympy as S
u,v=S.symbols("u v")
Q=S.Rational
c=Q(7,6)
sinlo=c-c**3/6+c**5/120-c**7/5040
assert sinlo>0
F_upper=Q(355,113)*c/sinlo**2
def witness(A,b,d,B,expected_J,expected_C,expected_C0,claimed):
    # |P_n(x)| <= 1 on [-1,1], hence strict positivity.
    assert 1-b-d>0 and 1<A<Q(3,2)
    g=(1-b*S.legendre(2,2*u/A-1)-d*S.legendre(4,2*u/A-1))/A
    assert S.integrate(g,(u,0,A))==1
    k=S.integrate(S.expand(g*g.subs(u,u+v)),(u,0,A-v)).expand()
    J=S.integrate(g*g,(u,0,A))+2*S.integrate(v*k,(v,0,A))
    C=2*S.integrate(v*k,(v,1,A))
    C0=2*S.integrate(k,(v,1,A))
    assert (J,C,C0)==(expected_J,expected_C,expected_C0)
    D=Q(3,2)*C0-C
    lower=2-J-(B*F_upper-1)*C
    assert lower>claimed>Q("0.7149180384")
    print("A,b,d,B:",A,b,d,B)
    for name,val in [("J",J),("C",C),("C0",C0),("D",D),("D/C",D/C),
                    ("B-D/C",B-D/C),("BC-D",B*C-D),("simple lower",lower)]:
        print(name,val,float(val))
witness(Q(61,50),Q(679,1000),Q(299,1000),Q(143,100),
        Q(1467939533937,1174250000000),
        Q(75107143140125325915849823,11235150858690400965750000000),
        Q(1023180178864382743633,160502155124148585225000),
        Q("0.715129"))
witness(Q(31,25),Q(695,1000),Q(277,1000),Q(5,4),
        Q(74118168781,59675000000),
        Q(825480768451443493761,98611528277377620312500),
        Q(16281583416305343,2049070717452002500),
        Q("0.720973"))
