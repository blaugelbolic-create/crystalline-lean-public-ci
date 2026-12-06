# Fixed-conductor evaluation of the verified depth-index cap

Status 2026-12-06: conventional mathematical deduction, not an
asymptotic Lean theorem. The exact finite cap and its common gauge/index
supplier were verified in run 47677468785. This evaluation strengthens
the earlier Chebyshev majorant 4 log 4. No optimality claim about the
actual lattice index, no GRH input and no novelty claim.

Fix the original parameter P. Let q be the least common multiple of
N0 and the conductor of the fixed quadratic character chiK(d,.).
Let delta_P be the number of reduced classes c modulo q satisfying
c=-1 modulo N0 and chiK(d,c)=-1, divided by phi(q).
Then 0<=delta_P<=min(1/2,1/phi(N0)).

Claim: the *explicit depth-index cap* satisfies

    splitDepthIndexCap(D)/(f*a) = 2 delta_P + o_P(1)

uniformly over the original admissible data as x tends to infinity.

Source definitions: pinned upstream 72fead102f663d5c7a407964a13dc0cf9d977207,
New/Curve/LiveSum.lean (ceilLogM, IsServed, IsShortPrime, jetCeil, o0);
New/Data/AdmissibleData.lean (placeOfInt, scale, N1).
Verified extension CrystallineSplitDepthLocal.lean and
CrystallineSplitDepthProvider.lean at 5d67922b20d4c4b4664fbc3f62cf21678a3e0340.

Proof. Write L=log b, u=log x1, y=log x and s_p=ceilLogM(p).
The nonnegative remainder terms in the explicit cap, after dividing by
fa, are bounded by

    O_P(m^2 L/k)                              Fourier
    O_P(m (1+y)^3/k + m(1+u)/k)               s_p^2/(kp)
    O_P(m^2 f (1+u)/x^14 + m x1/(a x^14))    jetCeil
    O_P(m x^40 x1/a)                         additive x^40.

For the second bound use s_p=O(1+y) below m and s_p=1 above m,
and the Chebyshev harmonic prime bound. Each expression is o_P(1):
m=O(sqrt x), k~x^5 up to constants, f=O_P(x^11(1+y)),
u<=x^(1/600), L<=x^(1/100), a>=xb and x1 is exponentially smaller
than b. All uses of prime asymptotics below have FIXED modulus.

The remaining term is 2m times the sum of log(p)/p^(2s_p) over
served primes p<x1. Below sqrt(m), p^s_p>=m, so the sum over those
primes is O(m^-3/2) by Chebyshev. Between sqrt(m) and m, s_p=2 and
the sum of log(p)/p^4 is O(m^-3/2), again by partial summation.
Both vanish after multiplication by m.

For p>=m sufficiently large, p is coprime to N1: the only prime
divisors of N1 lie in the fixed set of divisors of 6*N0.
The projection of placeOfInt(-p) to the cyclotomic class modulo N0
is -p modulo N0. Since s_p=1, IsServed is exactly the two fixed
congruence/character requirements defining delta_P, with the
exclusion of short primes p=+/-1 modulo m. The omitted short primes
have weighted tail at most O(log(m)/m^2), even summing over all
integers in the two progressions above m, not just primes.
Multiplying by m yields o(1). The tail p>=x1 similarly contributes
O(m/x1)=o(1).

The unconditional fixed-modulus prime number theorem in arithmetic
progressions gives theta_C(t)=delta_P*t+o_P(t) for the union of
reduced classes C defined above. Abel summation gives

    sum_{p>=m, p in C} log(p)/p^2
       = -theta_C(m-)/m^2 + 2 integral_m^infty theta_C(t)/t^3 dt
       = delta_P/m + o_P(1/m).

Uniformity follows because the error in theta_C(t)/t tends to zero
for all t>=m, and m tends to infinity uniformly with x. Multiplying
by 2m and adding the nonnegative o_P(1) residuals proves the claim.
The possible endpoint p=m makes no difference (eventually m is an
even power of two greater than 2). The empty C case uses the same
argument with zero density.

Consequences: K_I <= (1+o_P(1))*fa, and also
K_I <= (2/phi(N0)+o_P(1))*fa. More precisely the global amplified
index contribution is (40 delta_P+o_P(1))*fa*log b, because
10 log(1+b^2)~20 log b. This is an evaluation of a particular
certified upper-bound formula, not a lower bound for the actual
index. It does not lower the quadratic comparison term by itself.

The earlier elementary Chebyshev estimate remains valid without
PNT in progressions and is retained. The congruence characterization
uses the original cyclotomic projection; it must be rechecked if
changing that definition or allowing P to grow. Literature:
K. Kedlaya, Analytic number theory, chapter 5 section 5.4,
https://kskedlaya.org/ant/chapter-5.html.
