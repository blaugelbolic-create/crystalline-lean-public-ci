# Uniform evaluation of the complete conservative finite budget

Conventional proof; not an asymptotic Lean certificate. Source pin
lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207.
Finite endpoint and normalization independently verified at
47715749271 and 47720064014. The purpose is to check *every* term
on the same original Data, including the proposed polylogarithmic
regime if its data construction is separately proved.

Fix P. Set y=log x, u=log x1, L=log b, G=gProd, T=#tops.
For large x uniformly in admissible Data,
  10^6 y <= u, u^6 <= L <= x^(1/100);
  m in [sqrt x,2sqrt x], r in [x^5,3x^5], k=r+1-m, t=5r.
By Different.lean, towerDeg=3^(floor(log_3 s)+5)*2^s and
f=T*phi(N0), T=towerDeg. By m_pow, 2^s=m^22 and s=O(y).
Thus f=O_P(x^11(1+y)), N1=N0*T, cycloConductor=N1*d.
RoundUp yields a=xb+O(N1), b1=a/x+O(N1), b2=a/x1+O(N1).
All ranks up to n_m and h2 are polynomial in x. For every fixed A,
x^A*x1/b -> 0 uniformly, since u<=L^(1/6), L>=10^36*y^6.
Also u<=x^(1/600), L>=u^6, and log N<=30mL
(IndexTypes.lean, log_N_mem_Icc).
Use Chebyshev theta(z)=O(z), hence by partial summation
sum_{p>=v} log p/p^j=O_j(v^(1-j)) for j>1,
sum_{p<=v} log p/(p-1)=O(1+log v).
No prime distribution assumption beyond Chebyshev is used below.

## Linked theorem C
Expand linkedTheoremCCost and linkedLiftCost exactly.
The factorial and nonlocal terms satisfy
m(r+k)factRowCap=O_P(faL), by conservative-row-budget-uniform.md.
No crystalline estimate is needed for this conservative order.
The actual comparison definitions are audited in
direct-comparison-factor-budget.md: W=b1+b2+h+mh=(1+o_P(1))a/x,
m times their W-part =471*m^2*f*W*log G=O_P(faL);
all non-W terms except 7mb are polynomial in x, and
7mb/(faL)=O(1/(f sqrt(x)L)). log G<=22L.
The linked rank-one cost is bounded ABOVE by its raw alternative
log chosenGroupOrder+f*(8r log G+8), polynomial in x uniformly.
Multiply by mk: still polynomial, hence o_P(faL).
jointVArch=3x^34+f*(m/k)*b; its contribution 2mk jointVArch is
6mk*x^34+2fm^2*b=O_P(fa), using m^2<=4x and a>=xb.
All remaining terms 10m^2*x^999, 2mk*x^999, m^2*t*x^999
are polynomial and the extra b is o_P(faL).
This accounts for the complete linked theorem C contribution.

## Norm, short forms, and level
The explicit norm cap is exactly 200faL.
MassBasic.lean defines shortBasisConst=6*cycloConductor*(f*k)^2
for X0 of cardinality k. Its logarithm is O_P(y).
splitShortSize=4^f*shortBasisConst^(6*(kf+fa)), hence
splitShortCost=log(1+splitShortSize)=O_P(fa y)=o_P(faL).
Since E embeds into the cyclotomic field of conductor N1*d,
1<=rootDisc E<=N1*d (relative discriminant tower), so its log
is O_P(y). In splitLevelCost, T<=f and log G<=22L;
T*m*(1+log a/2)=o_P(faL), and
T*a*(log(G*rootDisc/(2pi))+7.5L)=O_P(faL).
Clipping at zero preserves the upper order. The missing dimension
allowance 5x^99 is polynomial.

## Common pair cost (choose geometric gauge + exact index)
The verified synthesisPairCap_le_exact gives
 pair <= 2 geometricGaugeCap+10 log(1+b^2) exactMassCap.
This keeps a complete common local witness; it does not minimize
gauge and index independently.

For the gauge use the definitions in CrystallineSplitGeometricLocal,
CrystallineSplitGeometricWitness, CrystallineSplitJetAssembly.
At primes p<x1 in nonsplitPrimes, the jet error per j is
f*(omega*1_{p=d}*4a/(pm) + alpha*(3a/x+x^60)
  + n_(j+1)^3*(floor(log_p boxes)+1)),
where 0<=omega<=1 and 0<=alpha<=1/(p-1) by nonsplitWeight.
The fixed p=d term summed over j and weighted by log p is O_P(fa).
The alpha term is O_P(m f(a/x+x^60)(1+u))=o_P(fa).
By lowColumns_lowBoxes_bounds and the box identity in
JetExponentBound, boxes <= fa+f*(k*a/x+x^60);
log boxes=O_P(L). Thus the finite polynomial correction, summed
over p<=x1 and j<m, is at most f times a fixed polynomial in x
times x1*L*(1+u), hence o_P(fa).
The additive 1 and served transfer and x^60 reserves are of the
same negligible form, since ceilLogM=O(y), deltaP is polynomial.
The remaining served small-prime reserve is at most
O_P(m^2*f*a*(1+y)^2/x1)=o_P(fa), using at most m primes.
At unserved nonshort primes the actual proof of
mul_collisionSum_le_loss (JetExponentBound.lean) uses
collisionSum_le(o=ceilLogM+1) and p^ceilLogM>=m;
before the final crude logB majorant this gives m*C_p<=2fa/p.
At short primes it gives m*C_p<=2mfa/p. Counting p=jm+-1
among integers (j>=1, m>2) yields
m*sum_{p<x1,short} log(p)/p=O((1+u)^2).
Thus total unserved weighted collision cost O_P(fa*(1+u)^2).
The allowedLoss at N is 4mfb, weighted cost <=120m^2fbL
<=480faL. N>x1 by the source HasLogBound inequality, so this
is the disjoint level branch. Off support it is zero.
All terms in the geometric cost are nonnegative on these
branches, so max(0,1+...) does not increase this upper estimate.
Consequently geometricGaugeCap=O_P(faL).

For exactMassCap, set s_p=ceilLogM. For a served p<x1 its index is
m*T*a*(p^(-2s_p)+s_p^2/(k*p))+
m*f*(jetCeil(p)/x^14+x^40), with jetCeil<=2mfa/p+1.
For p>=m, s_p=1 and weighted sum of p^-2 is O(1/m)
by Chebyshev. For sqrt(m)<p<m, s_p>=2 and the weighted
sum is O(m^-3/2); for p<=sqrt(m), p^s_p>=m,
so the weighted sum is O(m^-3/2) again by theta.
The first term therefore costs O(Ta)=O(fa).
The s_p^2/p term divided by fa is
O_P(m*(1+y)^2*(1+u)/k)=o_P(1).
The jetCeil and x^40 terms divided by fa are bounded by
O_P(m^2*f*(1+u)/x^14 + m*x1*(1+u)*(x^40+1)/a)=o_P(1).
Here the f bound x^11(1+y) is essential, not a generic
polynomial bound. At N the index is (rho+2)fa/k,
rho=floor(m/2)-1, so weighted cost O(fa*m^2*L/k)=o_P(fa).
All other indices vanish. Hence exactMassCap=O_P(fa)
and the pair cost is O_P(faL).

## Aggregate and remaining obligations
All summands have been bounded on the same Data and same scales.
Thus for fixed P, uniformly in the original admissible D at large x,
synthesisGlobalCost(D,empty) <= C_P*f*a*L for a finite constant C_P.
By the verified fullExactGlobalCost_le_empty the same upper
bound holds for the full-exact budget. This is a conservative
conventional asymptotic proof, independent of the optional
norm-level refinement and of sharper crystalline constants.
The data-existence question at L=(10^6 y)^12, the dynamic Behrend
construction, the independent literature/novelty audit, and a
complete Lean formalization of this asymptotic estimate remain
separate. No claim of unconditional new GRH proof or optimality.
