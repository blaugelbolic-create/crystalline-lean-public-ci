# Joint geometric gauge budget: source-level derivation (2026-12-06)

Status: conventional derivation from pinned source definitions and the
verified scalar/conditional summation lemmas; not a new unconditional
Lean theorem. The pointwise/assembly modules are experimental. The
previous green global interface is not replaced. No claim of novelty,
publication or GRH proof.

Upstream: lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207,
New/Curve/LiveSum.lean, New/Columns/JetExponentBound.lean (especially
the original exponent-zero proof), LocalStatement.lean, SizeEstimates.lean.
Verified extension: 58ae95b6f96af6f7955a19b6ef8699cb4f520ec0,
run 47641319826. In particular provider_explicit_star_depth preserves
the original gauge, and the general provider permits a distinct gauge
supplier with the same lattice witness.

## Exact finite budget

Write L=log b, u=log x1, y=log x, s_p=ceilLogM p, c=3a/x+x^60,
omega=(1-chiK(d,p))/2, alpha=1/(p-1)-nonsplitWeight(d,p),
M_j=boxes(kappa,n_(j+1)). Set

  E_(p,j) = f*[omega*1_(p=d)*4a/(pm) + alpha*c
                    + n_(j+1)^3*(floor(log_p M_j)+1)].

For p<x1 nonsplit, omega is 1 or 1/2 and alpha is nonnegative.
The source pointwise positive-exponent inequality is obtained by
splitting the top term into non-top, marked top, unmarked colliding
top, and unmarked noncolliding top. Active asks imply p^e<x1, hence
x^60 <= a/(x*x1) <= a/(x*p^e). The box and other-column terms use
the same lowColumns_lowBoxes_bounds; total geometric error c/p^e.
The e=0, p=d reserve is 4a/(pm) by the original ramified argument
(no both tops, no both thick, source bounds for columns and nonthick
boxes). The omitted coupling outside the finite cutoff is nonnegative,
so the pointwise upper bound for the uncut term suffices. The polynomial
cutoff correction is NOT dropped.

Summing the exact supported sequences with the verified conditional
HasSum, then multiplying by omega, gives

  J_(p,j)(ev) >= gain(p)/m - omega*collisionSum(p,ev)
    + omega*|tops intersect ev|*a/x1 - E_(p,j).

For served p select the ORIGINAL full marked set Lambda, so omega=1
and collisionSum(evenPlaces Lambda)=0. The proved mark reserve gives
s_p sum lowColumns - |tops intersect ev| a/x1
 <= s_p*f*x^60 + 1_(p<m)*s_p*f*a/x1 = R_p.
Transfer costs retain |Lambda|*deltaP(p) <= f*deltaP(p).

Define an explicit gauge envelope on the original support:
  Anew(p) = 1 + sum_(j<m) E_(p,j)
      + (if served then m*(f*deltaP(p)+R_p)
                         else m*collisionSum(p,empty))
for small nonsplit p, Anew(N)=4mfb, zero otherwise.

LocalStatement.gaugeLe_markOperator_pow has exactly the exponent
sum_(j<m)(|Lambda|*deltaP + liftLoss Lambda j), so the above gauge
bound holds on the image of the SAME marked operator power. For
the other summand p^jetCeil M use the empty-mark bound and
jetCeil >= m*collisionSum(p,empty), by the source collisionSum_le.
For unserved p the full original lattice suffices. The 1 in Anew
is required because beta<gain-Anew+1 must imply beta<=gain-loss.
Keep the original Fourier and off-support branches. This establishes
the source-level joint supplier with I=splitDepthIndexLoss, conditional
on the pointwise source replay and exact coefficient assembly.
No combination of distinct primewise lattice witnesses is allowed.

## Uniform evaluation (fixed P)

From Data.scale and the original rounding/rank fields:
m=O(sqrt(x)), k=Theta(x^5), f=O_P(x^11(1+y)),
u^6<=L<=x^(1/100), y<=10^-6 u, a>=xb,
log N<=30mL. Thus all fixed polynomial factors in x times x1
are negligible against a, uniformly. s_p=O(y).

* The ramified e=0 contribution summed over j and p is <=4fa log(d)/d.
* The geometric contribution is O_P(m f (a/x+x^60)(1+u)),
  since alpha<=1/(p-1) and Chebyshev gives the harmonic prime sum.
  This is o_P(fa) because u<=x^(1/600).
* M_j<=f*a+f*(k*a/x+x^60), hence log M_j=O_P(L).
  The finite negative polynomial term after summing costs at most
  O_P(m f x^60 x1 L)=o_P(fa).
* The transfer, x^60 mark reserve, and rounding buffer are
  polynomial in x times x1, after division by f, hence o_P(a).
  The small-prime reserve is at most O_P(m^2 f a (1+y)^2/x1)
  =o_P(fa); use the crude sum over integers p<m.
* At unserved nonshort primes the original collision argument
  gives m C_p<=2fa/p. At short primes m C_p<=2mfa/p.
  Counting p=jm±1 as integers yields
  m sum_(p<x1, p=±1 mod m) log(p)/p=O(u(1+u)).
  This suffices without Brun--Titchmarsh; u^2<=L^(1/3).
* The unchanged level gauge contributes
  4mfb log N<=120m^2fb L<=480fa L, using m^2<=4x and a>=xb.

Consequently K_Anew <= 480fa L + O_P(fa(1+u)^2), and K_Anew=O_P(fa L).

## Depth index and intermediate endpoint

Using Chebyshev theta(t)<=log(4)*t from pinned mathlib, Abel
summation gives sum_(p>=m) log(p)/p^2<=2log(4)/m.
For sqrt(m)<p<m use depth 2, and for p<=sqrt(m) use p^s>=m.
Both lower ranges contribute O(m^-3/2) before multiplication
by m. The remaining index terms divided by fa are bounded by
O_P(m^2 L/k), O_P(m(y^2+u)/k),
O_P(m^2 f(1+u)/x^14), and O_P(m x^40 x1/a).
All tend to zero uniformly; the third expression retains BOTH
factors of m. Thus K_depth<=(4log(4)+o_P(1))fa.
This is a conventional asymptotic evaluation, not a Lean theorem.

The verified general provider endpoint, retaining the already checked
comparison cost A_G=2rB0/L, would then give m*rem=O_P(fa L^2)
once the new gauge supplier is closed. This intermediate bound does
not require the open stronger comparison supplier. On the original
window the normalized bound would be O_(P,eps)(phi(N0)x^(3eps-1/2))
plus the original window error. The final linear order still requires
A_G=O_P(rB0/L^2). No manuscript version is promoted on the basis of
this note alone.

## Literature boundary

Brox GRH_distillation 16b62f13bdcc8694919d9224530a5400df5fe7b6,
notes/lsernau-marked-chain-charges.md, already uses geometric decay,
the ramified zero exponent, and the marked collision cancellation.
Its displayed final jet charge remains fa L^2/(mp). The current
source-level refinement retains the decay through the weighted budget;
the source-level overlap and the joint common-witness endpoint must
be examined before any novelty assertion. The marked-index chapter
also overlaps the depth-sensitive mechanism. No priority claim is made.
