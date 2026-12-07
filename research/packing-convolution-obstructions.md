# Two independent structural obstructions to density redesign

Source: lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207.
Verified integrated baseline: 95e8856ba5cf0576b423e8d02c900e8307bf82d8,
run 47766238064. Previous necessary density and mass audit:
aafbf9908161ee211fb773eced323b2f3bac1810. The associated scalar tests
passed (47790228542); its Lean audit was not terminal when this branch
was started. This branch is based directly on the last fully verified
common baseline, not on an unverified extension.

## 1. Source-level packing obstruction, independent of three-term avoidance

DepthPairs.lean defines IsFrobPacking p n i y with y nonnegative,
i odd whenever y>0, and, for every t,
 p^i(t) y(t) + sum_{sigma: target(sigma)=t} y(sigma) <= n(t).
Summing and counting each incoming term exactly once gives
 (p+1) Y <= N, Y=sum y, N=sum n.
The extra distinct-target condition is not used: even relaxing it
or allowing fractional mass cannot beat this capacity inequality.

For p inert, the identity hasSum_live_inv_pow in LiveSum.lean gives
 A_p=1/(p-1)-nonsplitWeight(d,p)=p/(p^2-1).
The second branch of exists_isFrobPacking needs
 A_p*N + 4*f*b2 - Y <= F(p) + depthReserve(p).
The capacity bound forces its left side >= N/(p^2-1).
For its first branch, sum v_p(n(t)!)-Y, Legendre gives
 v_p(n!) >= n/(p-1)-O(1+log(n+1)/log p);
 hence first left side >= 2*N/(p^2-1)
   -O(f*(1+log(3b)/log p)) when n<=3b.
Both branches must therefore be checked; the following obstruction
rules out BOTH, not merely the geometric-series branch.

This scalar upper bound on Y is asymptotically attained on invariant
weights, with i(t)=1 and y(t)=floor(n(t)/(p+1)): the permutation
target(t)=placeOfInt(-p)*t has a unique predecessor with the same n.
The local capacity is (p+1)*floor(n/(p+1))<=n; the no-shorter-odd-link
condition is vacuous for i=1. The loss from integer rounding is at
most f. Thus the bound is sharp up to f for this countermodel.

## 2. Saturating the full congruence coset fails even if the universal
spacing axiom is removed

Consider relaxed data retaining the original scales and all other
definitions but with H equal to the full coset -1 mod A,
A=N0*3^c, c=floor(log_3 s)+5. This is a countermodel to a proposed
relaxation; it is NOT an instance of the original Data.

By CRT choose an invertible class modulo A*d with p=-1 mod A
and Legendre symbol (p/d)=-1. Since gcd(A,d)=1, Linnik gives
such a prime p<=C_P*s^C for an absolute exponent C. For large s
p is inert, p!=d, and p<k. Reference: classical Linnik theorem,
https://doi.org/10.1112/blms.12990 (discussion of polynomial bound).
No GRH is used. Because p=-1 mod A, for every positive odd e
multiplication by -p^e preserves H and its complement. Hence every
term of forcedPart(p) is zero: w(target)=w(source) and w/p^e<=w.
This is the actual sign convention (-p^e), not an even-power move.

Let w<=n<=w+x^42 as in DepthPairs. Then sum n >= |H| a/x
and n<=3b for large x. Here |H|=2^s and f/|H|=phi(N0)*3^c=O_P(s).
Depth reserve is sum v_p(((n-c0+1).ascFactorial c0)^2),
c0=ceil(60b/k). With truncated natural subtraction, the product
is an interval of c0 consecutive positive integers, maximum
<=max(n,c0)<=3b for large x. Counting multiples of p^j gives
 reserve <= 2f*(c0/(p-1)+1+log(3b)/log p).
Its ratio to |H|b/(p^2-1) is
 O_P(s*p/k + s*p^2*(1+log b/log p)/b)=o_P(1).
The Legendre rounding error in the first branch has the same
negligible ratio. Thus neither branch of exists_isFrobPacking
can hold with its current right side for these relaxed data.
This is a conventional asymptotic counterexample to removing
spacing while retaining the original packing theorem. It does not
refute the theorem on original admissible Data.

The missing exponent is at least
 (1-o_P(1))*|H|b/(p^2-1)
at one single inert prime. Merely adding this defect to the
rank-one local valuation allowance in HeckeValueHeight and the
verified linked_heightLe_inv_ratio weakens the lower bound on
m*k copies of dirCost by at least m*k*defect*log p in the
corresponding additive-cost implementation. After dividing by
m*a*|H| this is of order at least k*log p/(x*p^2), divergent
since k~x^5 and p is polynomial in log x. A naive extra reserve
cannot maintain the intended small prime-error upper bound.
This estimates the cost of THAT repair, not a lower bound
on every possible proof, or on the actual R(x).
Increasing F in the lower-bound proof without a corresponding
change of the upper gauge proof leaves precisely a mismatch;
increasing F in the gauge asks for stronger integrality, not
a free cancellation. Decreasing F makes the depth-jet condition
stronger. New signed cancellations or a new coefficient
construction are required, not a scalar relabeling.

## 3. Weighted and restricted tops: exact global convolution obstruction

Let K0=ker(placeClass mod N0), of size T. Identify the thick
coset -1 mod N0 with K0 by translating by -1. Let h:K0->R
be an arbitrary weight profile, w:K0->R the weight assigned to
a top. For a residue g in K0 the actual thick coefficient in
the prime sum is C(g)=sum_t w(t) h(gt). Summing over g gives
 sum_g C(g)=(sum_t w(t))*(sum_t h(t)).
If one retains the same uniform class-1 prime sum, in the sense
that C(g)=z independent of g, then exactly
 T*z = W*Hmass, W=sum w, Hmass=sum h.
Hence W/z = T/Hmass when z>0 and Hmass>0.
If h is a thick indicator, Hmass=|H|. Restricting tops, using
multiplicity, or taking a positive linear combination does not
improve this ratio. Even signed w obey
 T*z <= (sum |w|)*Hmass for Hmass>=0.
The source formula Data.remainder_eq proves the uniform
coefficient for w=1. We do NOT assume it for a modified
top set; it may fail entirely. If C is nonconstant, the
prime sum contains additional residue/character components,
and their analytic signs and costs must be controlled separately.
This is an exact finite identity (not an asymptotic estimate).
It does not exclude alternative h or nonuniform character
projections or signed geometric cancellations beyond this interface.

## 4. General overlap constraint on a relaxed density profile

For any H contained in the full A-coset of cardinality M=2^s,
put b0=a/x, bthin=a/x1, Wnom=sum w. For p inert, p=-1 mod A,
each odd shift permutes that coset. The sum of min(w_sigma/p^e,
w_target) over sigma is at least b0*p^-e * (2|H|-M)_+.
Since F(p)=A_p Wnom - sum_{sigma,e odd} min(...), and
N>=Wnom, the second branch capacity condition implies
 b0 A_p (2|H|-M)_+ <= N/(p+1) + reserve
    - A_p*(N-Wnom) -4 f b2
 <= N/(p+1)+reserve.
For profiles with |H| comparable to M and the source scales,
N=(1+o_P(1))b0|H| and reserve=o_P(b0|H|/p^2).
More precisely relative rounding/thin errors are o(1/p)
as p polynomial in s and x1>=x^10^6. Therefore
 |H|/M <= p/(p+1)+o_P(1/p).
For the first branch, the Legendre bound instead gives the
necessary stronger condition when it applies: its left side
>=2N/(p^2-1)-rounding; the same algebra with F=A_p Wnom-C
gives C <= (A_p-2/(p^2-1))*N+reserve+rounding.
Consequently |H|/M <= p/(p+2)+o_P(1/p) in that branch.
The weaker p/(p+1) restriction is valid for their disjunction.
This is only a near-full-density obstruction, not a claim that
relaxed H must have Behrend-sized density. Existing Roth/short-arc
necessary bounds apply only with the universal condition retained.

## 5. What can still work

The two obstructions are independent. Changing the local packing
interface alone cannot solve the global exact-uniform-top
normalization. Changing the top weights alone cannot make the
relaxed local packing possible. A new construction must at least
address the local degree capacity, the nonuniform convolution
components or effective thick mass, and the level/energy feedback.
The earlier exact level identity, finite budget minima and all
crystalline certificates are retained; they are not invalidated.

A positive next target is an alternative coefficient extractor
whose joint degree constraints do not reduce to the original
two-endpoint consumption, together with a new prime-sum identity
on the same coefficient family. Another is a character-resolved
nonuniform top sum with a rigorous one-sided analytic comparison.
Neither has been constructed in this audit. No novelty or
unconditional new GRH theorem is claimed.
