# Weighted variation and one-sided response extensions

Companion to packing-convolution-obstructions.md at f52fd86ac56febf0b87b4ef27d2746df13d964ee.
The preceding scalar run 47791963598 passed. These extra arguments
are conventional; no new kernel claim is made.

## Necessary roughness of arbitrary nonnegative weight profiles

Let V be a finite set and g a permutation (the odd Frobenius shift
sigma -> placeOfInt(-p)*sigma for an inert prime p). Let w>=0,
W=sum w, n>=w, N=sum n. Write
  F = sum_{e positive odd} sum_sigma (w(sigma)/p^e-w(g^e sigma))_+.
The capacity inequality implies, for the second original packing
alternative, F+reserve >= N/(p^2-1). For the first alternative,
Legendre implies F+reserve+rounding >= 2N/(p^2-1).
Here rounding may be taken to be sum_sigma(1+floor(log_p(n_sigma+1)))
up to an absolute factor, and reserve is the source depthLossInt
valuation. Thus either branch requires
  F >= W/(p^2-1) - reserve - rounding.
This is meaningful also for soft weights, without assuming the
binary thick/thin profile.

Define V_g=sum_sigma |w(sigma)-w(g sigma)|.
Because w>=0 and p^-e<=1,
  (w(sigma)/p^e-w(g^e sigma))_+
  <= p^-e (w(sigma)-w(g^e sigma))_+.
A permutation preserves the sum, so the sum of positive parts of
the difference equals half its L1 norm. Triangle inequality and
permutation invariance of that norm give V_{g^e}<=e V_g.
Summing the odd geometric derivative,
  sum_{e positive odd} e p^-e = p(p^2+1)/(p^2-1)^2,
yields the exact inequality
  F <= [p(p^2+1)/(2(p^2-1)^2)] V_g.
Combining them yields
  V_g >= 2(p^2-1)/(p(p^2+1)) W
        - 2(p^2-1)^2/(p(p^2+1)) (reserve+rounding).
For polynomial-in-log-x inert primes and near-full-mass profiles
with W comparable to the original full-coset weight, the source
reserve+rounding is o(W/p^2). Hence the required relative variation
is at least (1-o(1))*2(p^2-1)/(p(p^2+1)), asymptotic to 2/p when
p grows. In particular invariance under g is forbidden in this
regime. For constant weights over a full permutation orbit, F=0
exactly. This is a necessary condition on the original degree
capacity, not a sufficient construction or a lower bound for R.

An additional exact finite/infinite-series regression was run
locally over 3000 randomly generated nonnegative integer weight
profiles and permutations. Each infinite odd series was evaluated
as a finite sum for positive target weights and a geometric sum
for zero target weights, with rational arithmetic. The companion
script reproduces all tests.

## Uniform lower response (not just equality) and target projection

For the convolution C(g)=sum_t w(t)h(gt) on K0, even the weaker
condition C(g)>=z>0 for every g gives
 T*z <= sum_g C(g) = (sum w)(sum h)
                  <= (sum |w|)(sum h)  [if sum h>=0].
Thus one-sided pointwise domination of the uniform coefficient
cannot improve the same mass ratio, even if the exact identity
is discarded. This is only an obstruction to coefficientwise
domination; it is not an impossibility of analytic comparison.

Even if C is nonconstant, its projection onto the constant
character of K0 is (sum w)(sum h)/T. Characters of the base
modulus N0 are constant on each K0-coset, so this is the
coefficient seen by that part of the character expansion.
A character-resolved nonuniform construction would need to
control additional characters and/or obtain different signed
cancellations. Merely allowing C to be nonuniform does not
amplify the base projection at fixed weight mass.

These two extensions strengthen the obstruction without
restricting the search to a particular Behrend or greedy packing
algorithm. They give necessary quantitative design conditions
for an alternative coefficient extractor and analytic endpoint.
