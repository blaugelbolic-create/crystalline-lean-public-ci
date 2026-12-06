# Actual top mass and fixed-conductor depth asymptotics

At a served prime set d0=o0(p), an odd integer. On the original
top set T, multiplication by placeOfInt(-p^d0) is a permutation
of T (Data.placeOfInt_mul_mem_tops_iff, d0 divides itself).
It interchanges the induced prime and its conjugate
(Data.inducedPlace_neg_pow_mul_of_odd). For a full mark Lambda,
the marked and conjugate-marked subsets of T are disjoint and
cover T. The permutation exchanges them. Consequently
  2 sum_{l in Lambda} markExponent(l) = a |T|.
Only the <= direction is needed for the new formal candidate.
The old bound was sum_l markExponent(l)<=af. Replacing it in
the already verified per-mark depth estimate gives the cap

 I_exact(p)=m a |T|[p^(-2s_p)+s_p^2/(kp)]
             +mf[jetCeil(p)/x^14+x^40]

at served primes. The original level and off-support branches
and all gauge thresholds remain unchanged. The proof uses the
same full mark and same marked operator power. The source also
allows retaining p^d0 rather than p in the two denominators;
this is a further refinement, not implemented in this candidate.

By the fixed-modulus density evaluation of served primes, the
leading coefficient of this explicit cap, divided by fa, is
delta_P |T|/f + o_P(1), instead of 2 delta_P. In the original
cyclotomic construction |T|/f=1/phi(N0), by the surjective
class projection and its equal-size fibers. Thus the candidate
cap is (delta_P/phi(N0)+o_P(1))*fa; a claim about a specific
upper-budget formula, not about the actual optimal index.
If retaining p^d0, d0=1 for the leading p>=m range, so that
further refinement does not itself alter this leading constant.
This conventional evaluation depends on the exact cap and the
previous fixed-conductor density proof. Independently audit the
cyclotomic projection and uniform remainder terms.

This branch does not depend on the pending comparison replay or
adaptive choice replay. It retains all previous green versions.
