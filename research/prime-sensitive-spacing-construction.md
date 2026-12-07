# Prime-sensitive spacing: a constructive reduction of the leading Behrend coefficient

Pinned upstream: lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207.
Verified integrated baseline aafbf9908161ee211fb773eced323b2f3bac1810,
run 47790228289. The original Data record and verified modules remain
unchanged. This branch introduces an independent finite supplier,
not a new instance of original Data with its universal three-term field.

## 1. Quantitative construction

Write y=log x, s=22 log_2 m=(11/log 2)y+O(1).
Set P*=exp(sqrt y) (a real cutoff, not a prime),
choose an integer h so 2^h> (P*+1)*54s, for example
h=ceil(log_2((P*+1)*54s))+1, and B'=ceil(1000 sqrt y+100).
For all sufficiently large x, h<s and 2^(h+1) divides N1
because N0 is even. Put A_h=N0*3^(floor(log_3 s)+5)*2^h,
which divides N1. Choose H in the congruence coset -1 mod A_h.
The added congruence costs exp(O(sqrt y)), not exp(O(sqrt(y log y))).

For the Behrend supplier use Q=floor(2^s/(A_h+2)),
n nearest sqrt(2 log Q/log B'), and M_digit=floor(Q^(1/n)/B').
The existing source order bound two_pow_le_of_pow_eq_one and
exists_three_term_free work for arbitrary positive B' and A_h.
Thus H exists with |H|>=M_digit^(n-2)/n and satisfies all the
three-term relations with coefficients <=B', but NOT necessarily
the original stronger universal condition up to 324s.
log Q=11y-O_P(sqrt y+log y), log B'=(1/2)log y+O(1).
The integer floor errors are o(1) in the log density calculation.
Therefore
 log(T/|H|) <= log(T/Q)+n log B'+2 log Q/n+O(log y)+o(1)
              <= (2 sqrt(11)+o_P(1))*sqrt(y log y).
This is a constructive asymptotic improvement in the achievable
density for the proposed weaker interface, from 2sqrt(22) to
2sqrt(11). It is NOT a result on original Data: the two local
consumer proofs below must be replayed before global transfer.

## 2. Small odd primes: exclusion without Behrend

The source theorem two_pow_le_of_pow_eq_one states:
if q is an integer with |q|>1, i>0, and q^i=1 mod 2^(h+1),
then 2^h <= (|q|+1)*i.
For p<=P*, this contradicts the choice of h whenever
1<=i<=54s. For a Selmer arc between thick places, placeClass_ratio
from ThickSpacing gives a ratio ±p^j modulo 2^(h+1), since p
is odd. Both thick places are -1 modulo 2^(h+1), so p^(2j)=1.
For 1<=j<=27s this is impossible, irrespective of the coefficient
condition. In DepthPairs, p is nonsplit and hence p>=13;
a link between thick places with odd e<s similarly implies
(-p)^e=1 mod 2^(h+1) and p^(2e)=1. This is impossible for
p<=P*. Thus no such links exist in the range originally used.
The p=2 case of ThickSpacing is unchanged: its proof uses the
3-adic congruence and order of 3, not Data.three_term.

## 3. Large primes: actual Selmer cutoff

CrystallineBound.crystalline_defect_le's precise condition hT
uses a,b in [1, floor(log_p(h2^3))]. OnePlaceDefect passes this
to not_thick_of_short_arc with exponents i=2a and n=2(a+b)
or the corresponding doubled Frobenius powers (inspect the
pow_mul 2 rewrites). To avoid relying on a factor convention,
use the conservative bound on coefficients 8 log_p(h2^3).
Since log(h2^3)=24 log r<=120y+O(1), for p>P* this is at most
(960+o(1))*sqrt y. Accordingly the safe choice used in the
finite supplier experiment and final parameter bound is
 B'=ceil(1000 sqrt y+100), not the optimistic 500.
The leading 2sqrt(11) is unchanged by this constant.
The large-prime proof uses the same squared placeClass_ratio
identities at modulus 2^(s+1), now applying reduced_supply_arc_conflict
to the actual exponents. The final source order contradiction
2^s>(p+1)*2i still follows from p<=k*t and i<=27s.
No change to the CM-sign proof is needed since all new thick
places satisfy the original odd congruence and mod N0.
Precise implementation: replace the old universal use by a
hypothesis providing the reduced-power arc exclusion with the
actual logarithmic cutoff; OnePlaceDefect already exposes that
cutoff in hT. Retain the original branch as a stronger supplier.

## 4. Large primes: truncate the relevant DepthPairs tail

The original proof in DepthPairs chooses a single odd link e<s,
and at e>=s pays n_sigma/p^e using the summable reserve with
geometric 2^-e decay. The latter does not require the threshold s.
Let E_p be 1 plus the least j>=0 with (p/2)^j>=2^s.
For p>=13 and large x, E_p<=s. For every e>=E_p,
(p/2)^(e-1)>=2^s>=k; with n_sigma<=3b and c0=ceil(60b/k),
  n_sigma/p^e <= c0/(p*2^(e+1)).
Indeed p^e/(p*2^(e+1))=(p/2)^(e-1)/4 >= k/4,
so c0*k/4 >=15b>=n_sigma. This is stronger than the
geometric tail used in the original proof. The explicit scalar
lemma reduced_packing_tail records this sufficient condition.

Replace Q(sigma,e): e<s and odd and ... with e<E_p and odd and ...
In the original uniqueness proof N(sigma), only i,j<2E_p
are needed (including sum of two successive links).
The original htheta proof for e<=s remains available for
e<E_p; the former tail e>=s is replaced by the bound above.
For p>P*, E_p<=2+s*log(2)/log(p/2)=O(sqrt y),
indeed <=(12+o(1))*sqrt y. Thus 2E_p<=B' by a wide margin.
The original contradiction 2^s>(p+1)*i remains valid for p<=k.
For p<=P* use the direct small-prime exclusion, and Q is empty.
For p>k the separate original branch does not use three_term.
The case p=d, the actual sign convention (-p^e), the lower and
upper inequalities on n_sigma and the existing factorial reserve
must all be preserved exactly when replaying the source proof.
No claim of a completed Lean replay of DepthPairs is made.

## 5. Joint transfer and limitations

Both consumer interfaces are necessary: relaxing the universal
three_term field without the modified packing proof is invalid
(as shown in the previous full-coset countermodel).
If both source replays succeed, all the other fields of Data
are supplied as before, and the old crystalline, gauge, index,
height and spanning certificates must be regression-checked on
a separate generalized source variant. The new extra congruence
does not change nominalWeight, long columns, f, a, r, k, N or
the primeError identity: these are calculated from the new H
with the same formulas. The argument for the conservative uniform
budget uses no universal three_term relation except through the
two local theorems. This is a dependency claim to be checked
by full build, not a proof of all the original global declarations.
Under these replays and the independently established analytic
suppliers and uniform budget, the direct one-sided bound would be
 C_P*(log x)^6*x^(-1/2)*
 exp((2sqrt(11)+o_P(1))*sqrt(log x log log x)) + x^(-10^6).
The leading factor improves over the previously achieved
construction, not the actual GRH-dependent sharp error order.
Full literature comparison of this prime-sensitive coefficient
reduction is still necessary; no priority or novelty claim.
