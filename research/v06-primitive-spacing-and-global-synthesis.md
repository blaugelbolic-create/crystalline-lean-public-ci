# v0.6 candidate: primitive Frobenius spacing, exact coset supply and the common global budget

Author: Oliver Tuma. Date: 2026-12-07. Research draft, not a publication claim.
Upstream: lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207.
Retain v0.5 in full. Verified original-data baseline aafbf9908161ee211fb773eced323b2f3bac1810 (47790228289); packing/convolution branch e6c11cb396b58ceb3c178e8d569b13b832f35bcd (47805760527, successful). Reduced supplier c3e09994ec00117c53d726f419df9c5b441170ec failed at the coprimality tactic and redundant ring; repair 5aff8387bfbd89211ad909b05802460512f16d9b (47809831037), primitive lemmas c20662083058831401e5420cbd5bff92620041c4 (47810784976), both nonterminal at drafting. No relaxed-data end-to-end Lean result is asserted.

## 1. Exact coset order and complete fibers

Fix P; y=log x, s=22 log_2 m, c=floor(log_3 s)+5, A0=N0*3^c, v=v2(N0)>=2, N1=A0*2^s. Write h_c for the added congruence depth (not the weight gap h), w=h_c log 2, A=A0*2^h_c. Suppose v+h_c<=s+1 and h_c<=s. The actual placeMulEquiv identifies the -1 mod A coset with the units -1+A*j, 0<=j<2^(s-h_c). Under phi=placeClass mod 2^(s+1) its image has exact cardinal Q=2^(s+1-v-h_c), and each fiber has F=2^(v-1) points, because A's odd factor is invertible modulo powers of 2. The unit 1+A has exact order Q by v2((1+A)^(2^k)-1)=v+h_c+k. Any three-term-free exponent set in this cyclic image can be lifted by taking ALL of its fibers; the avoidance condition depends only on phi, so cardinality multiplies by F without changing it. The original odd and N0 congruences are preserved.

This replaces the coarse order lower bound 2^s/(A+2) by Q, and removes an additional factor of order 3^c from the density certificate. It does NOT remove the genuinely imposed congruence loss 2^h_c*3^c. This is a conventional finite argument using the actual source coset; no new kernel claim.

## 2. Primitive Selmer arcs, uniformly over odd primes

Read ThickSpacing.lean and OnePlaceDefect.lean at the pinned upstream, not merely the statement of Data.three_term. Let U=phi(tau/sigma), V=phi(rho/sigma). The source's squared placeClass_ratio identities are U^2=p^(2i), V^2=p^(2j), with 0<i<j<=27s, p<=k*t, and in the actual crystalline_defect_le consumer j<=4*log_p(h2^3). The factor 4 allows the two summands and the doubled Frobenius exponents. The original proof uses coefficients 2i,2j. All three thick places are -1 modulo q=2^(h_c+1), so U,V reduce to 1 there. Let d_p=ord_q(p^2). Then d_p divides i and j; write i=d_p*a, j=d_p*b. Direct powering gives U^(2b)=V^(2a). For odd p, q divides (p^d_p-1)(p^d_p+1) and one factor has valuation 1. Hence p^d_p>=2^h_c-1. Thus
  2b <= 8 log(h2^3)/log(2^h_c-1).
If the reduced supplier forbids these coefficients, U=1. The source order bound at the FULL modulus yields 2^s<=(p+1)*2i, impossible at the retained ranks/scales (p<=k*t=O(x^10), i=O(y), 2^s>=x^11). This proves the precise odd-prime short-arc exclusion for the actual consumer. The source p=2 branch uses the original 3-adic congruence, and cmSign_eq_of_thick uses the original congruences: neither uses the universal spacing field. Preserve both proofs. Do not extend the claimed cutoff to arbitrary calls to not_thick_of_short_arc.

## 3. Primitive DepthPairs and a constructive weighted-conflict relaxation

For nonsplit p>=13, p<=k, set E_p=1+ceil(log k/log(p/2)); for large x, E_p<=s. Here h2=r^8, k~x^5, log k<=5y+O(1). Put c0=ceil(60b/k), n_sigma in [nominalWeight sigma, nominalWeight sigma+x^42], hence n_sigma<=3b. For every e>=E_p,
  n_sigma/p^e <= c0/(p*2^(e+1)),
because (p/2)^(e-1)>=k and c0*k/4>=15b. The original htheta proof (for e<=s) is unchanged, and the p>k branch needs no spacing.

Let z=placeOfInt(-p), d'_p=ord_q(-p). If sigma,z^i sigma,z^j sigma are thick with 0<i<j<=2E_p, then d'_p divides i,j. With a=i/d'_p, b=j/d'_p, the image ratios satisfy U^b=V^a. As p^d'_p>=q-1, and log(p/2)>=(1-log 2/log 13)*log p, the coefficients satisfy
  b <= 4+2 log k/((1-log 2/log 13)*log(q-1)).
A reduced Behrend condition with this coefficient bound forces U=1, contradicted by the source full-modulus order bound. This establishes no triple for the actual short packing range. It applies also to the even combined exponent used in the two-successive-link argument. Ramified p=d has no thick-thick pair by the unchanged source ne_d_of_placeClass_eq. The source's odd target is placeOfInt(-p^e)*sigma=z^e*sigma, not z^e for even e.

There is also a more general POSITIVE local construction, which allows conflicts instead of requiring their absence. For p inert, take all edges (sigma,e) with e positive odd, e<E_p and both endpoints sigma,z^e sigma thick. Two distinct edges conflict if their endpoints intersect, or if one source t has z^j t equal to the other's target for some positive odd j smaller than that other's exponent. This is exactly a sufficient conflict rule for the original IsFrobPacking. A single edge has no self-loop or self-conflict since ord(z)>2s for p<=k by the source order bound.

Greedily select a conflict-free edge set by increasing exponent e. For each selected edge set i_sigma=e, y_sigma=floor(n_sigma/p^e); use y=0 otherwise. Its degree capacity holds: sources spend at most n_sigma; targets have no outgoing mass and at most one incoming mass, at most n_target since both weights are thick and n_sigma<=2 n_target for large x. The no-shorter-odd-link constraint follows from the conflict rule. Let C_p=sum over unordered conflicting edge pairs of p^(-max(e,e')). Each rejected edge has an earlier selected neighbor; charging to that pair is injective. Hence the total missed short-link mass is at most 3b*C_p. This is a constructive sufficient estimate, not a necessary bound or a countermodel.

For clarity, the complete termwise replay for p<=k is as follows. In the live inverse-power sum restrict to positive odd e (or all positive e if p=d). For e>=E_p pay the tail above. For e<E_p with a thin source or thin target, n_sigma/p^e is bounded by the original positive-part localAsk(w_sigma,e) plus at most 2(b2+a/x1), paid by htheta e. If both endpoints are thick and the link is selected, the quotient is bounded by y_sigma+1, also paid by htheta e. If a candidate link was rejected, charge its n_sigma/p^e to the missed mass. Summing the geometric reserve gives c0/p per place. Each depthLossInt is the square of a product of c0 consecutive positive integers, so v_p(depthLossInt)>=2 floor(c0/p)>=2c0/p-2. Consequently the original second packing alternative follows whenever
  3b*C_p <= f*(c0/p - 4b2 - 2).
At the unchanged scales the right-hand side is positive and asymptotic to f*c0/p uniformly for 13<=p<=k: b2=O(a/x1+N1), c0/p>=60b/k^2, x1>=x^10^6. In particular zero conflicts suffice. Every conflict yields a three-point configuration with positive offsets <=2E_p (same source, same target, chained endpoints, or shorter odd collision), except identical edges or short cycles, already excluded. Thus Section 2's reduced supplier plus the primitive packing coefficient bound proves the zero-conflict case. The weighted-conflict criterion gives a new route to denser profiles even if some actual configurations are present. No improvement of global density via this latter criterion has yet been established; the Selmer consumer must also be satisfied.

## 4. Optimize the common construction

Use B=ceil(C*y/w) with a fixed sufficiently large C (for example 2000 for large y), w=h_c log 2. This covers both primitive bounds since log(h2^3)=24 log r<=120y+O(1). Let n be the nearest positive integer to sqrt(2 log Q/log B), and M_digit=floor(Q^(1/n)/B). The source exists_three_term_free sphere bound in the cyclic image gives at least M_digit^(n-2)/n exponent values. Lifting all fibers,
  log Delta <= w+c log 3+n log B+2 log Q/n+log n+o(1),
where Delta=T/|H|, T=3^c*2^s and log Q=11y-w+O_P(1). Floors cost o(1) here. Taking w=sqrt(44y/log y)+O(1) by rounding h_c, log B=(log y+log log y)/2+O(1). Expansion gives
  log Delta <= 2 sqrt(11)*sqrt(y log y)
             + sqrt(11)*sqrt(y/log y)*log log y
             + O_P(sqrt(y/log y)).
This is stronger at second order than the earlier specific w=sqrt y choice; it is NOT a lower bound for achievable density. The leading 2sqrt(11) improves on 2sqrt(22). Within this particular sufficient envelope w+2 sqrt(2(11y-w) log(Cy/w)), the leading coefficient cannot be made smaller merely by changing w: if w grows faster than sqrt(y log y), the congruence cost dominates; otherwise log(Cy/w)>=(1/2-o(1))log y. This is an analysis of the certificate, not an obstruction to new constructions.

## 5. Preserve the global dependencies and distinguish scope

On original Data the verified finite global cost and its conventional uniform evaluation remain m*rem<=C_P*f*a*L, L=log b. The exact remainder identity divides by m*a*|H| and the independent linear polar window permits L=(K*10^6*y)^6. The classical fixed-base prime-window proof uses the fixed finite real-character family and standard effective PNT in progressions; the analytic existence/asymptotic argument is conventional, not a Lean theorem. The old admissible-data route yields the exponent 2sqrt(22) with this polylogarithmic multiplier.

With the reduced thick supplier, the two mathematical local replays above preserve the intended conclusions, but the original Data type still carries its stronger universal field. To obtain a new formal global endpoint, create a separate source variant with a spacing certificate (old universal or primitive supplier), adapt DataExist and CrystallineSplitDataSuppliers, use actual hT in OnePlaceDefect, replay DepthPairs with E_p and the same reserve, then rebuild the entire global chain. Preserve original-data obstructions on the original variant, not as statements on relaxed data. Recheck the common crystalline, height, filling, norm, gauge, index, and remainder identities, including the full signed crystalline deduction. No new axioms or sorry. If the generalized endpoint and the uniform analytic supply are verified, the new conventional direct target is
  R_(d,N0)(x) <= C_P*y^6*x^(-1/2)*
     exp(2sqrt(11)*sqrt(y log y)+sqrt(11)*sqrt(y/log y)*log log y
         +O_P(sqrt(y/log y))) + x^(-10^6).
The theorem is one-sided and does not improve the absolute GRH consequence O_P(x^-1/2). No new proof of GRH is claimed.

## 6. Literature and next priority

Shapira, Acta Arithmetica 122 (2006), 17-33, DOI 10.4064/aa122-1-2, is already credited by upstream DataExist. The new ingredient is not the sphere construction. Paper 312 (rStation, 6 Dec 2026, https://rstation.ai/problems/riemann_hypothesis/papers/312) explicitly retains B=324s in Theorem 3 and uses a subexponential L; it cites Paper 301 for its Behrend and polar optimization. This verifies a concrete contrast, not universal priority. Related work: Dehaye--Froehlich, arXiv:2612.04205, on normalizations/recursions. Full comparison of all competing proofs remains necessary.

The highest-value next target is joint, not an isolated counterexample: use the weighted conflict allowance to construct a significantly denser profile while also satisfying the actual Selmer arc condition; or design a signed height comparison on the same datum that removes the T*a*L excess without breaking filling or the exact prime-sum identity. A difference of two upper bounds is not a signed comparison. The existing capacity, convolution, and level-feedback results prohibit naive full-coset saturation and mass substitution, but do not rule out these two constructive directions.

Exact local numerical regressions (not formal proofs): 6,644 order-size cases, 5,700 primitive square-arc relations, 9,966 primitive packing relations, 340 exact coset-fiber checks and 62,592 tail inequalities, 85,242 total. The workflow source and all new manuscript material are to remain research-draft until the actual relaxed-data regression gate is closed.
