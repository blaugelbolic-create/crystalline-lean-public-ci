# Relative group-ring clearing for the verified label endpoint — 9 Dec 2026

## Source and exact scope

Pinned compact source 72fead102f663d5c7a407964a13dc0cf9d977207.
Verified endpoint 5bf6fac5048a97559ee4092ba1893392c963ec59, run 48272525764:
11 modules, 67 audited declarations. The current proof retains all those results.

The new ordinary proof improves the label-repair budget itself. It is not a
proof of the scalar prime remainder, the general Hecke-cut global budget,
or the nonperiodic signed prime-pair variance. The new Lean module is a
candidate for the first, uniform group-order improvement and the relative
algebra identities; the full relative ideal result below is an ordinary proof.

## 1. The actual action is integral before the character projector

Let G = Data.G = product_w GL_r(k_w) (New/Seesaw/IndexTypes.lean).
The original stabilizer allowance n_G = chosenGroupOrder is instead
product_w |GL_{rt}(k_w)| (New/Data/ChosenPlaceLevels.lean).

AuxPair.formAction in New/Rows/StackedDeterminants.lean acts by a right
translation by an integral lift of diag(g,1), multiplied by the product of
the finite-order characters psi_w(det g_w). At every embedding into the
adic field these characters are units. In New/Selmer/BaseLevelOfLabel.lean,
the proof of exists_baseLevel identifies that translation with the
smooth-form lattice and checks that its integral-above-l points remain
integral (Kf_le_localLevel, componentOn_mem_Kf); the pointwise argument
is independent of the Galois-representation existence and auxiliary Q.
The source Weyl-gauge comparison used in the verified label_clearing_integral
identifies this pointwise integral lattice with integralForms.

Consequently any group-ring element b with algebraic-integer coefficients
acts integrally on the SAME lattice used by DenominatorLe, at every
embedding. This is a linear combination of integral translations, not
division by the group order. IsCentralProj.isChar in
Lib/LocalGL/Green/MackeyFormula.lean states exactly that
g -> |G| e.coeff(g) is a character for a central idempotent e; its values
are algebraic integers. Thus |G| e_S clears the projector, and not only
the much larger n_G. The local pivot proof, with its same q_S, then yields
HeightLe(d_S k(B0 log b-U)+q_S log |G|, M_0,S/M_iota,S).
All beta and comparison witnesses and the archimedean bound are unchanged.
No extra auxiliary-place condition is necessary for this clearing lemma.

For q>=2,
|GL_n(q)|=q^(n^2) product_{i=1}^n(1-q^(-i)).
The product is >= (1/2)(3/4)(1-sum_{i>=3}2^(-i))=9/32>1/4,
including n=1 by monotonicity. Hence, if rt>=2,
log |G| / log n_G <= r^2/(r^2 t^2-2).
For t=5r this is asymptotic to 1/(25r^2).
This is a reduction of the ADDITIONAL label rank cost only; the original
full-space rank cost is zero, so it is not a new scalar remainder bound.

## 2. Relative rather than absolute denominators

Choose a finite cyclotomic splitting field K for G containing the
coefficients of the label idempotents, with integer ring O_K.
Write e0=sum of all good labels, eS=sum of the chosen labels, eC=e0-eS.
Define
    N_S=min {n positive integer : exists b in O_K[G], b e0=n eS}.
The set of admissible integers is an ideal in Z. It is nonzero:
|G|eS has integral coefficients, and eS e0=eS. Thus N_S divides |G|.
The exact integer is an annihilator order, not an assumed denominator.

For a given witness b, let E'=rho_theta(b) on the actual auxiliary form
space. Every rho_theta(g) preserves the full lift space W by the original
equivariance Data.groupAlgAction_auxLift and centrality of e0 in the
source good space; the inverse also does. The invariant ordinary inner
product (AuxPair.innerAt_formAction at sigma=1) therefore implies
preservation of W^perp. Each test M_w=im rho(e0) intersect ker H_w is
invariant under all g and their inverses: e0 is central and the original
off-level Hecke action commutes with the group action
(verified V017.groupAlgAction_hecke_commute). Thus each M_w intersect
W^perp and its orthogonal complement are invariant; E' preserves the
full tested space. This uses no assertion of self-adjointness of b itself.

Because rho(e0)|W=identity, b e0=n eS implies
E'|W=n rho(eS)|W. With Z=rho(eS)W and Y=W intersect Z^perp,
it follows that P_Z E'=n P_Z and P_Y E'=0 on the entire space:
E' preserves W^perp, and its restriction on W has the stated action.
By section 1 E' preserves the original adic integral lattice.

These are precisely the four hypotheses hEint,hEtest,hret,hleak of the
verified V017.cutRepairIn_of_rank. The actual Auerbach leakage rank
remains q_S. At every embedding choose E' with the SAME positive n=N_S.
The verified local rank cost is q_S v_l(N_S) log l, and the common global
height witness is multiplied by N_S^q_S, exactly as V017EndToEnd.
We conclude, in ordinary mathematics,
    HeightLe(d_S k(B0 log b-U)+q_S log N_S, M_0,S/M_iota,S).
The proof uses the same fit family, comparison map, cut denominator and
conjugate archimedean estimates; no new arithmetic assumption.

This relative integer is symmetric: if b e0=n eS then
(n*1-b)e0=n eC. Hence N_S=N_C.
If nS eS and nC eC are individually integral, the two operators nS eS
and nC(1-eC) have the same normalized action on W. Bezout combines
them to clear with gcd(nS,nC). Thus N_S divides that gcd, but can be
strictly smaller. If only a subset of good labels occurs on a fixed
source good space, replace e0 in the interpolation equation by the sum
of those occurring labels (the tests still use the original e0).
This is an additional exact reduction when the occurrence set is known.

## 3. Exact computation and central-character cuts

Set F0=|G|e0 and FS=|G|eS in O_K[G]. Right multiplication by F0 is an
integer matrix on a Z-basis of O_K[G]. The equation b F0=n FS is
equivalent to the relative equation, because K[G] has characteristic zero.
The order of the class of FS in the additive cokernel of that matrix is
exactly N_S. It can be found by Smith or Hermite normal form. Its order
divides |G|, so it is finite. This optimizes the uniform scalar within
the stated group-ring criterion, not all possible integral operators on
the actual automorphic lattice. Explicit full group-ring enumeration is
not feasible at the growing ranks of the construction; character
factorization and central restrictions are the practical alternatives.

If a cut is defined by the restriction of good irreducible characters
to the center Z(G), use the corresponding sum of character idempotents
of the center, embedded into K[G]. It acts on each good sector by the
required 0 or 1. Multiplying by |Z(G)| clears its coefficients, giving
N_S divides |Z(G)|=product_w(q_w-1). In particular
log |Z(G)|/log n_G <= 1/(r^2 t^2-2).
Nontrivial occurrence of such a split on the actual good space has not
been established; no such occurrence is inferred from the abstract group.

Example C6: good summand consists of trivial and sign characters.
The absolute trivial projector has denominator 6; 1+g is an integral
operator acting as 2 on trivial and 0 on sign. Conversely evaluations
at 1 and -1 are congruent modulo 2 for integer polynomials, so N_S=2
over Z. Example C24: good rational sectors are trivial and primitive
order 6. The polynomial g^2-g+1 acts as 1 on trivial and 0 on the
order-6 sector. The relative denominator is 1 although the absolute
projector has denominator 24. These are exact finite models, not
automorphic examples. The companion HNF audit over rational cyclic
group rings checks 9,670 cases, 5,530 strict nontrivial absolute
improvements, 4,414 strict improvements over the complementary gcd,
and 144 GL order divisibility tests. See script for exact scope.

## 4. Analytic disposition

The above closes an unnecessary denominator overestimate. It cannot
control the residual of the actual signed prime variance by itself.
The recent zero-dependent mixed-moment literature offers a genuinely
different route to the simple-zero objective: Xu arXiv:2611.34546v2 and
Knausgard's localizing matrix extension. A new distinct-zero submission
on Dec 9 reports 0.857506646 under RH; if valid, the elementary inequality
N_s>=2 N_d-N implies 0.715013292 simple. This is external, not our result,
and no independent replay is claimed.
https://riemann-fail.vercel.app/submissions/knausgard-rh-titan20-distinct
The direct relative group-ring theorem does not prove a new zeta
proportion. Neither the signed variance constant nor a transfer from
crystalline witnesses to that prime-pair statistic is asserted closed.
