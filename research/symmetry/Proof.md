# Does the explicit comparison map mix label cuts?

Source audit, 19 December 2026. Working mathematical derivation for Oliver Tuma.
Reference C is lsernau/grh-lean at 72fead102f663d5c7a407964a13dc0cf9d977207,
under grh-compact/src. Reference T is blaugelbolic-create/crystalline-lean-public-ci
at 8bc482887b005c976f6f54ad28b465717a92a9fe, research/v017.
The argument uses the identities in C as premises. The automorphic steps have
not been elaborated in Lean. In particular a new proof must explicitly choose
the displayed witness rather than eliminate the opaque existential theorem.

## Claim and precise scope

For a fixed j choose A = (goodLift 1 j)* comparisonForm j 1 as in the actual
construction in C/New/Rows/ComparisonForms.lean, lines 200–228. Use the
original Hilbert structures and the complete unweighted PiLp table. Let H be
the good forms on W_j, T the table space, and U the principal action of
G = product GL_r(k_w) restricted to H. Then AA* commutes with U(G).
It follows that every T/V017LabelEndpoint.lean labelCut has zero leakage
rank for this A. There is no assertion of this kind for arbitrary surjections.
The claim concerns ordinary complex inner products, not conjugated norms
at every embedding or preservation of a fixed adic lattice by a change of basis.

## 1. Reduce to the actual paired table

All paths in this paragraph are under C/New/Rows. ComparisonForms.lean
lines 17–31, 77–110, 200–228 give, up to one nonzero common scalar,
with inner product linear in the second variable,

    <F,A z> = const sum_i conjugate(beta_i)
                    integral conjugate(F(g) f_i(g)) Theta(z_i)(g) dg.

Here i=(s,l), s runs through ALL carrier-by-big matrices modulo M^2, l is
the line choice, beta_i is the glued lattice's weilScalar, f_i=fNatural,
and Theta=tableTheta. See LineCoordinates.lean 24–43, 74–77, 125–135 and
Separation.lean 190–201. The factor involving lineScale is common. The table
is an orthogonal sum over i and small classes with identical Weyl Gram
metric on each vector. The argument does not require the table to be a basis.

Lift any element of G to a finite compact k on W. Write K for its reduction
modulo M^2, and D=diag(K,I) on the big coordinates, in the indicated order.
The action is F(g) -> F(gk), by Lib/Weil/Unramified/SphericalHecke.lean
205–211 and Lib/Adelic/CuspForms/RealConvolution.lean 94. It is unitary by
Lib/Adelic/CuspForms/Petersson.lean 141–154. The good projector is central
(New/Trace/GoodIdempotent.lean 111–115,166), so the action restricts.
Changes of variable are on complete integrands, using their left invariance
and the rapid decay used in ComparisonForms.lean and Separation.lean 169–177.

## 2. Translation on both theta factors

By Lib/Weil/DualPair/TwoLineTerms.lean 63–81, translating the target of
fNatural by the block lift sends its trace datum to

    traceChar_s(D^{-1} y) = psi(tr(D^{-1} y s))
                          = traceChar_{s D^{-1}}(y).

The other blocks, the polynomial, and l do not move. The determinant
character on a compact group has modulus one. Thus f_{p(i)}(gk)=alpha f_i(g)
with p(s,l)=(s D,l), the inverse of the datum permutation. In particular the residue ranks
of s agree place by place. See Lib/Weil/Lift/Staircase.lean 28–30.

For the other kernel let J be the inclusion of the first r small coordinates.
For the source variable translation the finite delta datum becomes
1_{yK=J}. This equals 1_{K' y=J} with K'=diag(K,I) on the small space:
both fix y to J K^{-1}. Equivalently translate the target by a lift of
(K')^{-1}. The two determinants produce only phases. Such a lift exists by
Lib/ClassField/HeckeCharacter/LevelModulus.lean 36–42. Right translation
permutes the small double cosets since the principal level is normal in
the compact subgroup (Lib/Adelic/Unitary/CongruenceLevel.lean 63–68).
For each c write c.out times this lift as gamma times c'.out times w,
with gamma rational unitary and w in the principal level. The latter fixes
the finite datum and contributes at most a phase. Move gamma across using
rational theta invariance. The compensating archimedean element is in
the compact unitary group of the definite small space. This is the same
class decomposition used in Lib/Weil/Fock/ReproducingFormula.lean 114–123.

For the small kernel the first character is AuxPair.a, namely
upsilonU1 raised to the negative count m-j (New/Rows/StackedDeterminants.lean
134 and New/Exchange/AlgebraicPartDefs.lean 53). Its weight is m-j.
The second character is upsilonU1^(m/2-j). Both have trivial tame part
(Lib/ClassField/HeckeCharacter/SplittingCharOnU1.lean 41–50 and
New/Rows/Separation.lean 190–193,222–224). In the negative letters the compact
action is row substitution by the inverse, by New/Forms/AuxiliaryPair.lean
97–101. Lib/GLn/SchurModule/Gram.lean 120–124 and 169–175 identify it on
toPoly with the Schur matrix of the inverse transpose (same ranks, no
determinant correction). This is unitary in the Weyl Gram metric since
the inverse transpose of a unitary matrix is its conjugate and the
bilinear Gram adjoint of the Schur matrix is the Schur matrix of the
transpose. Complex conjugation in tableTheta and in its argument conjugates
the coefficient action, preserving unitarity because the Gram matrix is
real. Thus there is a surjective unitary R on the small class table with
Theta(z)(gk)=Theta(Rz)(g). It need not be a pure permutation.

## 3. The possible obstruction from the chosen glue lattice

Work at one chosen split place w with uniformizer pi given by genIdele.
Put N=big dimension, m'=small dimension, n=N+m', h=rank(s mod pi).
Let C be the local component of gamma defining the glued lattice, and
L=pi C^{-1}. The definition of DividedLattice requires L integral.
At the conjugate place genIdele is 1, so unitarity makes C integral at w
as well. Hence elementary exponents of C are 0 or 1. Consequently
d=v_w(det C)=rank(L mod pi). See New/Rows/StackedDeterminants.lean
236–250 and GluedFormTheta.lean 147–166, 226–244.

Here is a way to compute d independent of the existence proof's choices.
Use the block ordering of the splitting. Write E for the big fixed
inclusion, J for the small inclusion. X0=(E,J) solves the glued condition
by Y=I. Perturb by X=X0+pi Z modulo pi^2. The left side of indicator_eq_sum
now requires Lbar Z=0, column by column. On the right Y=I+pi T, and the
conditions are exactly

    Z_small + J T = 0,       sbar (Z_big + E T) = 0.

The bottom pi I of the stacked matrix contributes no further equation.
The small equation determines T uniquely when soluble. Varying T freely
and adding an arbitrary element of ker sbar in the big equation shows that
the dimension per column is r+N-h. This argument localizes by setting all
other components to X0 and using CRT. At those places Y is forced to I
by the small inclusion. Thus n-d=r+N-h, namely

    v_w(det C) = m' - r + h.

In particular the valuations agree for i and p(i). The two detOn ideles
differ by a finite unit idele, on which the character has modulus one.
The idele absolute values agree, so |beta_i|=|beta_{p(i)}|. This does
not assert equality of the scalars, nor that all matrix ranks have the
same weight. It works for ANY choices satisfying IsGlued.

## 4. Consequence

Define V by (Vz)_i = conjugate(beta_{p(i)})/(conjugate(beta_i)*alpha)
times R z_{p(i)}. It is unitary. Indeed in <U F,A Vz> the factor
F(gk) can be kept as is, while conjugate(f_i(g)) =
alpha conjugate(f_{p(i)}(gk)) and Theta(Rz)(g)=Theta(z)(gk).
The ratio above cancels the phase and the glue coefficient, giving
<F,A z> after the integral substitution and reindexing. No compatibility
between choices of V for different k is needed. Hence A V=U A and
U AA* U*=AA*. By linearity this commutation extends to the group algebra.
The projector in T/V017LabelEndpoint.lean is the restriction of exactly
that action. Thus for every label sum P,

    (I-P) AA* P = 0.

No scalarity of AA* on multiplicity spaces is inferred. In the label
height bound the additive rank times log denominator is zero. To apply
this in formal code, strengthen exists_comparison_forms with the explicit
witness or the commutation field and pass it to the fixed comparison lemma
in T/V017JointCuts.lean. There is no need to change the denominator in that
step. The original full-lift GRH bound is not improved by this calculation.

## 5. Verification and falsification boundary

Transfer.lean imports Std only. It checks the abstract Hilbert pairing
implication with covariance as input, finite sums, zero leakage and rank
arithmetic. It does not formalize the local identification of the fiber,
the automorphic covariance, or the end-to-end label bound. The latter
are conventional derivations above, open to independent review.
check.py tests local perturbation counts and finite symmetries with exact
small integers. The finite permutation example is a model, not actual
automorphic data. Missing a column or reweighting one orbit member breaks
commutation in that example. The Lean checker uses the same kernel.

Reproduce with Lean 4.35.0 and Python with NumPy.

    lean -o Transfer.olean Transfer.lean
    LEAN_PATH=. leanchecker -v Transfer
    python check.py

Sources:
https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src
https://github.com/blaugelbolic-create/crystalline-lean-public-ci/tree/8bc482887b005c976f6f54ad28b465717a92a9fe/research/v017
