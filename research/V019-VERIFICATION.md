# V019 · Simultaneous comparison on label cuts

Oliver Tuma's comparison project · 19 December 2026

[Checked commit](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/commit/3933204db6b85bc5e6555258acf154a6f52e5a09) · [Job](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/actions/runs/50507529553/job/155844303461) · [Artifact](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/actions/runs/50507529553/artifacts/17317732317)

The job replayed V018Explicit, V018ZeroCost and V019Transport via leanchecker with cached compact dependencies. All eight V019 profiles and all three V018 profiles contain only propext, Classical.choice and Quot.sound. Two linter warnings concern unused section instances in stacked and delta_datum. GitHub reports artifact SHA-256 `a424ee3dd51cb3ac544590f3438885138284d561b9260f7436cdf73bccb310c2`. Earlier attempts 50504870243, 50505632793, 50506224817 and 50506834016 failed during elaboration. The final job uses the original V018 statements and keeps the original fixed witness.

## What the proof checks

[Source](symmetry/V019Transport.lean) builds on V018. It uses the actual untwisted comparison map, the actual principal action restricted to the image of the good idempotent and the product measure quotient integral from the compact source. In the statements below, C denotes [the pinned compact sources](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src).

For each lift and each group element separately one needs the following data. Write k for its fixed compact lift. Let p permute member indices, q permute small classes, and let V act on the table by taking the entry at (p(i),q(c)), applying a compact conjugate Weyl action depending on c, then multiplying by a phase of modulus one. Write w_i for the conjugate of the chosen glued lattice's Weil scalar.

```math
\begin{aligned}
 f_i(g)&=a_i f_{p(i)}(gk),\\
 \Theta((Vz)_i)(g)&=b_i\Theta(z_{p(i)})(gk),\\
 w_i\overline{a_i}b_i&=w_{p(i)}.
\end{aligned}
```

These three lines are the remaining hypothesis in `pairing_of_coordinates`. In particular they contain no adjoint, projected pairing, comparison operator or rank hypothesis. The same choice must work for all forms and tables. The Lean implication uses conjugation on the first factor. The complex phase in the small kernel is outside its definition, which already includes conjugation.

The Gram equality follows from C/Lib/GLn/SchurModule/WeightRepBasic.lean, `gramForm_conjWeylRep`, applied to the SmallFormValues inner product, then summing twice. Finite dimensionality gives surjectivity. Right invariance of the integral is justified on the full product by rapid decay. Applying `inner_adjoint_comparisonForm` and cancelling the common nonzero factor gives
`<U x,A V z> = <x,A z>`. Thus A*U = VA* and AA*U = UAA*. Monoid algebra induction and symmetry of the label projections give PairingSymmetry. V018 then removes the additional cut term with a single fit family. No scalar action on multiplicity spaces is needed.

## A triangular substitution for the actual glue test

Write E and J for the two fixed inclusions, and X and Z for the big and small row blocks. For any invertible d on the big coordinates use

```math
 M_d(X,Z)=(dX+(E-dE)J^tZ, Z).
```

The inverse is obtained by replacing d with its inverse. Crucially, the summation variable Y in C/New/Rows/GluedFormTheta.lean, `IsGlued.indicator_eq_sum`, need not move. If ZY differs from J, both terms vanish. Otherwise the transformed first block after multiplication by Y is E+d(XY−E). The upper test is then exactly the test for sd, and the lower test is equivalent by invertibility of d. The resulting equivalence for any two glued lattices is `glue_test`. No compatibility of the existential choices is assumed.

[Finite control](symmetry/check_glue.py) exhausts 96 invertible two-by-two matrices over Z/4, 256 block inputs, 16 test rows and both possible Y. All 786432 tests agree, including 7680 positive tests. Omitting the correction gives 11776 disagreements. This exercises the block identity in small dimensions. It does not evaluate a theta integral.

## Further ordinary argument for the scalar, outside the Lean result

Take the base matrix (E,J), fixed by M_d. The term Y=1 contributes one, and JY=J forces Y=1. Hence the base solves both affine tests. Subtracting the base identifies the kernels of the reduced inverse matrices via M_d. At each chosen place, take inputs supported in a single column and at that place using CRT. This uses the positive rank of the source. Lift d to a local integral invertible matrix. Its triangular extension is unimodular.

Write O for the local valuation ring, π for the local generator and C_s for the local matrix of the chosen lattice point. The defining integrality of π C_s⁻¹ holds at this place. At its conjugate the generator equals one, so the unitary inverse relation gives integrality of C_s here. For an integral column v,
```math
 \pi C_s^{-1}v\in\pi^2 O^n\quad\Longleftrightarrow\quad v\in\pi C_s O^n.
```
The latter lattice lies in Oⁿ and contains π²Oⁿ. Pulling the kernel equality back from the residue ring now gives M_d C_{sd} Oⁿ = C_s Oⁿ. Taking determinants yields equal valuations. This bypasses the proposed first-order dimension count in Proof.md.

In fact the ratio of the two detOn ideles has infinite part one and finite part a unit everywhere. Its idele absolute value is one. The compact source defines the first character of the auxiliary pair as a power of upsilonU1, the restriction of υ. Its space character is the product of the base change and a power of υ. Both the ratio and the ratio divided by its conjugate have trivial infinite part and integral unit finite part. Hence υ_unit evaluates both to one. This predicts **equality of the complex Weil scalars** for this orbit. This argument uses the specific untwisted character, not an arbitrary ramified character.

Source anchors are C/New/Rows/GluedFormTheta.lean (DividedLattice and weilScalar), C/Lib/Weil/MixedModel/AdelicSum.lean (detOn), C/New/Rows/StackedDeterminants.lean (AuxPair.a), C/Lib/Weil/Construction/PairDefs.lean (spaceChar and upsilonU1) and C/Lib/ClassField/HeckeCharacter/SplittingCharOnU1.lean.

## Checks still needed for the two kernels

The proposed choice is p(s,l)=(sd,l), with d the block lift of K on the W coordinates, and K the reduction of k modulo the squared modulus. The large datum identity is `trace_datum`. In C/New/Rows/LineCoordinates.lean the character on the translated target is evaluated via the source character upsilonU1 raised to m. Its compact determinant value is one by `AutChar.HasWeight.apply_det_eq_one`. Use C/Lib/Weil/DualPair/TwoLineTerms.lean, `modKernel_mul_Kf_right`, before integrating over the carrier. Formal identification of the block reduction with d is still needed.

For the other kernel use Q = diag(K,1). The inclusion J satisfies QJ=JK. The test `delta_datum` converts right multiplication by K into left multiplication by Q, hence the finite target translation is by a lift of Q⁻¹. Both characters are powers of upsilonU1 and have trivial tame part. After the class decomposition, if c maps to c′ under translation, the transformed coordinate at c′ must read the old entry at c. Thus q in coordMap is the inverse of that class permutation. The rational element introduces a compact infinite rotation. In negative letters the substitution by y⁻¹ corresponds to Schur of the inverse transpose. Since the polynomial input is star of the coefficient vector, the induced action on the coefficient must be conjugated as well. A direct formal identification with the rotation used in coordMap remains necessary. The Gram result alone does not imply that identification.

More explicitly, let τ send the input class c to the class of its representative times the target lift l. Write h_c l = γ_c h_{τ(c)} w_c at the finite places. Normality of the principal level in the compact subgroup gives invertibility of τ by using l⁻¹. Removing the rational point on the left leaves the infinite factor y_c = γ_{c,∞}⁻¹. The level element w_c fixes the datum. In the convention of realPairWeil_fockLetters the resulting polynomial has substitution y_c⁻¹ on the rows. For the negative letters, toPoly_schur with equal ranks has determinant correction zero. Thus the coefficient of the polynomial changes from star(v) to Schur(conj(y_c)) star(v). Since the Schur construction is defined over the integers, the latter equals star(Schur(y_c)v). This identifies the proposed coordinate at τ(c) with conjWeylRep at conj(y_c) acting on v. It is important to use the conjugated matrix in this last expression.

Consequently the proposed specialization takes q = τ⁻¹, the rotation at c′ to be conj(y_{q(c′)}), every coordinate phase equal to one, and a_i=b_i=1. The source conventions to verify in a full Lean proof are the finite lifts, the passage through the rational theta action and the identifications of the polynomial and coefficient representations. This specialization is a mathematical argument pending formal checking. The job establishes the implication from the three equations above.

Compare C/Lib/Weil/Fock/ReproducingFormula.lean, lines 114–123, C/New/Forms/AuxiliaryPair.lean, realPairWeil_fockLetters, and C/Lib/GLn/SchurModule/Gram.lean, toPoly_schur. For general background see [W. T. Gan, Automorphic forms and the theta correspondence](https://swc-math.github.io/aws/2022/2022GanNotes.pdf). The specific transport here requires the source conventions above. No literature priority claim is made.
