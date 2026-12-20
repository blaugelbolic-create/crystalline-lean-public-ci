# V025 · Joint theta pairing before the comparison bound

20 December 2026. Ordinary mathematical deductions for the compact construction. No Lean compilation or priority claim. All earlier files remain unchanged. Source paths below refer to [C, commit 72fead102f663d5c7a407964a13dc0cf9d977207](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src). Use the explicit comparisonForm of C, not arbitrary witnesses of an existential statement.

## 1. The equality before the inequalities

Fix the datum D and lift j. Denote the two maps by $U_t=\mathrm{goodLift}_t$ and $G_t=\mathrm{comparisonForm}_t$. Use orthonormal coordinates on good forms F, but **the original filling coordinates** in each table slot $(i,c)$, with positive definite Weyl metric H. Let $i=(s,h,\rho)$ consist of the residue matrix, flat class and ordered row choices. Define a matrix by its entries
$$
 M_{ic}[a,l]=\int \overline{F_a(g) f_i^\natural(g)}
        \,\mathrm{tableTheta}_j(\delta_c e_l)(g)\,dg .
$$
Here $F_a$ is an orthonormal basis vector. The second factor is the conjugated small theta kernel with the conjugated table input. The first is the integral against the carrier, with its trace character and determinant polynomials. Both occur at the same g. Write $\beta_s$ for the lattice Weil scalar of the untwisted gluing, and
$$
 C_t=\#\Gamma\,g_{\rm prod}^{\rm loss}\overline{\beta_1}/\overline{\kappa_t}
$$
where $\beta_1$ here denotes lineScale, not a matrix weight. Then in these coordinates
$$
 (U_t^*G_t)_{ic}=C_t\overline{\beta_s} M_{ic},\qquad
 U_t^*G_tG_u^*U_u=C_t\overline{C_u}\,B,\qquad
 B=\sum_{i,c}|\beta_s|^2 M_{ic}H^{-1}M_{ic}^* .
$$
Stars on maps are Hilbert adjoints. On coordinate matrices they are conjugate transposes. The inverse H comes from the Riesz map. The direct sum over slots removes cross terms between distinct table slots **exactly**. Within each slot, entries, theta summands and the two integration variables can still interact. No factorization of those integrals is asserted. For an explicit V018 witness $AA^*=|C_1|^2B$. The same equations hold after compression by an isometry on good forms. For any finite family of twists the block operator is a rank-one scalar outer product tensored with B. This is rank one in the twist index only. It does not bound the rank of B or the separate lift Grams of V023.

Sources in C are [ComparisonForms 17–110](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/ComparisonForms.lean#L17-L110), especially the definition of glueLattice depending only on the matrix, [GluedFormTheta 368–380](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/GluedFormTheta.lean#L368-L380), [Separation 101–112 and 190–194](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/Separation.lean#L101-L112) and [LineCoordinates 123–135](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/LineCoordinates.lean#L123-L135).

There is no single first inequality across the proof DAG. On the archimedean comparison branch [ComparisonForms 131–163](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/ComparisonForms.lean#L131-L163) replaces class sums and vector sums by cardinality and triangle bounds. This bounds G directly. It does **not** first compute B. [LiftVolumeHeight 76–93 and 103–125](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/LiftVolumeHeight.lean#L76-L125) bounds the eigenvalue product by a common cap and cancels the comparison determinant in a ratio. Undoing that cap does not introduce new twist directions.

## 2. Computing the gluing weight from the indicator alone

At a chosen place use the length-two ring $R=\mathcal O/\pi^2$ with residue size q. Write N for the size of BigIndex, b for SmallIndex, r for RowIndex and a for CarrierIndex. In the compact construction $a=3m\le N$. Put $k=\operatorname{rank}_{\mathbf F_q}(s\bmod\pi)$. Let $D_L=\pi\gamma_L^{-1}$ locally, with the local generator from the source. We claim
$$
 v(\det D_L)=N-k+r,\qquad v(\det\gamma_L)=b-r+k,\qquad
 |\beta_s|^2=\prod_{w\ {\rm chosen}}q_w^{r(b-r+k_w)} .
$$

Indeed the indicator in [GluedFormTheta 211–244](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/GluedFormTheta.lean#L211-L244) describes exactly the solutions of $D_L X=\pi\,\mathrm{incl}$ modulo $\pi^2$. Localize by CRT, taking the indicator constant one. In the big/small block order let E,Z be the two inclusion matrices. The right-hand side parametrizes
$$
 X_{\rm small}=Z Y^{-1},\qquad X_{\rm big}=(E+J)Y^{-1},\qquad
 Y=I+\pi T,\quad J=\pi J_0,\quad \bar s J_0=0 .
$$
Distinct Y give distinct small blocks since Z is injective. For each of the $q^{r^2}$ choices of Y there are $q^{(N-k)r}$ choices of J, by the stacked matrix $(s;\pi I)$. The entire affine fiber is congruent to a single matrix modulo $\pi$. Its cardinality is also $|\ker(D_L\bmod\pi^2)|^r$ since it is nonempty. Every kernel vector is divisible by $\pi$ by varying a single column. Consequently each elementary divisor exponent is 0 or 1, since an exponent at least 2 would yield a primitive kernel vector. Counting now gives the first identity. The other identities follow from the total size N+b, the normalized local absolute value and the unitary character in [weilScalar](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/GluedFormTheta.lean#L161-L165). This reasoning does not select a special Hermite representative. It determines the modulus, not the phase of a single unsquared pairing.

## 3. Two exact summations and the symmetry test

**Ordered rows.** For fixed matrix and flat class the chosen short basis is independent of the lists. In the two copies of the large theta polynomial let X and Y be the two flat variable matrices after multiplication by that embedded basis at a place. For a list of length n=2m,
$$
 \sum_{\rho:[n]\to[6m+1]}\overline{\det X_\rho}\det Y_\rho
 =n!\det(X^*Y).
$$
Repeated rows vanish. Every subset occurs in n! orders with cancelling permutation signs. Apply Cauchy–Binet and multiply the result over the independent lists and places, raising each factor to reducedHalfGap. The small theta and H are unchanged. This is an identity of polynomial coefficient tensors before applying the theta functionals. It requires no interchange of an infinite series with an integral. See C/New/Rows/LineCoordinates.lean 53–61 and 130–135 and C/Lib/ClassField/HeckeCharacter/LevelModulus.lean 106.

**Residue matrices.** Normalize the squared weight by its full-rank value. Locally it becomes $w(s)=q^{-r(a-k)}$. Use the unitary finite Fourier transform F associated to the primitive trace pairing, with normalization $|R|^{-aN/2}$. The matrix-label part of the sum in the dual coordinates is $K=F^*\operatorname{diag}(w)F$ (with the opposite convention replace F by its adjoint). In particular:

* $K_{xy}=0$ unless $x=y\bmod\pi$, by summing over lifts of s. On that congruence class its entries depend only on the residue rank of $(x-y)/\pi$, by invertible left and right changes of variables.
* For the full-rank Fourier projector P, $0\le K-P\le q^{-r}(I-P)$. For the product over chosen places the bound uses $\max_w q_w^{-r}$ and the projector onto simultaneous full rank. This is an operator bound, hence remains valid after applying the other linear factors on both sides, with the corresponding complementary quadratic form as error.
* The normalized trace deficit is at most $\delta=1-\prod_{i=0}^{a-1}(1-q^{i-N})\le q^{a-N}/(q-1)$ locally. Each entry of I−K is at most this in modulus. Nevertheless $\|I-K\|=1-q^{-ra}$, witnessed by the constant dual vector. Tiny entrywise loss is insufficient. A vector with at most L nonzero dual coordinates does have relative loss at most $L\delta$ by Cauchy–Schwarz. This is not a sparsity claim for the actual theta functions.

These statements use linearity in the finite datum, or equivalently finite Fourier inversion of the complete family of slot matrices. The invariance of K alone is not invariance of B. For example, for a unitary R on good forms a sufficient test is $R M_{ic}=M_{\pi(i,c)}V_{ic}$ with a weight-preserving slot permutation and $V_{ic}^* H V_{ic}=H$. Then $RBR^*=B$ by substitution. More generally, if $L=[|\beta_s| M_{ic}H^{-1/2}]_{ic}$, the exact condition is $RL=LQ$ for some unitary Q on the entire whitened table space, by equality of the two left Grams and extension of the resulting isometry on adjoint ranges. Such a Q need not be arithmetic or preserve the labels. For a proposed orthogonal cut P on good forms take R=2P−I. This tests the full comparison including both factors. It does not prove that the proposed label cuts satisfy it.

## 4. A quantitative restriction on the remaining scalar

In C/New/Rows/Separation.lean 44–65 and 101–112, $|C_t/C_1|^2$ is the ratio of heckeValueProd. Each of its three factors includes an explicit excluded-norm power and a product over integer z from 1 to e of $|L^S(z,\nu)|^2$ on E. See C/Lib/SiegelWeil/Tower/LargeSideConstantTerm.lean 22–26 and C/Lib/ClassField/HeckeL/EulerProduct.lean 119–124. Separate the explicit norm powers throughout.

For $X=\exp(\mathrm{logX})$, the source [m_mem and m_pow](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/AdmissibleData.lean#L29-L35) give $2^s=m^{22}\ge X^{11}$. At any place above an odd rational prime p, the reduction of a primitive $2^s$-th root retains its order, since the order is prime to p. Thus $q_w=p^{f_w}\equiv1\bmod 2^s$. At 2 the field contains the roots of order $3^c$, $c=\lfloor\log_3 s\rfloor+5$, so $f_w$ is a multiple of $2\cdot3^{c-1}>54s$ by lifting the exponent. In particular no finite Euler atom $q_w^k$ lies below $X^{11}$ for large X. This gap is in norm, not in the underlying rational prime.

Even if we group the Euler factors by rational prime, for $3\le p\le Y$ odd we have $f_w\ge 2^s/(p+1)$. For even f use $v_2(p^f-1)=v_2(p-1)+v_2(p+1)+v_2(f)-1$ and one of the first two valuations is 1. For odd f use $2^s\mid p-1$. Hence every such norm, including the places at 2, is at least
$$
 Q_*=\min(2^{54s},3^{2^s/(Y+1)}).
$$
For one place the absolute log contribution of one squared L-product is bounded by $2\sum_{z\ge1} q_w^{-z}/(1-q_w^{-z})\le 8/q_w$. This uses only finitely many local factors and remains valid by removal at z=1, without an absolute convergence assertion there. For the ratio of the three products the absolute log contribution from all places over $p\le Y$ is at most
$$
 48 [E:\mathbf Q]Y/Q_* .
$$
For $Y\le X^2$ this tends to zero since $[E:\mathbf Q]\le2N_0\,3^c 2^s$, $N_0\le10^{-14}\log X$ and $s\le32\log X$. For the odd primes alone the decay beats every power of X. This does not control the excluded-norm powers, the tail, the dependence of the global characters on the datum, or B. In particular it does not exclude other arithmetic encodings or a rescaled inversion. It rules out a straightforward identification of the norm-window Euler atoms of this scalar with the rational-prime window at comparable scales.

## 5. Where the unsolved comparison actually lies

C/New/Columns/SizeEstimates.lean 28–30 sums localAsk with $2\log p$ on the column branch. C/New/Endgame/ShortAndEnough.lean 86–100 rewrites the remainder by primeError, and lines 140–154 use the scalar rational rescaling. C/New/Main.lean 121–146 compares the two height bounds. These inputs are already summed when they meet the row bound. Pairing two copies of the final height inequality does not restore the signed prime-pair kernel.

The calculations isolate a rank-weighted finite Fourier operator and the determinant kernel on the row side. To use them for V024 one would still need a quantitative identification of the relevant prime-indexed vectors in the actual theta image, including their component in the full-rank projector and the common arithmetic direction. No bound of 8/13 follows. The [V024 adversarial audit](../v024/AUDIT.md) still applies.

Run check.py with Python and NumPy. Its finite tests are reduced models, not evaluations of the automorphic integrals.
