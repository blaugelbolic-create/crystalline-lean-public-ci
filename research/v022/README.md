# V022 · Cut determinants, prime covariance and a ten-scale simplicity criterion

20 December 2026 · Research branch for Oliver Tuma. This is a mathematical derivation with a rational certificate for its numerical part. It has not been kernel-checked or independently refereed. No unconditional improvement to zero counts is claimed.

Reference M is Oliver Tuma, *Joint Budget and Density Refinements in the Compact GRH Construction*, consolidated v0.20, 9 December 2026, §§9–10 and Appendix A §§8–9. Reference C is [the compact source at 72fead1](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New). All previous files are retained.

## 1. Which geometric observable can carry a covariance?

Fix one lift and the common witness of [V018Explicit](../symmetry/V018Explicit.lean). Write Uθ for goodLift, Gθ for gl, A for the surjective comparison and Uθ* Gθ = γθ A. For a nonzero cut S of dimension r write i for the isometric inclusion, Lθ=Uθ i, Qθ an orthonormal frame of its range, and
```math
 v_S(θ)=\det(L_θ^* L_θ),\qquad
 b_S(θ)=\det(Q_θ^* G_θ G_θ^* Q_θ).
```
The fixed hook factor in compressedGramOp cancels in ratios. Factor Lθ=Qθ Rθ. Taking the determinant of Lθ* Gθ Gθ* Lθ two ways gives
```math
 v_S(θ)b_S(θ)=|γ_θ|^{2r}\det(i^*AA^*i).
```
The rightmost determinant is positive by surjectivity. This is the restriction of C/Rows/LiftVolumeHeight.lean 26–37 and needs no zero-leakage assumption. For a fixed lift and any chosen family of twists,
```math
 \frac{1}{r}\log\frac{v_S(θ)}{v_S(1)}
 =\log\frac{|γ_θ|^2}{|γ_1|^2}-\frac{1}{r}\log\frac{b_S(θ)}{b_S(1)}.
```
Thus every contrast of normalized log volumes with coefficients summing to zero equals the negative of the same contrast of compressed log Gram determinants. For any probability measure on the twists the two contrast covariance matrices coincide. The combined log products per dimension are identical across cuts, hence their covariance across twists has rank at most one. A claim of independent channels from the combined products alone fails even if the V019 geometric symmetry is true. Individual b_S may contain additional information. This is an ordinary complex identity, not a local height equality. V018's per-rank height cap is the same for every cut.

## 2. A finite exact readout and its limitation

The following uses the original explicit rational q of C/Endgame/ShortAndEnough.lean 21–23, 140–149. It is not a property of all existential short-form witnesses. Take a finite observation range X, an admissible d>X, N₀=18480 and a compact datum chosen after fixing d, such that x≥2X, x₁>X, m>X+1 and m>6φ(N₀)(log b)². Such scales exist separately for each d by C/Data/DataExist.lean 49–51. No uniform threshold is inferred. Let t=#tops and f=tφ(N₀).

For an inert prime p≤X the e=1 contribution to localAsk at y=a at each top is at least a/(2p) since nominalWeight≤a/x. The forced term is nonnegative. No such p is short. By C/Curve/LiveSum.lean 19–39 and C/Columns/SizeEstimates.lean 83–85,
```math
 v_p(q)\le 3 f (\log b)^2 a/p-mt a/(2p)<0.
```
For a split p the exponent is nonnegative. Consequently 1−(p/d)=2 times the indicator of a negative exponent in this specific q. Equivalently, on any nonzero projected minor of rank r of the short-form family compared with the same unscaled minor, the rational scaling ratio is q^r. It contains exactly the same sign. The row space is goodForms on Y₀, whereas the V017 cuts live on W_j. This distinction prevents interpreting the scalar readout as a W_j cut pairing. The scalar was chosen from the arithmetic inputs. It cannot alone produce a bound on their covariance.

There is also a readout without q. In [V021](../v021/README.md), for u≤x₁/x the normalized all-place sum divided by f−#thick is F_1(u). For n≤X with n+1≤x₁/x and a≥X, n times its second difference at n is exactly Λ(n)(1−χ_d(n)). The factor n follows by evaluating the single hinge at n−1,n,n+1. This uses all places, avoiding a fixed progression restriction.

Fix the eight-bin test of M §10 at a given T. Choose X above the entire prime-power support from compactness of f. Use a common sign law through order two on p≤X outside N₀. Finite existence alone follows by choosing one prime d>X in each prescribed sign pattern via reciprocity, CRT and Dirichlet's theorem in the reduced class d≡N₀/2−1 mod N₀, then giving all patterns equal mass. The polynomial-conductor refinement of M §9 is unnecessary here. For each d choose the huge auxiliary datum independently. This is not a same-scale supplier.

Let a_p be the signed eight-bin observation of all odd powers of p outside N₀, with the original Λ, 1/√n and f weights. Let B include the even powers, powers of primes dividing N₀ and the negative continuous term, each exactly once. The Hilbert norm integrates over y and v with weight 2κ(v) on 1≤v≤A. Then
```math
 W_d=B+\sum_p 2\mathbf1_{v_p(q_d)<0}a_p,\qquad
 W=B+\sum_p a_p,\qquad
 V_{a,T}=\|W\|^2=\mathbb E\|W_d\|^2-\sum_p\|a_p\|^2 .
```
Indeed the centered law has orthonormal sign coordinates. Polarization gives the full two-observation covariance kernel with the corresponding diagonal correction. The same formula follows from F_1 with the stated corrections. This supplies an exact finite identity, not control of the uncentered second moment. In particular M Appendix A §9.3's blind subset remains an obstruction at the original scale. No uniform error in crystalline estimates is asserted.

## 3. Stronger conclusion from the same analytic premise

Use M §10 exactly, with A=61/50, c=163/100, s=c/T, ℓ=log T, E=449443/5000 and the stated taper g, lag density κ, J, C, smooth test f and c_f=∫f². The coefficients a=(100,115,143,−637,637,−143,−115,−100)/100 here label bins. Define
```math
 R(T)=\frac{V_{a,T}(c/T)}{(c/T)c_f\log T\,C E}.
```
Assume RH and limsup R(T) ≤ D. Using the explicit-formula and counting argument of M Appendix A Theorem 8.1, the cumulative simple-zero proportion satisfies
```math
 \liminf_{T\to\infty} N_s(T)/N(T)\ge 2-J-(D K-1)C,
 \quad K=775009172011/536750000000.
```
For D=3 this exceeds 0.727619510. For D=4.2 it exceeds 0.716036581. The latter is a relaxation of the premise that still beats the former §10 conditional benchmark. These are implications. Neither value of D has been established here.

### Frequency cover

Let d be the jump sequence (−a₀,a₀−a₁,…,a₆−a₇,a₇), h(z)=Σ d_j cos((j−4)cz), w(z)=h(z)²/z². Use
```
1000 r   27  46  57  71 126 137 175 202 374  504
     b   27  59  84  63  94  34 442 112 136 1929
```
For every 1/20≤x≤1,
```math
 \sum_i (b_i/r_i) w(x/r_i)\ge 10^6 .
```
[The exact certificate](verify_cover.py) clears x², uses Taylor enclosures for cosine and linear interpolation with a global second derivative bound. It also recomputes J and C from the density. A floating-point search was used only to select the rational scales and weights. The certificate uses no optimizer or floating-point transcendental functions.

### Change of scale and normalization

Put T_i=r_i T and L=log(min T_i). Use the same lag measure 2κ(t/L)dt/L for all ten integrals on log T≤t≤AL. On this interval it is bounded by (1+o(1)) times each 2κ(t/log T_i)dt/log T_i. Indeed κ is decreasing on [1,A], since g is symmetric and increasing on [0,A−1] and κ(v)=∫₀^{A−v}g(u)g(A−v−u)du. The derivative sign is checked in the certificate. Taking the smallest log prevents an uncontrolled upper tail.

Write ν_t for the centered measure in M Appendix A §8.1. With Fourier phase exp(−iτu), reality and Plancherel give
```math
 V_{a,t}(c/T_i)=\frac1{\pi T_i^2}\int_0^\infty |\widehat ν_t(τ)|^2 w(τ/T_i)\,dτ .
```
Multiply by π b_i r_i T², sum and apply the cover on [T/20,T]. Integrating over the common long lag measure gives an upper bound for the long energy
```math
 (D+o(1))\,\pi c E\frac{\sum b_i}{10^6} c_f T L C .
```
Here every r_i is fixed and log T_i/L tends to one. The Fourier transform of the smooth density subtracted in ν_t is O_j(T^{A/2−j}) on this frequency band by integration by parts. Cauchy–Schwarz therefore replaces the centered transform by the prime polynomial at negligible cost.

For clarity, the short part in the argument of M Theorem 8.1 is now integrated over τ∈[T/20,T]. Montgomery–Vaughan gives its diagonal times 19T/20. The integrated error up to t=log T is O(T) from ∫(1+t)e^t dt/L. The piece L≤t≤log T has bounded width and contributes O(T), including its diagonal. The explicit-formula gamma term still gives κ(0) after normalization because log τ=L+O(1). The baseline is (19/20)c_f T L+O(T). Thus division by the new band length gives K=(355/113)c E·2980/(10⁶·19/20), using π<355/113. The positive multiplicity term is unchanged per unit height. Discarding strips of width √T at the two ends costs o(T log T) zeros. Summing over the disjoint bands with endpoints T/20^j proves the cumulative statement. This argument does not assert the same numerical bound on each dyadic interval.

The sufficient hypothesis can be weakened to the limsup of the b_i-weighted mean of R(r_i T) being ≤D, since positivity and the finite list allow the uniform 1+o(1) changes above. Substituting Section 2 gives the exact remaining average of geometric-scalar observations minus the diagonal. Independent pointwise height caps on the cut volumes fail to give that estimate.

### A numerical target for uncentered data

In the notation of Section 2 put Z(T)=(c/T)c_f log(T) C E. Then Σ_p ||a_p||² / Z(T) tends to one. Indeed different odd powers of one prime have disjoint eight-bin support in y for large T since their log separation is at least 2 log 2. A single atom contributes its squared weight times (c/T)E. Uniformly for t=v log T, 1≤v≤A, partial summation and the prime number theorem give Σ_p (log p)² f(log p−t)²/p = c_f t + o(t). The fixed excluded primes drop out and odd higher powers have a summable squared-weight tail. Integrating gives the claim.

Thus a bound of 4 for the limsup of the b_i-weighted mean of E_d ||W_d||²/Z at the ten scales suffices for the 72.761951% criterion. A bound of 5.2 suffices for 71.6036581%. The sign law may be chosen separately for each scale, with a common law for all terms within that scale. These constants refer to the uncentered second moment over d with the explicit common correction B included. They do not refer to an unweighted count of cuts. The subtraction of one unit of diagonal energy is exact asymptotically. Bounding the second moment over d still includes the unknown energy of its mean.

## Checks and boundaries

Run python3 verify_cover.py and python3 controls.py (NumPy for the second script). The latter includes 150 random complex matrix comparisons, sign-threshold examples, a correlated-sign negative control and a separate complex-exponential check at 200001 points. The existing V020 and V021 scripts were rerun. No assertion about a universal optimum, priority, or a new Lean result is intended.

For related analytic methods see [Carneiro et al.](https://arxiv.org/abs/2108.09258) on the connections between pair correlation and the Selberg integral. The numerical criterion here relies on the manuscript's specified normalization and RH argument. The remaining substantive task is a bound for the common quadratic observable. Neither the finite sign construction nor the Fourier cover proves it.
