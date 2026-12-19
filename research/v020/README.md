# V020 · What the top-place sum forgets

19 December 2026. Finite deduction and adversarial check. This is a research note, with no change to the checked V019 code or claim of a new spectral theorem.

## Source audit

All compact references use [72fead102f663d5c7a407964a13dc0cf9d977207](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New). See Data/Different.lean 23–44, 135–139 and 199–220, Data/AdmissibleData.lean 22–39 and 127–151, Endgame/ShortAndEnough.lean 86–104 and Endgame/PrimeError.lean 23–40. The finite-level labels are polynomial tuples at places above two auxiliary primes (Seesaw/IndexTypes.lean 299–314). Data/ChosenPlaceLevels.lean 18 gives a chosen bijection of places. It does not show that the projected determinants implement the translations below. V018's cut height uses the same dirCost times dimension for every cut. V019 concerns a different inner product from the one below.

## Exact arithmetic incidence

Fix one admissible datum, N = N₀, Q = 3^(floor(log₃ s)+5), L=NQ. The tower modulus is L·2^s. Under placeMulEquiv let T denote tops and H the nonempty thick set. T consists of units equal to 1 modulo N. Every member of H is −1 modulo L by thick_eq_neg_one_mod. Consequently |T|=Q·2^s and |H|≤2^s, so Δ=|T|/|H|≥Q. This uses 2 and 3 dividing N. It applies to the compact interface retaining this congruence.

For n ≡ 1 mod N let v_n(t)=1_H(−nt) on T. These n are units modulo the tower modulus. Each column sums to |H| by multiplication by −n. If v_n(t)v_m(t) is nonzero then nt=mt=1 mod L, hence n=m mod L. The reverse implication need not hold. For a half-open interval of length ≤L all distinct columns in the class are therefore orthogonal. Neither three_term nor pairing symmetry is required.

This incidence is directly recoverable before the sum over tops. Freeze the tower, H, a and x₁. Allow the real cutoff u in the thick part of primeSum to vary as an auxiliary function. After dividing by a and removing the baseline with every cutoff x₁, the result at t is the sum over n≤a, n=1 mod N, of

    λ(n) v_n(t) [(1/n − 1/u)₊ − (1/n − 1/x₁)₊].

Here λ is lambdaClass d N. Other terms vanish by placeClass_placeOfInt_eq_neg_one. Multiplying the forward difference from u=k to k+1 by k(k+1) returns the vector prefix through k for positive integral k≤a. This is exact even at the hinge. Subtract two prefixes for the interval. The frozen auxiliary function need not constitute admissible data at the other cutoffs. Differencing separate upper bounds is invalid.

## What to control

Take (x,x+h] with h=BN, B integral, h≤L and endpoints integral within the truncation. It contains B candidates n=1 mod N. Set w_n=λ(n)−N/φ(N), S=Σw_n, Y=Σw_n v_n. Thus S is exactly the progression error with main term h/φ(N). Then

    Σ_T Y = |H| S
    ||Y||² = |H| Σ w_n²
    S² = Δ (Σ w_n² − ||Y − mean_T(Y)||² / |H|).

Equivalently push Y to the Q classes by adding over t with t⁻¹ ≡ 1+Nr mod L and dividing by |H|. This gives z_r=Σ_{n≡1+Nr mod L} w_n, since each nonzero column lies wholly in its designated fiber. This pushforward works at arbitrary interval length. Thus

    S² = Q (Σ z_r² − Σ (z_r − S/Q)²).

Only in the collision-free range may Σz_r² be replaced unconditionally by Σw_n². The useful direction is a lower bound for nonconstant energy. Uniformly bounding the full norm from above yields only diagonal information. In the short range the bound S²≤B Σw_n² is sharp for constant weights on the candidates. Replacing B with Δ cannot improve it.

An equivalent target without centering by the unknown S is the sum of squared differences. For any collection of these windows let D be the sum of Σw_n² and J the sum over windows of Σ_{r<t}(z_r−z_t)². Expanding one square gives

    Σ_windows S² = Q D − J.

A desired bound Σ S² ≤ C D is equivalent to J ≥ (Q−C)D. Zero-padding alone supplies (Q−B)D. The missing gain is the sum of differences inside the occupied candidate slots, at least (B−C)D when C<B. This is a falsification criterion for any proposed geometric transfer. It is an exact reformulation, not an independent estimate.

For cyclic windows of B consecutive candidates on a sequence of length Q put A(k)=Σ_i w_i w_{i+k} with cyclic indices. Then Σ S² = B A(0) + 2Σ_{k=1}^{B−1}(B−k)A(k). A calculation proving only A(0) leaves all signed lag terms unresolved. The cyclic control below tests this information loss. It makes no asymptotic inference about ordinary prime intervals.

## Scope

From m=2^(s/22) and √x≤m≤2√x, Q is of order log x. For fixed N, the collision-free range is logarithmic, far shorter asymptotically than power-length intervals. For larger h the extra within-fiber cross terms must be included. None of these identities implies pair correlation of zeros. Harper and Soundararajan [arXiv:1602.01984](https://arxiv.org/abs/1602.01984) study lower bounds averaged over moduli. The single structured modulus and the specific weights here require separate estimates.

## Reproduction

Run python3 check_top_projection.py. The model uses actual lambdaClass weights for N=18480, d=9239 and s=22 with two example supports satisfying the residue constraint only. It tests no full Data witness. The trace below uses exact modular arithmetic and rational hinges, with floating point logs and squared sums. Sorting exchanges the original order for a synthetic one. Every cyclic window ensemble has the same aggregate diagonal and first moment under this exchange.

```
disjoint columns 2187 two supports, boundary control passed
B 1 windows 2187 sum S^2 / sum diagonal 1.0
B 8 windows 1090 sum S^2 / sum diagonal 0.940708
B 64 windows 102 sum S^2 / sum diagonal 1.03259
B 256 windows 23 sum S^2 / sum diagonal 0.70528
B 729 windows 7 sum S^2 / sum diagonal 1.28087
B 2187 windows 1 sum S^2 / sum diagonal 4.334686
signed control 0 24
6400 rational hinge checks passed
cyclic length 64 17671537.174 1025063297.307 ratio 58.006
```
