# V029: shared-neighborhood audit of the 29 December 2026 distinct-zero certificate

**Research experiment.** This does not claim a new asymptotic lower bound, a Lean proof, empirical double zeros, or a priority claim.

We use the original public [Knausgård certificate](https://github.com/josusanmartin/riemann/blob/6c5798669c947e9f76fda4c888e5a3658e4a00c4/submissions/knausgard-rh-two-level-hats-distinct/proof/Solution.lean), whose reported distinct-zero bound is 0.85763152378920 under RH. The script downloads the pinned source, checks its three FNV packets, reconstructs the relevant exact integer coefficients independently, and checks rank over the prime 65521. Numerical comparisons are synthetic and use its actual dual factors. The main branch and existing V029 results are untouched.

## Mathematical relationship

The class-2 localizer on double zeros has 720 rows of 104 coefficients grouped into 69 monomials. The constant group uses all 40 interval widths j/40, whereas every nonconstant group uses only even j. The 20 odd-width coefficient rows are independent, as checked by exact modular rank; the nonconstant rows themselves have full column rank, so an arbitrary PSD subtraction confined to the constant block is impossible.

For a fixed central double zero, keep the *same* vector of monomial values u, with u_0=1, across every neighbor gap x. The existing dual localizer slack has, up to its controlled explicit-formula error, the form sum_j m_j ||V(x_j)u||². Thus the joint least-squares minimum over the same u is a valid lower bound, not a sum of independent per-gap minima. All numerical tests relax the true monomial relations to freely chosen complex values, making the diagnostic conservative.

After multiplication by 2 pi i x exp(pi i x), each row expression is a vector polynomial in z=exp(2 pi i x/40). Its odd coefficients are fixed and have rank 20, while the other groups only contribute even powers. If the expression vanished at M>=22 distinct noncentral phases, all odd evaluation columns would lie in the even span, which has dimension at most 21. Since the Vandermonde matrix of powers 0,...,40 has rank min(M,41), this is impossible.

Quantitative conditional statement: choose 22 distinct phases with 0<|x_j|<=L. Let V22 be their Vandermonde matrix with exponents 0,...,21; let A_odd be the 20x104 normalized odd coefficient block. Taking a unit left null vector of the even evaluation columns proves
```
sum_j ||V(x_j)u||² >= lambda_min(A_odd A_odd*) sigma_min(V22)² / (4 pi² L²).
```
The script computes an exact positive lower bound for lambda_min using the reciprocal trace of the rational inverse Gram. It also checks a separate finite-grid packing inequality from the V029 failure profile. A universal rational lower bound on sigma_min is (delta^21/(22*2^21)) for pairwise phase chord separation at least delta, by Lagrange interpolation. This can be very small; the useful problem is to exploit actual gap geometry, not assert a global numerical saving from it.

The code includes an explicit phase-degenerate counterexample (gaps 40 and 80), finite crowded/irregular/regular neighborhoods, and random four-neighbor tests. No distribution of real multiple zeros is inferred. To obtain an improved distinct fraction one must bound the averaged slack on actual zeros; only then would the existing dual proof imply a stronger result. This complements rather than replaces the signed V029 variance and the Langlands geometry transfer.

Related primary literature:
- [Xu, local multiplicity test and long mixed moments](https://arxiv.org/abs/2611.34546).
- [Knausgård, distinct zeros beyond 6/7](https://www.alphaxiv.org/abs/2611.riemann-zeta-distinct-zeros).
- [Knausgård, packing of consecutive zeros](https://arxiv.org/abs/2610.08965).
- [Current multiplicity second moment](https://www.riemannzeta.fun/submissions/batchelor-ig-227-second-moment-v1).
- [V029](../v029/README.md).

Run Python 3.12 with NumPy 2.2.6: `python research/v029_joint_neighborhood/check.py --out result.json`. The output is a research reproduction log. The separate branch CI fetches the original public commit and uploads the result.
