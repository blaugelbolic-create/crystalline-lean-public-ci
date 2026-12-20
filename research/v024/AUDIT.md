# V024 audit · Does the determinant improve the variance bound?

20 December 2026. Research note, ordinary argument. M means Oliver Tuma, consolidated v0.20, §§9–10 and Appendix A §§9.3, 10.4. The extension below uses the compensated-cell estimates of M, not a new verification of every estimate in that appendix.

## Logical test

In [V024](../v024/README.md), for typical d, writing $q_d=\|R_d\|^2$ gives $q_d=1+o(1)$ and
$$
 h_d=(V-q_d)/(V+q_d),\qquad V=q_d(1+h_d)/(1-h_d).
$$
Thus the 8/13 target costs exactly 4.2 units. Even the approximate orthogonality used for the determinant is unnecessary for this ratio. The concentration statement supplies an independently calibrated difference direction, but gives no saving on the sum.

At the same observation scale the compact source imposes $10^{12}P.c\le\log\log B$, $100\log\log B\le\log X$, and $d\le P.c$ by [Data.scale](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/AdmissibleData.lean#L29-L31) and [c_ge](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/Magnitudes.lean#L21-L22). For $X=T^{O(1)}$ this excludes every V024 discriminant for large T. Taking a much larger auxiliary X would require a uniform return to the original observation window. M §9 already supplies polynomial-conductor common sign designs under its stated argument. The specific gain in V024 is the typical single d and its size, not removal of the scale problem.

## Adversarial extension to the signed ten-scale statistic

Here is a way to adapt the Appendix A §10.4 negative control. The original short-arc lower bound for a single box cannot be used verbatim for a signed sum. Instead test the response in each cell against its own oscillation.

Keep $l=\log N$, $T_0=N^{8/9}$, $H_0=N/T_0$, $K=\lfloor\sqrt N/l\rfloor$, the residue groups and independent cell frequencies of that construction. Put $s=1.63/T_0$. Choose a smooth probability density for $\tau/T_0$ supported in a sufficiently small fixed neighborhood of $\pi/1.63$ inside (1,2). For the eight bin coefficients of M §10,
$$
 m(\tau)=\sum_{j=0}^7 a_j\int_{js}^{(j+1)s} e^{i\tau u}\,du,\qquad
 |m(\pi/s)|=(153/5)s/\pi.
$$
This follows by alternating the nine jumps. Hence $|m|\gg s$ throughout the support. The density remains smooth and fixed, so the covariance decay used in M still holds.

Work first with uncentered cell coefficients $(\log p)\cos(\tau\log p)$ before the fixed factor 1/8. On a sufficiently narrow fixed block $[N,e^\eta N]$, choose a t interval of fixed positive length where $f(\log p-t)$ has constant sign and modulus bounded below throughout the block. Such an interval exists by continuity and $f\ne0$. For a cell I let $F_I(y,t)$ be its contribution to the signed observation of M with the $p^{-1/2}f(\log p-t)$ weight. Integrate over y in the log cell trimmed by 8s at each end. Except for primes within $O(H_0)$ of a cell boundary, the Fourier integral against $e^{-i\tau y}$ is the sum of
$$
 \tfrac12 m(\tau)(\log p)p^{-1/2} f(\log p-t)(1+e^{-2i\tau\log p}).
$$
After division by m the boundary error per cell is $O(H_0 l/\sqrt N)$ by integer counting. Multiply by the common sign of f and take real parts. The terms $1+\cos(2\tau\log p)$ are nonnegative. Their expectations are $1+o(1)$ uniformly by smooth averaging. Summed over cells the expected real part is $\gg\sqrt N$ by the prime number theorem, since $H_0 l/K=o(1)$. The variance is $O(Kl^2)$ by independence and the deterministic bound $O(Kl/\sqrt N)$ per cell. For simultaneity in t, use the fixed lower bound on $|f|$ inside the nonnegative sum, leaving a single random lower bound independent of t.

The subtracted cosine expectations are negligible by smooth averaging. For the residue-group means M equation (15) gives expected weighted squared norm $O(H_0 N Q_0/K)=o(N)$ with $Q_0=\operatorname{lcm}(1,\ldots,\lfloor10^{-12}l\rfloor)$. Cauchy–Schwarz bounds the sum of absolute Fourier errors after division by m by a constant times the square root of that weighted squared norm, using $\sum_{p\ \mathrm{in\ block}}(\log p)/p=O(1)$. This is $o(\sqrt N)$ with probability tending to one. The compensated columns therefore retain a summed Fourier response $\gg s\sqrt N$. The trimmed log cells are disjoint with total length bounded above. Cauchy–Schwarz gives integrated squared response $\gg s^2N$ for each such t. Other cells cannot enter the trimmed windows.

Since $\log N/\log T_0=9/8$ is interior to $(1,61/50)$, lag integration gives $\gg s^2N/l$. Multiplication of coefficients by $L l/\sqrt{H_0}$ for any fixed L gives energy $\gg L^2s l$ with constant independent of L. The relative perturbation of each prime weight tends uniformly to zero. This event intersects the original high-probability compensated-cell local bounds of M. No new rational-projection estimate is needed for this lower bound, and no assertion about every signed projection is made here.

Take $T=T_0/0.504$. The tested scale has weight $1929/2980$. The other nine squared perturbation energies are nonnegative. Choose the overall block sign so the **joint** weighted cross term with the true signal is nonnegative. Widely separated blocks ensure no earlier or later block occurs in these ten windows. Thus the increase of the normalized weighted statistic can exceed any fixed constant along a sequence, while retaining the compensated small-conductor linear estimates of M with constants depending on L. Higher prime powers are untouched. For large N the modified weights remain nonnegative.

The V024 diagonal changes by $o(1)$ since the relative perturbation is uniformly small and the powers of one prime have disjoint support at each scale. Its column operator bound is unchanged in order by the same pointwise argument. Hence the typical-d concentration proof still works for the modified weights, simultaneously with the original by intersection. In particular it cannot imply the numerical upper bound together with those linear estimates. This is a coefficient countermodel, not an Euler product, an actual automorphic lift or a counterexample to the desired prime theorem.

## Research consequence

Under M §10's additional projection hypotheses the signed Ramanujan contribution is 0.4304088038646829 of the diagonal reference. Averaging the ten individual decompositions gives a residual allowance of 3.7695911961353171 for D=4.2 and 2.5695911961353171 for D=3 (rounded from that displayed contribution). This is bookkeeping, not a saving. An actual transfer must constrain the signed off-diagonal prime-pair contribution or the residual with a uniform numerical constant and use information that excludes the perturbations. Identifying two determinants by dimension or controlling the difference direction cannot do that.
