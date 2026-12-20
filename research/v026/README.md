# V026 · Reverse test from the signed prime statistic to the comparison

20 December 2026. Ordinary derivation. M is Oliver Tuma, consolidated v0.20, §10 and Appendix A §§8.1–8.3. See [V022](../v022/README.md), [V024 audit](../v024/AUDIT.md) and [V025](../v025/README.md). No new Lean or zero-count claim.

## 1. Which test must a transfer handle?

Use the weights, c, A, E, C and smooth real f of V022. For one scale U put $s=c/U$, $\ell=\log U$ and
$$
 W_U(u)=2\int_1^A\kappa(v) f(u-v\ell)^2\,dv,\qquad
 C_0=2\int_1^A\kappa(v)\,dv .
$$
Let R be the autocorrelation of the eight-bin step function with bin width one, extended by zero. Write $b_k=\sum_j a_j a_{j+k}$ for nonnegative k with zero extension. For $x\ge0$, R linearly interpolates the values $b_k$ at integer k. Set $d_j=b_{j-1}-2b_j+b_{j+1}$ for $1\le j\le8$. Then
$$
 R(x)=\sum_{j=1}^8 d_j(j-x)_+,\quad
 \sum j d_j=E,\qquad \sum j^2d_j=(\sum a_j)^2=0 .
$$
The last equality cancels the continuous leading pair integral. The signs of the d's must be retained. Use
$$
 P_U=2s\sum_{p<p'\text{ prime}}\frac{\log p\log p'}p
 W_U(\log p)R\left(\frac{p'-p}{sp}\right),\quad
 S_U=2s\int_0^\infty W_U(\log x)
 \sum_{h\ge1}\mathfrak S(h)R\left(\frac h{sx}\right)\frac{dx}{x}.
$$
Here $\mathfrak S$ is the usual prime-pair singular series, zero at odd shifts. The notation in the sum means both p and p' are prime. Define $Z_U=sc_f\ell CE$. For $U_i=r_i T$ and the ten integer weights $b_i^{\rm cover}$ of V022, the only signed discrepancy needed for that criterion is
$$
 \mathcal D_T=\sum_i\frac{b_i^{\rm cover}}{2980}
 \frac{P_{U_i}-S_{U_i}}{Z_{U_i}}.
$$

Under the hypotheses of M Appendix A §8.3 (including RH), the weighted V024 energy is
$$
 V=C_0/C+\mathcal D_T+o(1).
$$
Indeed, the signed variance is exactly the d-weighted sum of the single-box variances at widths js, by the multiplier identity of M §10. In the proof of Appendix A §8.3 the finite dilations change only implied constants. The overlap calculation also works directly for js larger than $\pi/U$ because it only uses fixed-width multiples, not a frequency lower bound. The diagonal is $Z_U+o(Z_U)$. The mixed smooth and continuous correction proportional to $\sum j^2d_j$ vanishes. The error replacing log spacings by $(p'-p)/p$ and freezing smooth factors is $O_f(s^3 U^A\ell^2)$ by the Lipschitz bound and integer counting. On a shell of size X a higher power has at most $O(sX+1)$ neighbours, with $O(\sqrt X\log X)$ higher powers, giving negligible total since $A<2$. The equivalent single-box proof in M uses $A<3/2$, also satisfied here.

For the reference term use [Goldston–Suriajaya (1.8)](https://arxiv.org/pdf/2007.14616), a theorem about the series only. For $H\ge1$ it yields
$$
 2\sum_{h\ge1}\mathfrak S(h)R(h/H)=-E\log H+O_a(1).
$$
The quadratic part cancels and the $\log j$ terms cost a bounded amount. At $H<1$ in the support of $W_U$ we have H bounded below by a fixed positive number. Integrating gives $S_U=-s E c_f\ell(C-C_0)+O_f(s)$, as claimed. This extends the manuscript's single-box calculation to its signed ten-scale test. It assumes no asymptotic formula for actual prime pairs.

The exact ratio is
$$
 C_0/C=\frac{1023180178864382743633}{160502155124148585225000}
 \frac{11235150858690400965750000000}{75107143140125325915849823}
 =0.953605869243122\ldots
$$
Thus the sufficient budgets for $\limsup\mathcal D_T$ are $4.2-C_0/C$ and $3-C_0/C$, respectively. These equal approximately 3.246394130756878 and 2.046394130756878. This is a signed excess, not the squared residual after the Ramanujan projection. The two subtractions cannot be added. No improvement of D is inferred. The V024 threshold 8/13 is equivalent to the first budget for typical discriminants, without needing any transfer uniform in all coefficient vectors.

## 2. Test the rank kernel against the spacing required by §1

Inside a fixed log shell $p\asymp T^\beta$, $1<\beta<A$, normalize the individual prime columns of the original ten-scale observation to unit norm, with their actual weights. Write G for their Gram matrix. At bounded $y=T|\log(p'/p)|/c$ the entry is
$$
 G_{pp'}=\frac1{2980E}\sum_i b_i^{\rm cover}R(r_i y)+o(1).
$$
Indeed the y-window overlap before lag integration is exactly $s_iR(r_i y)$. For clarity the integration variable of the original observation is distinct from the scaled separation y here. The remaining cross integral has factors $f(\log p-v\log U_i) f(\log p'-v\log U_i)$. A change of variable gives $(2\kappa(\beta)c_f+o(1))/\log U_i$ uniformly on the fixed shell. Dividing by the individual diagonals removes the prime amplitudes, and $\log U_i/\log T\to1$. Higher powers of these primes exceed the support. Separated log shells have exactly zero cross terms. At scaled separations 0,1,2,4 the limiting values are about 1, 0.38446, −0.21939, 0.06455. These evaluations are of the test kernel, not existence assertions for prime pairs at exact spacings.

Now consider using only the normalized finite Fourier kernel of V025, with an affine prime assignment $x_p=x_0+pD$ in the dual residue matrices, where D is fixed for the entire family at that scale. Assume the residue characteristics exceed the diameter of the prime set, as is the case for the large auxiliary primes in C/New/Data/AdmissibleData.lean 38–43 at comparable scales. For every unequal pair, $p-p'$ is a unit at every chosen place. The difference is therefore always a unit multiple of D. The kernel is constant on these differences by the invariance of the rank weight under multiplication by units (change the Fourier summation variable). The compressed Gram has the form $\alpha I+\gamma\mathbf1\mathbf1^*$ even if one takes nonnegative sums of such kernels with separate affine assignments and common normalization. This also covers any single nonlinear assignment whose unequal differences all belong to one left-right orbit. It does not cover prime-dependent amplitudes, cross terms between different assignments, or the complete theta image.

**Quantitative obstruction.** No fixed L can give $G\preceq L B$ on all column combinations for such a positive semidefinite B with unit diagonal. To see it, take the two intervals $[X,1.1X]$ and $[1.5X,1.6X]$, $X=T^\beta$. Divide each into $O(T)$ log cells of width at most $c/T$. The prime number theorem on the two full intervals and pigeonholing give a cell in each with at least $m\gg T^{\beta-1}/\log T$ primes. Take m in each, and a vector z with +1 on the first group and −1 on the second. Within a group the kernel is at least 0.37 for large T by the linear interpolation up to y=1. Between groups it vanishes. Thus
$$
 z^*Gz/\|z\|^2\ge0.37m,\qquad z^*Bz/\|z\|^2=\alpha\le 2m/(2m-1).
$$
The last bound uses positivity on the constant vector and normalized diagonal. The loss diverges for every fixed $\beta$ in the open interval. No prime number theorem in short intervals was used.

This rules out a uniform Gram domination by the affine rank kernel alone. The target in §1 concerns a specific arithmetic direction. The obstruction does **not** refute a bound only in that direction or an action of the other theta factors. In particular it would be incorrect to infer failure of the actual comparison from this test.

## 3. What remains at source level

The exact slot formula in [V025](../v025/README.md) contains $M_{ic}H^{-1}M_{ic}^*$ in addition to the rank weights. In [LineCoordinates 125–135](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/LineCoordinates.lean#L125-L135) the trace datum is indexed by a residue matrix. The [sparse theta estimate](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/SparseThetaSum.lean#L133-L154) chooses a linear combination using the kernel values themselves. It does not supply an affine assignment of rational primes. Nor does the proof here supply one. A positive transfer via this route needs either a source-derived spacing-sensitive contribution from the remaining factors or a bound specific to the signed arithmetic sum. Label symmetry alone estimates neither. The scale incompatibility identified in the V024 audit remains.

Run python3 research/v026/check.py from the branch. It reuses the V022 certificate, checks rational identities and performs finite controls. The finite cluster example uses the linearized spacing kernel. The asymptotic obstruction above is proved for the original normalized columns, independently of that example.
