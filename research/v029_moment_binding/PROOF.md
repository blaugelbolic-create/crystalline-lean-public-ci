# V031 — Shared monomials, exact moment budget and continuous packing

29 December 2026. **A computer-assisted analytic lower bound for the actual geometric localizer**, not a proof of V029's original signed-prime inequality and not yet a new certified zero percentage.

## 1. What the previous relaxation missed

In the pinned Knausgård artifact, all 69 groups of the 720×104 loc2 block use the same normalized factor values, not independent coefficients. Source sections WPF (monoK, locP, kd, factor16, fcl) and Programme (fEval, fEval_conj, xLoc_eval) identify:
* one constant;
* \(z_i,\bar z_i\), \(0\le i<26\);
* \(z_i\bar z_j,\ 8\le i,j\le11\).
The base-257 keys have been decoded independently. These are 26 actual complex variables, with a Hermitian rank-one 4×4 block \(Q=zz^*\) for the corresponding four entries. In particular \(\left(\begin{smallmatrix}1&z^*\\z&Q\end{smallmatrix}\right)\succeq0\). The previous arbitrary complex relaxation discarded both conjugacy and products.

Let \(p\in\mathbb R^{68}\) contain the real and imaginary parts of the 26 linear variables, the four real diagonal entries of \(Q\), and the real and imaginary parts of its six upper off-diagonal entries. The fixed complex linear map \(B\) reconstructs all nonconstant group values from \(p\); the constant column is separate. Relaxing to any real \(p\) retains conjugacy/Hermitian symmetry but not the nonlinear product constraints. A semidefinite relaxation also retains the displayed PSD relation.

## 2. Finite adversarial controls

All 40 original, eight restored ten-constraint and eight restored fourteen-constraint periodic adversaries were reevaluated, without changing positions or treating them as actual multiple zeros. There are 56 profiles and 1,344 double-centered neighborhoods, with PSD solver diagnostics on the 192 fourteen-constraint centers. All four shards passed.

| Frozen profiles | Lowest original complex relaxation | Lowest Hermitian relaxation | Lowest numerical PSD objective |
|---|---:|---:|---:|
| 40 original ten-bin fits | .0022168585257 | .0040317543581 | not measured |
| 8 restored ten-bin fits | .0011969794192 | .0024370092635 | not measured |
| 8 restored bin-and-tent fits | .0017010487545 | .0033284285773 | .0034970711290 |

These are full counted-center averages. The last column is a numerical optimizer objective, not an exact dual lower bound. No claim that these finite constraints exhaust actual zero geometry.

## 3. Exact shared moment budget

It is essential to use the **normalized** factors of the source, not raw prime letters. Its first eight factors are the affine dyadic transformation Rd of the eight J/A letters; the next factors are hats scaled by sd. The original pairing is a diagonal degree integral minus adjacent-degree cross integrals (pairT1, pairT2, pairTerm). For the first eight factors the kernels depend on the sum of the simplex coordinates, with support sum at most 1/2. Integration of monomials gives, for degree \(r\ge1\),
\[
 {1\over r!(2r-1)!}\int_0^{1/2}s^{2r-1}f_r(s)^2\,ds.
\]
The cross integrals reduce to a two-dimensional simplex via the sum of the first \(r\) variables and the last variable; degree zero is treated separately. For hats the inner product is \(I_{ij}=\int_0^1 u h_i(u)h_j(u)\,du\). The product of two single-prime letters has a symmetrized degree-two kernel, giving squared moment \(I_{ii} I_{jj}+I_{ij}^2\). These identities follow directly from the pairing and kernel product, not from assumptions of statistical independence.

Since \(|z_i\bar z_j|^2=|z_i z_j|^2\), the exact endpoint total moment of the real coordinates is
\[
 C=\sum_{i=0}^{25}{\mathbb E}|z_i|^2+
   \sum_{8\le i\le j\le11}{\mathbb E}|z_i z_j|^2
 =\frac{1467305171575056538175451853358746123164693785261247177430870296191431}{36445354843793899449291700254297567825203563898993741504635207680000}
 =40.260416666650094\ldots<41.
\]
All linear moments are near one, as expected from the normalization. The product moments are near 2 on the diagonal, near 1 for separated hats and greater than 1 for overlapping adjacent hats. The exact integration is independent of the numerical optimizer. For fixed \(\psi<1\) sufficiently close to one, continuity of the integrals and the original smoothed word-moment identities imply an all-counted-zero dyadic budget at most \(41+o(1)\). More precisely, apply a fixed height-weight majorant of the dyadic interval with mass as close to one as needed, and take \(T\to\infty\) before the endpoint \(\psi\uparrow1\). This uses RH and the original analytic moment theorems; no new model of the prime values is posited.

The original detector gram gives a further possible sharpening. Let \(Z\) collect the 26 linear and ten holomorphic product monomials, \(D=\mathbb E FF^*\) for the detector family vanishing at every multiple zero, \(L=\mathbb E FZ^*\), \(G=\mathbb E ZZ^*\). The simple-class joint Gram or least-squares inequality yields
\[
 {\mathbb E}_{\rm multiple}ZZ^*\preceq G-L^*D^{-1}L .
\]
This is the actual source's Mtap construction, used here to reduce the fee for restoring geometry rather than independently scoring each feature. No numerical credit has been taken for it in the new bound.

## 4. A proved interval inequality with the actual factor rows

For a single neighbor at unfolded distance \(t\), let \(b(t)\) be the constant-group vector and \(M(t)\) the real matrix of the Hermitian coordinates, by stacking real and imaginary parts of the window transforms and using the direct factor rows. The harmless common Fourier phase has magnitude one. Neighbor weight 2 corresponds to another double site.

Set \(\lambda=10^{-7}\), \(a=3/100000\), \(b_0=9/5000000\). For all \(t\ge0\), the following interval-certified inequality holds:
\[
 2\|b(t)+M(t)p\|^2+\frac{\lambda}{2}\|p\|^2\ \ge\ a-b_0 t \qquad(p\in\mathbb R^{68}).
\]
Proof: for any real dual vector \(y\),
\[
 2\|b+Mp\|^2+\frac{\lambda}{2}\|p\|^2
 \ge 4b^Ty-2\|y\|^2-\frac{8}{\lambda}\|M^Ty\|^2 .
\]
Complete the square in \(p\). The program chooses rational dyadic \(y\) from a numerical ridge solve (the solver result is **not** trusted). It encloses the scalar \(b^Ty\) and vector \(M^Ty\) and their first derivatives at each rational interval midpoint by outward-rounded 65-bit fixed-point arithmetic. The exact row dots are integer operations with an explicit 64-bit overflow bound. Pi is enclosed by rational Machin alternating series; sin/cos by Taylor enclosures with rigorous remainder. For window width \(w=j/40\), \(v_w(t)=\int_0^w e^{2\pi iut}\,du\) and \(|v_w''(t)|\le 4\pi^2 w^3/3<14w^3\). Those derivative bounds extend the exact midpoint enclosure to the full interval. All comparisons are rational. The eight successful proof shards cover \([0,50/3]\) by 1,609 contiguous accepted intervals, max subdivision depth 10; for \(t\ge50/3\) the right-hand side is nonpositive. Negative gaps follow by conjugation of the coordinate vector, preserving its norm.

## 5. New analytic lower bound

Let \(D\) denote the distinct double sites in \((T,2T]\), ordered by ordinate. Along the adverse subsequence suppose \(\#D/N\ge3539/25000+o(1)\), as in V10. Retain the two adjacent **double** neighbors of each double site, with only one at the ends. Apply the interval inequality to each directed incidence using the **same actual** \(p\) of the center; only \(\lambda\|p\|^2\) is spent at that center. Each undirected consecutive-double gap is represented twice and central multiplicity is two. The sum of the gaps is at most \(\psi T\log T/(2\pi)\le N(1+o(1))\). Discarding all other nonnegative geometric terms,
\[
 \liminf \frac1N\sum_{x\in D}2 R_x^{\rm actual}
 \ge 4ad-4b_0-41\lambda
 =\boxed{\frac{7109}{1250000000}=0.0000056872}.
\]
Here \(R_x^{\rm actual}\) is the geometric residual with the actual factor values, not the unconstrained infimum of V10; the counted-center normalization is explicit. In the corresponding distinct-center normalization the lower bound is \(0.0000028436\), about 95,200 times the earlier phase-Gram lower bound. This is a genuine interval-certified inequality plus analytic counting and moment integration, independent of the numerical adversaries. No long correlation law, GUE, or conjectured zero-spacing distribution has been assumed in this step.

The stronger endpoint remains much smaller than the required distinct-fraction increment \(0.0003884762108\); even perfect transfer of the present counted-center bound would still leave a factor of about 68.3. Adjacent double sites alone leave a great deal of information unused. The correct next strengthening should retain mixed simple/double neighborhoods with the actual class-specific moment budget, not repeatedly optimize this one affine line.

## 6. Reproduction and limits

- [Pinned source](https://github.com/josusanmartin/riemann/blob/6c5798669c947e9f76fda4c888e5a3658e4a00c4/submissions/knausgard-rh-two-level-hats-distinct/proof/Solution.lean).
- [Hermitian/PSD individual diagnostics](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/actions/runs/52630317729).
- [Four frozen-profile shards](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/actions/runs/52630675972).
- [Exact normalized moment integration](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/actions/runs/52631446342).
- [Ridge campaign net of exact moment budget](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/actions/runs/52631497156). At the single preselected lambda \(10^{-6}\), the smallest of the eight full14 net diagnostics is .0035607050129095544. This is not a universal lower bound.
- [Grid search for the packing line](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/actions/runs/52631617391); unlike the grid search, the next run proves the continuous statement.
- [Eight exact interval proof shards](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/actions/runs/52631951270).

No change to the main branch. The final insertion into the original weighted distinct-zero certificate still deserves a separate exact audit of loc_smooth_mixed, class flags, the fixed height majorant and parameter order; the geometric lower bound is not presented as a verified new simple-zero percentage. The V029 signed-prime criterion and Langlands auxiliary height route remain open.


## 7. Replay and ordinary-mathematics certificate insertion (additional audit)

[All 1,609 rational witnesses saved and replayed without the numerical solver](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/actions/runs/52632234003). Every shard checks exact endpoint adjacency and every stored dual bound; the first/last endpoints of the eight shards are 0 and 50/3.

The original source's HeightWeight.h_ge_one, Dsc and cw have now been read directly: \(h\ge1\) on [1,2], \(Dsc(T)=T\log T/(2\pi)\), \(cw=m_\rho h(\gamma/T)\). Thus no extra factor of two enters the counted-center average. The last part of loc_smooth_mixed controls the total negative archimedean/polar error by \(c_0+G_1+c_4T=o(Dsc(T))\) for each fixed admissible height weight and \(\psi<1\). Its pointwise argument writes the local matrix as the full PSD geometric sum minus this error. For the class with multiplicity exactly two, one can retain the loc2 geometric contribution of the dyadic centers instead of discarding it; all other class-local geometric terms remain nonnegative. The very same error majorants still apply, because only a nonnegative PSD term was retained. In particular source D.G2 for that class has weighted normalized liminf at least the dyadic geometric lower bound along the adverse sequence. This is an ordinary-mathematics insertion proposed on the basis of the source proof, **not an executed modified Lean theorem**. Independent review of the factor assembly and this insertion remains desirable.

A variant avoids the separate Batchelor second-moment theorem altogether. Let \(s=N_s/N\), \(D=N_d/N\) and \(x_m=m n_m/N\). Then \(s=2D-1+\sum_{m\ge3}(1-2/m)x_m\). Since \(1-2/m\ge1/3\) for \(m\ge3\), the distinct double-site fraction is at least \(3D-2s-1\). Using only the pinned existing bound \(D\ge0.8576315-o(1)\) on dyadic intervals, along any sequence with \(s\le0.71604+o(1)\) one obtains at least \(d=0.1408\) distinct double sites per counted zero. The same certified packing line then gives
\[
 4(0.1408)a-4b_0-41\lambda=0.000005596>0.
\]
Use the original height majorant with mass arbitrarily close to one, and choose \(\theta<1/2,\psi<1\) sufficiently close to their endpoints so that the mean-square budget is below 41. For fixed choices the insertion adds this lower bound to the original averaged distinct objective up to \(o(1)\); the majorant error can be taken arbitrarily small as in cor63_fixed. Taking the endpoint only after the fixed-parameter asymptotic yields the **candidate strengthened simple-zero bound under RH**
\[
 s\ \ge 2(0.85763152378920+0.000005596)-1
 =0.71527423957840
\]
along the adverse subsequence; if \(s>0.71604\), this weaker candidate is automatic. This makes the strengthened bound available on dyadic intervals subject to the original certified analytic identities and the ordinary-mathematics insertion just described; cumulative follows by dyadic summation if the dyadic statement is accepted. This remains a candidate for independent audit / Lean integration, not the V029 target of \(0.71604\) and not a leaderboard submission. The \(5.596\times10^{-6}\) increment, rather than the larger \(5.6872\times10^{-6}\) from section 5, uses fewer external inputs.

[Original smoothed error inequalities](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/actions/runs/52632278904) and [height weight normalization source audit](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/actions/runs/52632482846).
