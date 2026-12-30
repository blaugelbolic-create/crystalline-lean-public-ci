# V032 — Overlapping mixed-neighbor proof of a candidate beyond V029

30 December 2026. **Proof status at this checkpoint:** the 24/24 conservative continuous regions have been certified and the rational sweep of their 68,646 retained leaves has passed. The original six continuous numerical adversary searches all returned positive margins. The remaining analytic proof task is the independent source insertion audit. The arithmetic implication has an independent Lean formalization; the analytic premises and the full zeta theorem are not yet formalized in that file.

## 1. What is combined

V031 retained only adjacent double sites, with an exact localizer lower bound. Now every distinct site is labeled 2 if it is exactly double and 1 otherwise. A label 1 may hide a higher multiplicity, but using weight 1 for it weakens all nonnegative geometric pair terms, hence is safe. Write \(d=N_d/N,\ q=n_2/N,\ s=N_s/N,\ B=\sum m^2/N\).

The exact count identities give \(2d-1\le s,\ q\ge3d-2s-1,\ B\ge2-s\). They use no separate recent second-moment bound. The original source has been independently audited: classInd 1 is exactly multiplicity two, classMu 1 is 2, the loc2 block has class 1, factor dimension 104 and multiplier 1. Its row factor is exactly the integer array divided by \(2^{32}\), because \(DL/Sloc=2^{-64}\).

For three consecutive distinct sites with labels \(l,c,r\) and gaps \(g,h\), let \(R_{w,p}(t)=w\|V_0(t)+V_{\mathrm{rest}}(t)Bp\|^2\), using the actual 69 group rows and shared real Hermitian coordinates \(p\). Define the uncounted ridge
\[
 J_\mu(\mathbf t,\mathbf w)=\inf_{p\in\mathbb R^{68}}\left(\sum_i R_{w_i,p}(t_i)+\mu\|p\|^2\right).
\]
Set \(\lambda=3\times10^{-6}\), split \(1/2\). The local counted-center contribution of the triple is
\[
 E_{lcr}(g,h) =
 2\,1_{c=2}J_{\lambda/2}((-g,h),(l/2,r/2))
 +2\,1_{l=2}J_{\lambda/4}((g,g+h),(c/2,r))
 +2\,1_{r=2}J_{\lambda/4}((-h,-g-h),(c/2,l)).
\]
Every center pays its first neighbors half via the symmetric term and half via a one-sided term, and its second neighbors once via the one-sided terms. The moment fee is \(\lambda/2+\lambda/4+\lambda/4=\lambda\) per center. Thus no neighbor or moment is double counted. Infima are taken independently only to obtain a lower bound for the actual shared values.

With \(K_\alpha(x)=\mathrm{sinc}^2(\pi\alpha x)\), for \(\alpha\in\{3/4,99/100\}\), define
\[
 P_{lcr,\alpha}=lcK_\alpha(g)+crK_\alpha(h)+2lrK_\alpha(g+h).
\]
The two adjacent edge terms appear twice when overlapping triples are summed, exactly matching ordered pair weights. The endpoint term appears once, with its factor two. Hence their sum is bounded by the full ordered off-diagonal pair energy. Under RH, with the original dyadic pair law and fixed \(\psi<1\), this is at most \(1/(\alpha\psi)+\alpha\psi/3-B+o(1)\). We eventually let \(\psi\uparrow1\). This only uses the short law at \(\alpha\psi<1\).

## 2. Continuous inequality whose certification is decisive

The rational target witness uses
\[
 a_1=0.0048,\quad a_2=0.01527,\quad
 \beta=0.004138,\quad (\gamma_{.75},\gamma_{.99})=(0.002837,0.000487),
\]
and antisymmetric potential \(P(1,2)=-0.003557,\ P(2,1)=0.003557,\ P(1,1)=P(2,2)=0\).
The proposed pointwise inequality is
\[
 E_{lcr}(g,h)+\frac{\beta}{2}(g+h)+\sum_\alpha\gamma_\alpha P_{lcr,\alpha}(g,h)
 \ge a_c+P(l,c)-P(c,r).
\]
For \(g\) or \(h\) at least 12, length alone establishes this. Reversal \(l\leftrightarrow r,\ g\leftrightarrow h\) leaves the inequality invariant, so there are six label patterns to check. The original proof workflow splits each into four rectangles covering [0,12]². The accelerated joint-Taylor option uses conservative \(a_1=0.00475,a_2=0.01522\), leaving all other coefficients unchanged; it combines first-derivative terms of the dual polynomials and the pair/length terms before estimating the remainder, so genuine cancellation is preserved. Stronger original rectangles remain valid for the conservative version.

The interval method uses the fixed factor rows, the original affine conjugate coordinates, exact rational Machin pi, outward-rounded Taylor bounds, and a dual inequality
\[
 2\left(\sum_i w_i\|b_i+M_i p\|^2+\mu\|p\|^2\right)
 \ge 4\sum_i w_i b_i^T y_i-2\sum_i w_i\|y_i\|^2
       -\frac{2}{\mu}\left\|\sum_i w_i M_i^Ty_i\right\|^2.
\]
Numerical solves only select dyadic affine witnesses \(y_i(g,h)\); accepted rectangles rely on rational intervals and exact integer factor row products. The interval core is inherited from V031. A rectangle proof with the conservative constants suffices to beat V029 even without the detector-projection refinement.

## 3. Exact global aggregation if the rectangles pass

One can sum the pointwise inequality over all successive triples. The potential telescopes, up to \(O(1)/N\) boundary terms. Half-gaps sum to at most the total unfolded length, bounded by \(N(1+o(1))\), since \(\psi\le1\). The full pair budgets were explained in §1. The all-zero coordinate moment fee is at most \(41\lambda+o(1)\), by the independent exact moment integration in V031 (also independently checked directly against the source analytic moment table in this work).

Consequently, retaining the nonnegative geometric contribution in the pinned Knausgård weighted certificate would give
\[
 d\ge d_0+a_1d+(a_2-a_1)q-\beta
       -\sum_\alpha \gamma_\alpha(1/\alpha+\alpha/3-B)-41\lambda
\]
for each limiting dyadic subsequence, where \(d_0=0.85763152378920\). Here the original height weight majorizes [1,2], its mass can be as close to one as needed, and fixed-parameter error bounds for the localizer apply before the endpoint limit. Class and scale were independently checked; the original argument discards the nonnegative geometric localizer, which is exactly the term now retained. No assumption of the target bound is used in the algebra.

Let \(a=a_2-a_1,\ A=a_1+3a,\ \Gamma=\sum\gamma_\alpha,\ K=\sum\gamma_\alpha(1/\alpha+\alpha/3-2)\). The three basic count inequalities imply
\[
 s\ge\frac{2(d_0-a-\beta-K-41\lambda)-(1-A)}{1-A+4a+2\Gamma}.
\]
The stronger pointwise witness would imply \(s\ge0.71619585\), the conservative one \(s\ge0.71611109\). Both exceed .71604 and .716089. The detector-projected budget of 31 would give respectively 0.71625512 and 0.71617036; it is **not required** for the target. All such numbers are conditional on passing the rectangle proof and auditing the insertion in the source certificate; these are not claimed as new Lean-formalized zeta theorems.

## 4. Independent detector reconstruction

The original packed raw covariance, detector Gram and mixed moment vectors were decoded independently. All 36 selected moment diagonals exactly agree with the prior independent rational integrations. The real detector Gram is positive definite by exact elimination. Projection onto the 25 detectors vanishing at multiple zeros removes 9.835746884669861... from the total budget 40.260416666650094..., leaving 30.42466978198023... . This is a genuine joint covariance relation, not inferred from correlations of the numerical zero samples. The real Hilbert-space projection is sufficient, using real parts of complex pairings; the trace reduction gives a bound for the real-coordinate norm even though imaginary cross moments have not been independently recovered. At fixed parameters close enough to the endpoint and with a sufficiently close height majorant, the budget is at most 31 asymptotically.

## 5. Campaign and adversarial controls

- [Mixed edge and triple search](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/actions/runs/52633418557): six successful jobs. Best grid net bounds .0001048355776 (edges) and .0002416907152 (two-neighbor, all-zero budget).
- [Detector projection](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/actions/runs/52633600314): rational arithmetic, all 36 diagonals identical.
- [Covariance-aware mixed triple searches](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/actions/runs/52634132352): 12 matrix shards and three aggregate jobs, best grid bound .0002877211135. Useful, but insufficient by itself.
- [Second-neighbor combination search](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/actions/runs/52633935599): four same-direction shards and an aggregate job; grid candidate reaches .00054311521998 with all-zero budget 41.
- [Continuous adversarial searches](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/actions/runs/52634447978): all six patterns, 55 starts each (330 total). Smallest numerical margin .0000632694457. Not a global proof.
- [Original continuous certificate](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/actions/runs/52634637069): 24 exact rectangle jobs.
- [Conservative joint-Taylor certificate](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/actions/runs/52635327850): twelve difficult rectangles.
- [Independent Lean algebra](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/actions/runs/52634970684): successful theorem checking; its analytic assumptions are explicit. [Conservative algebra and axiom check](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/actions/runs/52635369747).
- [Original class, multiplier, row factor scale and objective audit](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/actions/runs/52635037064).

This alternative route targets the simple-zero proportion, not the original sufficient V029 signed-prime H inequality. No claim has been made to prove H, GRH or RH. The main branch, public leaderboard and published manuscripts have not been changed.


## 6. Additional audit and running proof variants

The [complete assembly audit](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/actions/runs/52636165625) independently verifies that loc2_rest is empty. The 69 groups therefore exhaust the factor, eliminating a potentially fatal possibility of omitted rows canceling the claimed residual. The source definitions of classInd, classMu, locB and lVec confirm the class and scaling.

[Lean run 4](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/actions/runs/52635369747) kernel-checks both exact scalar target implications, including the conservative variant, and the previous scalar algebra. This is not a Lean check of the analytic pair law or the interval certificates. Further vector/no-double-counting lemmas are being checked separately.

The accelerated [outward-ULP proof](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/actions/runs/52635916299) covers the same difficult conservative rectangles with a vectorized implementation of the joint Taylor proof. It makes the IEEE assumptions explicit, performs integer row-dot products with overflow checks and outward rounding after every binary interval operation. The original trig enclosures remain rational. Prefer the exact rational proof job where available.

Coverage script research/v029_mixed_packing/coverage.py verifies the saved rectangular tilings by a rational sweep of vertical strips, rejects missing/overlapping intervals, and calculates both exact final constants independently of the optimizer. At the earlier checkpoint 15 of 24 regions had completed the stronger proof. The union now passes coverage (see below).

An independent one-dimensional fallback is being certified in research/v029_mixed_packing/edge_cert.py. It uses edge constants (0.000966, 0.002258, 0.00355), length cost .000903, short-law cost .000497 at alpha=.75 and moment cost lambda=1e-6. Because the middle edge coefficient is the arithmetic mean of the two outer ones, double-edge counts cancel exactly. If its three continuous certificates pass, the aggregate ordinary-math weakening is
\[
 d\ge d_0+0.000966d+0.002584q-0.000903-0.000497(1/(3/4)+(3/4)/3-B)-41\,10^{-6}.
\]
It would imply s≥0.7154704055 with all-zero budget (or 0.7154903534 with detector budget), independently of the two-dimensional result. Again this is conditional until all required proof certificates pass.

## 7. Complete conservative continuous proof

[Successful artifact-level rational coverage audit](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/actions/runs/52643473720): all 24 pattern/box regions, 68,646 leaves, no missing regions. Original stronger regions, accelerated ULP region 122,1, and all eight locally curvature-certified regions satisfy the common conservative constants. The final 212,0 local curvature certificate contained 12,442 leaves. The conditional V032 exact scalar result under the source transfer is 89714784537827/125280540000000 (budget 41), or 89722209537827/125280540000000 (budget 31). The independent additional pair-rank 3–10 inequalities (V033) raise these to 89712821862827/125276441400000 and 89720246862827/125276441400000 respectively; all six tail covers and exact arithmetic also passed in the same aggregation. See [V033 detailed report](V033.md). The common conservative pointwise inequality is fully certified. The original remaining analytical zeta source-transfer audit is not performed by the interval or Lean arithmetic checks, and must be completed before claiming the new theorem. No proof of RH/GRH or of the original V029 signed-prime H inequality is claimed.
