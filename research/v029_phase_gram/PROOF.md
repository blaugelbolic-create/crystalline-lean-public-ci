# V10: Phase-Gram lower bound for the joint loc2 residual

29 December 2026. Research note, ordinary mathematical proof, **not an improved certified simple-zero percentage**. The previous numerical campaigns are retained. The result below gives a positive quantitative lower bound on the relaxed geometric residual of the actual fixed coefficient block, using only the short pair law and a double-site density bound. It does not establish the V029 prime variance requirement or a new theorem in Lean.

## 1. Inputs and normalization

Use the normalized ordinates \(x=(\gamma-T)\log T/(2\pi)\), \(T<\gamma\le 2T\), distinct sites with integer multiplicities \(m_x\). Write \(N=\sum_x m_x\), \(M=T\log T/(2\pi)\), so \(N/M\to1\). Suppose along a sequence of heights at least \(dN+o(N)\) distinct sites have multiplicity two, with \(d=3539/25000=0.14156\). This is the necessary adverse-case density derived from the earlier scalar second-moment bound and a simple fraction at most 0.71604; the lemma itself requires only this density.

Assume RH and the short pair law for the dyadic interval (see [Baluyot et al., §3, (3.2)](https://arxiv.org/html/2501.14545v3)). With Fourier convention \(e^{-2\pi i \xi x}\) it gives, for fixed integrable \(g=O((1+|x|)^{-2})\) having continuous transform supported strictly inside \((-1,1)\),
\[
 N^{-1}\sum_{x,x'}m_xm_{x'} g(x-x') \longrightarrow \widehat g(0)+\int |\xi|\widehat g(\xi)\,d\xi .
\]
The usual weight \(4/(4+(\gamma-\gamma')^2)\) may be removed here: one fixed nonnegative short-band sinc-squared test bounded below near the origin gives \(\sum_b n_b^2=O(N)\) for counts in fixed small unfolded bins. Cauchy-Schwarz then bounds the pair count in every unit lag interval by \(O(N)\), uniformly in lag. The \(O(x^{-2})\) tails are uniformly \(O(1/R)\); on fixed lags the weight tends to 1. All kernels used below meet these hypotheses. For complex tests use the even part in the ordered-pair sum.

Fix \(\psi\in[0.99,1)\). From the pinned [Knausgård source](https://github.com/josusanmartin/riemann/blob/6c5798669c947e9f76fda4c888e5a3658e4a00c4/submissions/knausgard-rh-two-level-hats-distinct/proof/Solution.lean), the 720-by-104 real row factor \(F\) is scaled by \(2^{-32}\); 69 monomial groups share coefficients at each central zero; group zero is constant one, and all nonconstant group rows have even widths \(j/40\), \(j<40\). Let \(V_u(t)\) denote the row-vector sum of window transforms for group \(u\). The source definitions Mterm, Mfull, locForm and stepG give the geometric localizer
\[
 R_x=\inf_{c_0=1,c_u\in\mathbb C}
    \sum_{x'\ne x}m_{x'}\|\sum_{u=0}^{68}c_u V_u(\psi(x'-x))\|^2.
\]
Only neighbors from the same dyadic interval are needed. This is a relaxation of the full Mfull-minus-central form, not a minimization over the actual detector values independently for each gap.

## 2. Analytic replacement for the finite phase-separation test

Write \(z=\exp(2\pi i\psi t/40)\). Multiplication by \(2\pi i\psi t\) and a phase of modulus one transforms the common vector into a vector polynomial \(P_x(z)\), with \(P_x(1)=0\), degree at most 40, fixed odd coefficients, and possibly arbitrary even coefficients. Project onto the real orthogonal complement of all rows with widths in \(\{7,17,21,39,40\}\). These are five rows, verified independent modulo 65521. After projection the remaining exponents are
\[
 \mathcal A=\{0,1,\ldots,40\}\setminus\{7,17,21,39,40\}.
\]
The squared coefficient norm from the surviving **fixed odd coefficients alone** is the exact positive rational
\[
 E_*=\frac{39659845322854905817077190980895570771381929225123704197124840636004916643}{17703831215988251050529589850125322490520056833113594352557195851464150351872}
 \quad (>0.00224).
\]
The projection cannot increase the old residual, so a lower bound for it is valid for the old residual. There is no assumption about the magnitudes or distribution of the adjustable even coefficients.

Let \(L=2^{17}\) and \(h_L(t)=L^{-1}(\sin(\pi t/L)/(\pi t/L))^2\). Its transform is the tent \((1-L|\xi|)_+\). At a continuous origin \(y\in[0,M]\) let
\[
 S_k(y)=\sum_{x'}m_{x'}h_L(x'-y)e^{2\pi i k\psi(x'-y)/40},\quad
 G(y)_{ij}=S_{j-i}(y),\ i,j\in\mathcal A .
\]
This is a Hermitian PSD phase Gram matrix. Its mean diagonal tends to one: integrate \(h_L\) over the interval, treating endpoints within a fixed distance separately, then let that distance increase. The number of endpoints in any fixed unfolded boundary strip is \(o(N)\) by the usual zero counting bound in intervals of length 1.

Integrate \(|S_k|^2\) over the whole real line, use convolution and the short law, and bound the integral over \([0,M]\) by this full integral. For \(k=0\) the centered second moment on \([0,M]\) is at most \(1/(6L^2)+o(1)\). For positive \(k\le38\) it is at most
\[
 {2\over3L}{k\psi\over40}+o(1)\le {k\over60L}+o(1).
\]
The modulation support stays strictly inside \((-1,1)\); no long pair law is used. Hence the mean squared Frobenius distance from identity satisfies
\[
 \mathbb E_y\|G(y)-I\|_F^2\le
 V+o(1),\qquad V=\frac{36}{6L^2}+\frac{1436}{5L}=\frac{94109711}{42949672960}.
\]
Markov implies the bad-origin measure fraction for \(G(y)\not\succeq I/3\) is at most \(V/(2/3)^2+o(1)\).

The short law concerns all sites, not double sites. To transfer without assuming independence, let \(D(y)\) count double sites within distance 1 of \(y\). With the same unmodulated \(h_2\), we have \(D(y)\le (\pi^2/4)S_{0,2}(y)\) since \(h_2(t)\ge2/\pi^2\) for \(|t|\le1\) and each double site contributes weight two. Consequently \(\mathbb E D^2\le(\pi^4/16)(25/24)+o(1)<7+o(1)\), and \(\mathbb E D\ge2d+o(1)\). Cauchy-Schwarz, with no assumption that double sites have the same phase distribution as generic sites, gives
\[
 \mathbb E[D\,1_{\rm good}]\ge 2d-\sqrt{7V}/(2/3)+o(1)\ge 2d/3+o(1).
\]
The last inequality is the exact check \(7V\le ((4d/3)(2/3))^2\).
A double site is counted by origins of length at most 2, so at least \(dN/3+o(N)\) double sites admit a good origin within distance 1.

For such a central site \(x\), rewrite the polynomial at origin \(y\); translating the phases only multiplies individual coefficients by unit phases and preserves the coefficient norm. For \(t=x'-x,\ |y-x|\le1\),
\[
 4\pi^2\psi^2t^2 h_L(x'-y)
 \le 8L+8\pi^2/L<9L.
\]
Indeed \(t^2\le 2(x'-y)^2+2\), \(h_L\le1/L\) and \(u^2h_L(u)\le L/\pi^2\). The central term in polynomial energy is zero because \(P_x(1)=0\). Therefore the geometric projected residual, for **every** common coefficient choice, is at least \(E_* /(27L)\), by \(G(y)\succeq I/3\). Summing distinct double centers gives the theorem
\[
 \boxed{\liminf {1\over N}\sum_{x:m_x=2} R_x
 \ \ge {dE_*\over81L}
 = 2.986959708595357\ldots\times10^{-11}>0.}
\]
The liminf is along the stated adverse-density sequence; the proof actually yields a uniform asymptotic constant for fixed \(\psi\in[.99,1)\). The coefficient audit and the arithmetic are exact; the short pair law is an analytic input under RH, not inferred from a simulation. This argument also applies to abstract populations satisfying that law. It does not presume all geometric realizations are genuine zeta zeros.

## 3. What is / is not closed

- Closed: the geometric residual cannot be made asymptotically zero at positive density double centers merely by choosing common monomial values freely. Unlike the earlier Vandermonde statement, the short law itself provides a positive-density conditioning argument. It does not assume 22 separated phases at every center.
- The pinned source's Mfull/locForm definitions, Mfull_err and cor63_fixed interfaces have been located. An end-to-end strengthened certificate still requires inserting the geometric lower bound with the correct multiplicity and height-weight normalizations, controlling the original averaged localizer explicit-formula error, and retaining the limit in both parameters. No new Lean result is claimed.
- The number above is far below the required distinct-fraction increment \(0.0003884762108\). Even a favorable factor of two from counted-center normalization is nowhere near enough. This is a qualitative separation, not a quantitative breakthrough to the target.
- The earlier independent signed-prime V029 criterion and Langlands height/variance route remain open; the present result does not imply the needed signed surplus estimate. The scalar aggregate countermodel and the 19-job adverse campaign remain valid controls.

## 4. Reproduction and next reduction

[Initial exact coefficient audit](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/actions/runs/52628681751), [source interfaces](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/actions/runs/52628925704), [weighted-transfer source inspection](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/actions/runs/52629119808), [projection search](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/actions/runs/52629051088), [corrected spectral variance and exact five-row projection](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/actions/runs/52629178044). All five runs succeeded. The first projection search printed one-sided variance proxy C; the final run corrects it for both signs (factor 2) and provides the exact proof witness. The optimizer is not part of the proof.

The quantitative loss is now isolated: treating all phase Gram entries by a Frobenius bound and transferring to double centers via an unrestricted Cauchy-Schwarz step forces the huge smoothing length L. It is not useful to spend another large campaign merely optimizing L or the projection. The meaningful next step is a lower bound for the actual joint block using the local moment/detector constraints at *the same central zero*, or a rigorously certified short-range packing inequality with the actual factor rows. Compare the certificate's existing higher moments (Xu §6–7 and Knausgård) and the signed-prime route before deciding which can genuinely reach the required increment.
