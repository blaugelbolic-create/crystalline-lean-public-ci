# V027 · A numerical RH bound, a positivity obstruction and reduction to a shorter prime window

20 December 2026. Ordinary mathematical argument with an exact rational certificate. No new Lean claim, independent review, priority claim or improved zero record. M is O. Tuma, consolidated v0.20, §10 and Appendix A §§8.1–8.3. We use its definitions, explicit formula and zero-count criterion. See [V022](../v022/README.md), [V024](../v024/README.md), [V025](../v025/README.md) and [V026](../v026/README.md).

## Results and limitations

Under RH the signed variance ratio of V022 satisfies
$$
 \limsup R(T)\le 0.08493671644575/C <12.705541 .
$$
This holds for the weighted ten-scale mean V as well, since the ten scale factors are fixed. In particular V024 gives asymptotic upper bounds 3.176386 on the determinant and 0.854074 on its signed ratio for typical d. These fall short of the desired 1.05 and 8/13.

For the relaxed problem of using only positivity on the lag and Fourier sides and the known short-lag law, the best possible upper constant lies between 12.639695 and 12.705541. The lower endpoint is an obstruction for those inputs, not a lower bound for primes.

There is also a reduction with an additional input. A tent-weighted signed variance up to exponent 1.10 bounded by 0.097 in §4's units implies the original 4.2 target. A different, direct dyadic tent-energy bound 0.25 would imply more than 71.66022 percent simple under RH. Neither extra input is proved here.

## 1. One lag measure for two tests

Set $\ell=\log T$, $A=61/50$, $c=163/100$, $s=c/T$ and use M's eight bin coefficients, squared norm E, f, $c_f=\int f^2$, density g and autocorrelation $\kappa$. Write $C=2\int_1^A v\kappa(v)\,dv$ and $J=\kappa(0)+2\int_0^A v\kappa(v)\,dv$. Write
$$
 P(t;\tau)=\sum_n\Lambda(n)n^{-1/2-i\tau}f(\log n-t),\qquad
 \widehat\nu_t(\tau)=P(t;\tau)-\int e^{u/2}f(u-t)e^{-i\tau u}\,du.
$$
For $\rho$ the eight-bin step function on [0,8], use the angular-frequency transform and either of two probability measures on $\tau\ge0$:
$$
 d\omega_s=\frac{s|\widehat\rho(s\tau)|^2}{\pi E}d\tau,\qquad
 d\omega_b=\mathbf1_{[T,2T]}d\tau/T.
$$
The first is normalized by Plancherel and reality. Its density is $O(T^{-1}\min((\tau/T)^2,(\tau/T)^{-2}))$ because the coefficients sum to zero. Each density has total variation $O(1/T)$, including jumps. For the first, the derivative of the squared transform is integrable by the finite jump formula. Put
$$
 L_s(v)=\frac{\int|\widehat\nu_{v\ell}|^2d\omega_s}{c_f\ell},
 \qquad L_b(v)=\frac{\int|P(v\ell;\tau)|^2d\omega_b}{c_f\ell}.
$$
Then $2\int_1^A\kappa L_s=C R(T)$ exactly by Plancherel, and $2\int_1^A\kappa L_b=I_T/(c_f T\ell)$ as in M Theorem 8.1. No ten-scale cover loss applies to the second identity.

Under RH, with zeros repeated by multiplicity, let
$$
 U(t;\tau)=\sum_\gamma\widehat f(\gamma-\tau)e^{it(\gamma-\tau)},\qquad
 d\mu_T(v)=\frac{\int|U(v\ell;\tau)|^2d\omega}{c_f\ell}\,dv.
$$
The choice of sign of t in U is immaterial. The measure is even and positive. For every real even compactly supported continuous piecewise linear b with nonnegative Fourier transform,
$$
 \int b\,d\mu_T\ge0 .
$$
Indeed expand at each $\tau$. The two factors $\widehat f$ are nonnegative by M's convolution choice. The remaining Fourier value is nonnegative. Absolute convergence follows from rapid decay and the local zero count. This uses all zeros, without a sharp truncation.

### Short and long ranges

For either probability measure and any fixed bounded continuous b on [-1,1],
$$
 \int_{-1}^1 b\,d\mu_T=b(0)+\int_{-1}^1 |v|b(v)\,dv+o(1).
$$
On $1\le v\le A$ we can replace $\mu_T$ by $L_s(v)dv$ or $L_b(v)dv$ respectively with total error $o(1)$ in L1. Here are details to avoid assuming a uniform pair correlation formula.

* For $\tau\ge\sqrt T$ the explicit formula of M Appendix A §8.1 applies with main terms $f(t)\log(\tau/2\pi)-P(t;\tau)-P(-t;\tau)$. The gamma error is $O_f(1/\tau)$ and the polar error $O_{f,j}(T^{A/2}\tau^{-j})$ by integration by parts. The same latter bound holds for the centering term on the positive long range. Take j large. The proof uses only $|t|\le A\log T$, independent of the upper frequency endpoint. On the long range $P(-t;\tau)$ and $f(t)$ vanish. Squaring these replacements is legitimate even with the crude prime bound $O_f(T^{A/2}\log T)$ if one integrates the gamma error, or uses $U=O_f(\log(2+\tau))$ from the local zero count.
* Below $\sqrt T$ the signed probability is $O(T^{-3/2})$. The trivial squared prime and smooth bound $O_f(T^A\ell^2)$ is negligible since $A<3/2$. The U contribution is negligible by the same zero count. The band probability is zero here.
* On the short range the gamma square tends to the unit atom by changing variables $t=v\ell$ and using $\int\log^2(\tau/2\pi)d\omega=\ell^2+O(\ell)$, with the low part discarded. Prime-gamma and opposite-prime cross terms occur only for bounded t, with bounded prime sums, and give $o(1)$ after normalization.
* For $t\ge0$, integrating the Montgomery–Vaughan estimate from M against either density by parts gives diagonal $\sum_n\Lambda(n)^2 f(\log n-t)^2/n$ with error $O_f((1+t)e^t/T)$. The unweighted primitive of the error is bounded uniformly in the integration endpoint. Boundary terms at infinity vanish. The integrated error up to $\ell$ is $o(1)$ after division by $c_f\ell^2$. The prime number theorem gives diagonal $c_ft+o(t)$. This proves the short law. No explicit formula is used beyond $|v|=A$, even when a test extends further.

## 2. Upper certificate

The certificate supplies even piecewise linear b with nodes $v_j=j/N$, N=20, values given by the first integer array divided by $10^{10}$, interpolated to zero one grid step after its last entry and extended by zero. It verifies
$$
 \widehat b\ge0,\quad b(v)\le-\kappa(v)\ (v\ge1),\qquad
 B=b(0)+2\int_0^1 v b(v)\,dv=0.08493671644575 .
$$
The density g is increasing on $[0,A-1]$ as checked in V022, with $g(0)>0$. For $v\ge1$, $\kappa(v)$ is the convolution of g with itself at $A-v$ until the endpoint. Its second derivative there is $2g(0)g'(A-v)+(g'*g')(A-v)\ge0$, and continuation by zero is convex. Node inequalities therefore suffice, including the cell straddling A. In cycles per unit the Fourier transform of b is a nonnegative tent-transform factor times $b(0)+2\sum_{j>0}b(v_j)\cos(2\pi j\xi/N)$. Chebyshev recursion and exact Bernstein subdivision certify the polynomial on the full cosine interval. Both linear hat integration and cellwise Simpson integration give B.

Consequently $2\int_1^A\kappa L\le B+o(1)$ by positivity and §1. This is the upper bound stated at the start. In particular **do not** replace v by $v-1$ on the short range while dropping the integral of b there. That would give a spurious lower cost. An exploratory value 6.568386 obtained using that incorrect subtraction has been discarded.

## 3. How much more can positivity alone do?

The relaxed class consists of nonnegative even tempered lag measures with nonnegative Fourier transform and restriction $\delta_0+|v|dv$ on [-1,1]. We can additionally demand Fourier atom at zero at least one. The objective is $2\int_{(1,A]}\kappa\,d\mu/C$. The upper proof applies to this class (or use smoothing before pairing). The following periodic measure is a feasible adversarial example.

Set $h=1.00001/24$, $P=576h$. Within one period use atoms $a_j$ at $jh$ and a piecewise linear density with values $d_j$ at these nodes. The second integer array in check.py gives the two lists for indices 0 through 288 after scaling, with exact overrides $d_j=jh$ up to 24 and a small increment at 25. Reflect to make them even, counting the two endpoints only once. The first nonzero atom after zero is at 1.00001. The required short law is exact.

In cycles per unit the Fourier mass at $k/P$ is
$$
 P^{-1}\bigl(A_k+h\,\mathrm{sinc}^2(\pi k/576)D_k\bigr),
$$
where sinc means $\sin x/x$ and the capital letters are the unnormalized cosine transforms of the lists. For each residue use its representative j of least absolute value. The squared sinc is at most that at j. The certificate checks $A_j>0$ and $A_j+h\min(D_j,0)\mathrm{sinc}^2(\pi j/576)>0$ for nonzero representatives and the full zero coefficient at least one. Nonzero multiples of 576 have vanishing sinc. Machin bounds and Taylor remainders give outward rational enclosures. Hence all frequencies pass, including the infinite tail.

Counting only the atom at $24h$, the density on $[1,24h]$ and a linear descent from $24h$ to zero at $25h$ gives objective greater than 12.639695. The relative gap to the certified upper endpoint is below 0.53 percent. The measure is **not** claimed to be a limit of actual zeros. The conclusion excludes only deductions from the listed relaxed conditions, not estimates using additional arithmetic or higher moments.

## 4. Reduction to a shorter interval

For $v\ge1$ put $t_\delta(v)=(1-(v-1)/\delta)_+$ and $H_\delta(L)=\int_1^{1+\delta}t_\delta L$. This is a **one-sided** integral with no factor two. The last three integer lists give new even tests with $\widehat b\ge0$ and $b(v)+\kappa(v)\le p t_\delta(v)$ on $v\ge1$. Their last integer is p in units of $10^{-10}$. The break of the tent is a grid node, so the same convexity check works. Thus
$$
 2\int_1^A\kappa L\le B_\delta+2pH_\delta(L)+o(1).
$$

| $\delta$ | $B_\delta$ rounded | $2p$ | Sufficient signed H for D=4.2 | Sufficient band H for 71.6036581 percent |
|---|---:|---:|---:|---:|
| 0.10 | 0.020404313484 | 0.0782812356 | 0.097 | 0.25 |
| 0.12 | 0.012970719112 | 0.0863459858 | 0.174 | 0.31 |
| 0.15 | 0.005249543527 | 0.0948392206 | 0.240 | 0.36 |

Each entry is a separate sufficient limsup hypothesis, not a simultaneous requirement. For the signed test the ten-scale weighted average of H also suffices by linearity. For example $H_{0.10}(L_s)\le0.097+o(1)$ gives $D<4.1882$. For the band test apply M Theorem 8.1 directly, with lower proportion $2-J+C-B_\delta-2p\limsup H_\delta(L_b)$. At width 0.10 the bounds 0.25 and 0.109 would give respectively more than 71.66022 and 72.761951 percent. The latter is not derived by substituting the band constant for the signed one.

### What the arithmetic transfer now has to bound

For the width 0.10 signed test the deterministic diagonal contribution is $\int_1^{1.1}v t_{0.10}(v)dv=0.05+0.01/6$. The singular-series reference is 0.05. These follow from [V026](../v026/README.md) with $2\kappa$ replaced by $t_{0.10}$ and normalization $sc_f\ell E$. Thus the allowed signed pair discrepancy is **0.047** in this normalization. This subtraction is not an estimate of the actual discrepancy. On the compact support of f, primes occur only up to $O_f(T^{1.10})$ and the box overlaps have additive shifts $O_f(T^{0.10})$, in place of exponent 0.22. The signed test does not require the arithmetic approximation of the rest of the window.

In the concentration argument of V024 this shorter observation permits a typical prime discriminant in $[T^{1.20+\epsilon},2T^{1.20+\epsilon}]$ for any fixed positive epsilon. Indeed the column norm bound remains $O(\log^2 T/T)$ and the pair support is $O(T^{2.20})$ in the quadratic large sieve. The diagonal must be renormalized as above. This still conflicts with the original same-scale small-d restriction. Likewise the affine rank obstruction of V026 persists on shells $1<\beta<1.10$. The particular perturbation at $\beta=9/8$ in the V024 audit lies outside the new window at its reference height. That fact alone does not exclude other coefficient perturbations. No claim is made that the V025 joint theta matrix implements this new tent or provides the missing bound.

### Reproduction and literature

Run python3 research/v027/check.py in the branch. Python 3.11+ standard library only. It imports the V022 certificate for the exact original density and numerical cover. Exploratory linear programs used tent coefficients with sampled cosine constraints, and a periodic atomic-plus-linear measure with sampled Fourier constraints. The stored certificates need no optimizer. The program checks finite inequalities, not RH, the explicit formula, convergence limits or the additional H hypotheses.

Related work includes [Carneiro, Chandee, Chirre and Milinovich](https://arxiv.org/abs/2108.09258) on bounded pair-correlation averages and Selberg integrals, [Fourier optimization and Montgomery's pair correlation conjecture](https://arxiv.org/abs/2310.01913) for long intervals and [Goldston–Suriajaya (1.8)](https://arxiv.org/pdf/2007.14616) for the singular-series mean. The constants above concern M's specific taper and normalizations.
