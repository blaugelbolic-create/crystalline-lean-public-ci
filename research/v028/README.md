# V028 · Direct multiplicity tests with a prescribed long-lag allowance

20 December 2026. Ordinary derivation under RH, using M (Tuma v0.20, Appendix A §8.1 and §10), [the V022 cover](../v022/README.md) and [the V027 normalization](../v027/README.md). No zero proportion below is claimed from RH alone. No new Lean verification.

## Change in argument

V027 first bounded the original long-window energy and then applied a fixed multiplicity test. Instead optimize the test used to count multiplicities itself, permitting a specified positive part beyond lag one. This is a linear programming argument of the general type used by [Chirre, Gonçalves and de Laat](https://arxiv.org/abs/1810.08843). An essential change from V027 is the **normalization by total integral**. The test can have negative values in lag space. Its Fourier transform must be nonnegative.

Write $L=\log(0.027T)$, $I=[T/20,T]$, $Y=19T/20$. With M's real even test f and $c_f=\int f^2$, put
$$
 U(t;\tau)=\sum_\gamma \widehat f(\gamma-\tau)e^{it(\gamma-\tau)},\qquad
 d\mu(v)=\frac{\int_I |U(vL;\tau)|^2\,d\tau}{c_f Y L}\,dv.
$$
Zeros are repeated according to multiplicity. For an even continuous piecewise linear compact test b with nonnegative Fourier transform and integral one, set
$$
 B=b(0)+2\int_0^1 v b(v)\,dv .
$$
Let q be either the tent $(1-(v-1)/\delta)_+$ on $v\ge1$ or the original $\kappa$ there. Suppose $b(v)\le p q(v)$ on this half-line with $p\ge0$. Use the signed energy $L_s$ of V027 at its own scale U and define
$$
 H_q(U)=\int_1^\infty q(v)L_s(v;U)\,dv,\qquad
 H=\limsup_{T\to\infty}\sum_i (b_i^{\rm cover}/2980) H_q(r_iT).
$$
For the original taper $H=C D/2$ where D denotes the limsup of the V022 weighted variance ratio. The tent is one-sided and has no factor two. Then
$$
 \liminf N_s(T)/N(T)\ \ge\ 2-B-2p K H,\qquad K=775009172011/536750000000 .
$$

## Proof and scope

1. After expansion of the nonnegative zero weights $\widehat f$, each term is multiplied by a nonnegative Fourier value of b. Equal ordinates have multiplier one. Their contribution counts $m_\gamma^2$, including the ordinary diagonal. Integrating across I and removing strips of width $\sqrt T$ costs $o(T\log T)$ in the ordinary count. On the interior each equal-ordinate term integrates to $(1-o(1))2\pi c_f$ uniformly. The inequality $m^2\ge 2m-\mathbf1_{m=1}$ gives the required band bound from an upper bound on $\int b\,d\mu$. The uniform factor can be divided out, so no a priori squared-multiplicity bound is needed.
2. On $|v|\le1$ the integral is $B+o(1)$ by the short-lag proof in V027. Replacing the dyadic band by I and $\log T$ by L leaves $\log\tau=L+O(1)$ and $e^L\le T$ in the Montgomery–Vaughan error. Outside, discard all nonpositive contributions and majorize by $2p\int_1^\infty q\,d\mu$. For clarity this means integrating the pointwise inequality $b\le pq$ against a positive measure. On the support of q the explicit formula replaces U by the centered prime transform up to reflection and negligible squared-integral error, as in V027. The short extra strip $L\le t\le\log T$ contributes $o(1)$ by the same prime mean value bound, since $e^t\le T$ and its width is constant.
3. For $t\ge\log T$ the weight $q(t/L)$ is at most $q(t/\log(r_iT))$ for every i by monotonicity. The V022 frequency certificate gives the pointwise domination on I
$$
 \frac{1}{Y}\le K\sum_i \frac{b_i^{\rm cover}}{2980}
       \frac{w(\tau/(r_iT))}{\pi c E r_i T}.
$$
The densities on the right are precisely the V027 signed probabilities by the jump formula. Multiply by the squared centered transform and integrate. Changing lag variables and normalization costs $(\log(r_iT)/L)^2=1+o(1)$ uniformly. Thus the positive-lag term is bounded in limsup by KH for finite H. This argument includes the upper endpoint of each tent without requiring an error estimate past that endpoint.
4. Sum the disjoint bands ending at $T/20^j$, using the eventual bound down to a fixed threshold. This proves a cumulative claim only.

## Certified consequences

Each row is a separate sufficient hypothesis. A uniform limsup at individual scales suffices as well.

| Signed input | Assumed upper limit | Strict lower percentage simple |
|---|---:|---:|
| Original D | 3 | 73.078 |
| Original D | 4.2 | 71.882 |
| Original D | 4.4 | 71.682 |
| Tent width 1/10 | 0.097 | 73.044 |
| Tent width 1/10 | 0.120 | 72.773 |
| Tent width 1/10 | 0.215 | 71.674 |
| Tent width 3/40 | 0.097 | 71.870 |
| Tent width 3/40 | 0.120 | 71.653 |
| Tent width 1/15 | 0.075 | 71.639 |

One benefit of the narrower tent is that the prime-pair shifts in V026 are now at most $O_f(T^{1/15})$ at width 1/15. The corresponding singular-series reference in the one-sided normalization is 1/30. The admissible excess at 0.075 is therefore 1/24. This is a sufficient condition for the zero-count conclusion directly. It does not imply D at most 4.2. The different widths do not have interchangeable budgets. No argument here supplies those bounds from the comparison map.

## Verification

Run python3 research/v028/check.py from the branch. Each list gives the integer samples of an even linear interpolant at j/n from zero to 3, then the integer allowance coefficient. The next node beyond 3 is zero, with zero continuation. The script divides both by the exact interpolant mass. It checks all frequencies by the cosine polynomial Bernstein method of V027, the short cost by two integrations, and the tent constraints at every node. In the original-taper case it checks the polynomial difference on every cell by Bernstein subdivision, since node dominance alone would be insufficient for convex kappa. The numerical search used a sampled linear program. The certificate uses rational arithmetic without the optimizer. Earlier countermodels are retained. The test is not a proof of the required prime correlation inequality.
