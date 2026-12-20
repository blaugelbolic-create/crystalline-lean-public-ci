# V029 · Reverse optimization at width 1/15

20 December 2026. Ordinary mathematical deductions using the explicit formula under RH as in M (Tuma v0.20, Appendix A §8.1), [V027](../v027/README.md) and [V028](../v028/README.md). The numeric certificate is exact. The arithmetic premise is open.

## Target and change of objective

Let q(v) be the one-sided tent $(1-15(v-1))_+$ on $v\ge1$. Let H be the V028 ten-scale signed limsup for q, K the V022 frequency cover cost, and Y the one-sided tent integral against the V028 height-band lag measure on $[T/20,T]$, with lag scaling $\log(0.027T)$. The cover gives $\limsup Y\le KH$. They are different statistics.

For each even test b put $M=\int b$ and $B=b(0)+2\int_0^1 v b(v)\,dv$. For positive Fourier transform (nonnegative suffices), $b\le q$ on the long side and $M>0$, V028 gives a cumulative lower fraction
$$
 2-\frac{B+2\limsup Y}{M}\ \ge\ 2-\frac{B+2KH}{M}.
$$
For the target 0.71604 maximize $(1.28396M-B)/2$ directly, with tent coefficient fixed at one. Thus the optimizer searches for tolerable error before making a choice of H. The first integer vector of check.py certifies a band allowance greater than 0.11541. With the signed statistic the sufficient condition
$$
 H-1/30\le 23/500
$$
gives a strict lower fraction above 0.716089. The previous sufficient allowance 1/24 is smaller by the factor $125/138$. At the previous input $H\le0.075$ the present lower fraction exceeds 0.716449. The subtraction 1/30 is the integrated singular-series reference in the V026 calculation with this tent, not a prime-pair theorem. All averages are over the full signed sum, with no absolute values inserted termwise. None of these requirements is asserted to be necessary for the actual zeros.

## Two independent checks on what the short law can imply

The second vector has $b\le-q$ on the long side. Positivity gives $0\le B-2Y+o(1)$ and the same inequality for the signed probability of V027. Hence under RH both limsups are bounded by 0.845473, with no extra correlation hypothesis. This bound alone is insufficient. The V027 periodic measure already puts more than 0.82 in this tent through its first positive atom alone.

A more targeted obstruction tests the price of an inference about multiplicity. Relax the problem to positive even lag measures with the short law $\delta_0+|v|dv$ through 1 and positive Fourier transform, in cycles per unit. Require an atom at zero in the Fourier transform of mass at least 1.2841. This is slightly above the ceiling 1.28396 needed in the multiplicity argument. For every such measure, Fourier positivity gives
$$
 1.2841 M\le\int b\,d\mu\le B+2Y .
$$
Here Y denotes its one-sided tent mass. The first test therefore forces $Y>0.11541$. The periodic example in check.py has $0.127332<Y<0.127333$ and meets all the relaxed constraints. Thus the infimum of Y in this adverse class lies between 0.11541 and 0.127333. The upper endpoint does not apply to the actual zeta function. A large Fourier atom need not represent genuine multiple zeros. The example obstructs this particular inference from positivity and the short law, not a zero counting theorem with additional arithmetic inputs.

## Reproduction and safeguards

Run python3 research/v029/check.py in the branch. Both vectors are samples at j/45 through 3 in units of $10^{-9}$ with linear interpolation, reflection and a final zero node. The tent break is a node. The certificate uses the full interval cosine polynomial and exact Bernstein subdivision as in V027. It integrates each short cost with Simpson's exact rule on quadratic pieces and retains the actual mass M.

The adverse example uses the V027 periodic certificate method with 480 nodes, step $h=1.00001/30$, and independent nonnegative point masses and piecewise linear densities. The first 241 entries of raw are the half-period atoms and the remainder the density samples, in units of $10^{-10}$ with exact corrections in the code. Reflection counts endpoints only once. The periodic Fourier coefficient at k is the cosine sum for the atoms plus h times the density cosine sum times $\mathrm{sinc}^2(\pi k/480)$, divided by the period. For each residue the maximum squared sinc occurs at the least absolute representative. The tests bound all frequencies and check the zero mass separately. The tent integral includes continuous density by exact segment integration. Optimization used floating-point linear programming only to select the data. The certificate does not rely on the solver.

The priority is an independent estimate on the signed excess or directly on the height-band Y. No full theta transfer is assumed and no previous source has been replaced. Related Fourier optimization literature includes [Carneiro et al.](https://arxiv.org/abs/2310.01913), whose long-interval results should not be substituted as estimates on this short tent.
