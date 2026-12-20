# V024 · A two-cut arithmetic determinant for one common prime discriminant

20 December 2026. Ordinary mathematical argument under the observation conventions of [V022](../v022/README.md). No Lean claim. The cuts here are on infinite places. They have not been identified with the label cuts of [V023](../v023/README.md).

## Statement

Take the ten real Hilbert observations of V022, each divided by the square root of its own Z, and combine them by orthogonal direct sum with factors $\sqrt{b_i/2980}$. Write $W=B+\sum_p a_p$ for the resulting vector, including all deterministic corrections in B. Thus $V=\|W\|^2$ is the exact weighted mean of the ten R values. Let
$$
 R_d=\sum_{p\nmid18480}(p/d)a_p,\qquad
 X_d^\pm=(W\pm R_d)/2,\qquad
 G_d=\operatorname{Gram}(X_d^+,X_d^-).
$$
Here $a_p$ includes all odd powers in the window, and $2X_d^-$ is the earlier raw observation.

For any fixed $\delta>0$ put $M=T^{36/25+\delta}$. Among primes $M<d\le2M$ congruent to 9239 modulo 18480, a proportion tending to one satisfies
$$
 4\det G_d=V(1+o(1)),\quad
 \|R_d\|^2=1+o(1),\quad
 |\langle W,R_d\rangle|=o(\|W\|).
$$
The last condition means zero if W vanishes. The estimates hold simultaneously for the ten individual normalized scales and the direct sum, with the same d. No prior boundedness of V is used. This is a relative determinant estimate. No rate for the diagonal asymptotic is stipulated.

## Which cuts give these vectors?

Use the first component of [frobElem](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/WeilDataOfE.lean#L33-L36). Translate by its kth power and then by the inverse class of $p^k$ for each odd k. On $\Phi$ the resulting translation is by the class of $(p/d)$, because $p$ is prime to $N_1d$. Applied to the normalized indicator of [tops](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/AdmissibleData.lean#L126-L127), it gives either that indicator or the orthogonal indicator of its translate by minus one. The two coefficients after summation and adding B/2 on each side are exactly the two vectors above. The construction already works on the fixed quotient modulo 18480. It needs no uniform existence theorem for auxiliary Lean data.

The [degree-zero Hecke switch](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Selmer/FitTwists.lean#L117-L135) cannot simply replace this operation. Away from the chosen level it tests whether complex conjugation moves w. For an inert p, [smul_eq_star_iff_inert](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/WeilDataOfE.lean#L121-L125) with v=1 shows that a fixed w requires an odd power of $-p$ equal to one modulo $N_1$. For $2^s>p+1$ this is impossible since the units modulo $2^s$ form a 2-group. For split p conjugation already moves the prime below in K. Thus both signs pass the same switch in this range. This test says nothing against the higher Hecke operators.

## Proof of concentration

Write $A=61/50$. Every contributing atom $n=p^k$ lies in $[c_0T,C_0T^A]$ with fixed positive constants, by compact support and the ten fixed scales. The log windows in y have total width $O(1/T)$. At fixed y and lag only $O(1+n/T)$ integers can contribute near n. After normalization each atom has squared norm $O(\log T/n)$ by its width, bounded taper and $\Lambda(n)\le\log n$. We use only $O(\log T)$ exponents per prime.

For scalars $u_p$, apply pointwise Cauchy–Schwarz over the active atoms, integrate and sum over powers. This gives
$$
 \|\sum_p u_pa_p\|^2\ll (\log T)^2 T^{-1}\sum_p |u_p|^2 .
$$
Indeed $(1+n/T)/n\ll1/T$ throughout. This holds for the weighted direct sum too. For the Gram matrix H of the columns $a_p$, V022's prime number theorem diagonal gives $\operatorname{tr}H=1+o(1)$ and hence
$$
 \sum_{p,q}|H_{pq}|^2\le\|H\|_{\rm op}\operatorname{tr}H
 \ll(\log T)^2/T .
$$

Expand $\|R_d\|^2-\operatorname{tr}H$ as a character sum with coefficients $2H_{pq}$ indexed by the distinct odd squarefree integers $pq$ for $p<q$. The support ends at $C_0^2 T^{2A}$. Apply Heath-Brown's quadratic large sieve, bounding the numerator over all odd squarefree discriminant indices up to 2M, then divide by the count of our primes, of order $M/\log M$ by the fixed-progression prime number theorem. For every $\eta>0$ the mean square is
$$
 \ll_{\eta,\delta} T^{-1+\eta}(1+T^{2A}/M)
 \ll_{\eta,\delta} T^{-\min(1,\delta)+\eta}.
$$
Here $2A-1=36/25$. No approximation to pair independence was made. Apply the same sieve to $\langle W/\|W\|,R_d\rangle$ when defined, with prime support up to $C_0T^A$ and coefficient squared sum bounded by the column operator estimate. This gives $O_{\eta,\delta}(T^{-1+\eta})$. Chebyshev and a finite union suffice. The exact identity
$$
 4\det G_d=V\|R_d\|^2-|\langle W,R_d\rangle|^2
$$
finishes the proof. A fixed exceptional d cannot be substituted without checking the estimates. The sieve step uses no RH. See [Heath-Brown's quadratic large sieve as reviewed by Liu](https://arxiv.org/pdf/2505.09637).

## A scale-free test for the missing upper bound

The signed ratio
$$
 h_d=\frac{2(G_d)_{12}}{(G_d)_{11}+(G_d)_{22}}
 =\frac{V-\|R_d\|^2}{V+\|R_d\|^2}
$$
needs only the first concentration estimate. In particular, for typical d above, the V022 weighted hypothesis with D=4.2 is equivalent to $\limsup h_d\le 8/13$, or equivalently $\limsup\det G_d\le 21/20$. For D=3 the two thresholds are 1/2 and 3/4. The signed ratio is not the absolute value of a correlation coefficient. The joint direct sum must be formed before taking this ratio.

A sufficient transfer from V023 would bound the quadratic form on the sum direction relative to the difference direction for this particular arithmetic Gram. The normalized difference has now been estimated independently. The top-place translations are indexed by prime powers, whereas V023 uses twist-indexed operators on good forms. No estimate comparing those two forms follows from the sign readout. In particular adding a common vector to both columns can make the ratio approach one with the difference unchanged. The determinant representation is not an upper bound and supplies no new unconditional zero count.

Run python3 check.py for exact finite controls. These test arithmetic identities and the split obstruction, not the limiting inequalities or a Lean build.
