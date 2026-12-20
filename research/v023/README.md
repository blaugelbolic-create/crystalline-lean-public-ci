# V023 · What the cut Gram determinants measure at second order

Oliver Tuma research branch, 20 December 2026. Ordinary mathematical deductions, no new Lean verification. [V022](../v022/README.md) fixes the analytic notation and hypotheses. All results there remain conditional as stated.

## From the actual comparison to a quadratic observable

Fix j, one common comparison A, and the same nonzero label cut i of rank r for every twist. Use the actual maps of V022 §1. Put
$$
 H_t=(U_t i)^*(U_t i),\quad B=i^*AA^*i,\quad
 D_t=B^{1/2} H_t^{-1} B^{1/2}.
$$
Injectivity and surjectivity give strict positivity. In the frame $U_t i H_t^{-1/2}$ the compressed Gram of the glued map divided by $|\gamma_t|^2$ (and with the fixed hook factor removed) is $H_t^{-1/2} B H_t^{-1/2}$. The polar decomposition of $H_t^{-1/2}B^{1/2}$ puts this operator in the common coordinates $D_t$. This alignment matters. Mixing arbitrary frames with the same individual spectra need not give the right answer. The argument retains both maps in $U_t^*G_t=\gamma_t A$ and uses the actual adjoint. No assertion about individual gluing summands or vanishing off-cut leakage is needed.

For positive definite matrices define
$$
 J_s(P,Q)=\log\det((1-s)P+sQ)-(1-s)\log\det P-s\log\det Q.
$$
Then, for $0<s<1$,
$$
 J_s(D_0,D_t)=J_{1-s}(H_0,H_t),\qquad
 2\int_0^1\frac{J_s(D_0,D_t)}{s(1-s)}\,ds
 =\|\log(H_0^{-1/2}H_t H_0^{-1/2})\|_F^2.
$$
Indeed, remove the common congruence by $B^{1/2}$ and multiply the inverse pencil on the left by $H_0$ and on the right by $H_t$. This gives the reversed pencil with exactly the endpoint determinant corrections. Next reduce the forward pencil to $I,X$ by congruence. For each eigenvalue $e^u$ of X, differentiate the integral of $[\log(1-s+s e^u)-su]/[s(1-s)]$ in u. The result is the integral of $(e^u-1)/(1-s+s e^u)$, equal to u. The value at zero is zero. Differentiation is uniform on compact u intervals including the removable s endpoints. This proves the formula without commutation. The forward pencil is itself the Gram of the stacked maps $\sqrt{1-s}\,U_0i$ and $\sqrt{s}\,U_ti$.

A finite upper bound needs only the aligned midpoint and endpoints. With $h=J_{1/2}$ the squared norm above is at most
$$
 4\,\operatorname{arcosh}^2(e^h).
$$
Indeed $h=\sum_k\log\cosh(u_k/2)$ and $x\mapsto\log\cosh(\sqrt{x}/2)$ is increasing concave from zero, since $\tanh y/y$ decreases for positive y. Subadditivity gives the claim, sharp for one nonzero log eigenvalue. For normalized trace response $m=r^{-1}\log\det X$, the sharper bound $m^2\le4\operatorname{arcosh}^2(e^{h/r})$ follows by Jensen on the signed u's. These are additional mixed determinants. No existing height bound for single twists has been applied to a real pencil.

## Full covariance and transfer through the Hecke algebra

Write $X_t=H_0^{-1/2}H_tH_0^{-1/2}$ and $L_t=\log X_t$. The normalized raw kernel is $K_{tu}=\operatorname{tr}(L_t L_u)/r$. Its centered version is $K-mm^\top$. For real weights a, the quadratic form is exactly $\|\sum a_t L_t\|_F^2/r$, so it includes signed bins and their cross terms. To recover it without assuming commutation, put $M=I+s(X_t-I)$ and $N=I+v(X_u-I)$. Then
$$
 rK_{tu}=\int_0^1\int_0^1
 \frac{r-\operatorname{tr}M^{-1}-\operatorname{tr}N^{-1}
 +\operatorname{tr}(M^{-1}N^{-1})}{sv}\,ds\,dv.
$$
The matrix logarithm integral follows eigenvalue by eigenvalue. The numerator is the trace of $(I-M^{-1})(I-N^{-1})$, giving removable endpoints after division. The last trace is minus half the second derivative at zero of the log determinant of the block matrix with diagonal blocks M,N and off-diagonal blocks zI, by the Schur complement. Single inverse traces are first derivatives after adding zI. The normalized aligned inverse Grams give the same K because their relative matrices are a common unitary conjugate of $X_t^{-1}$, using the unitary $D_0^{-1/2}B^{1/2}H_0^{-1/2}$.

**Source-specific consequence.** In [RowVolume](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/RowVolume.lean#L37-L58) the common Rallis element for each twist at fixed j realizes the lift Gram on good forms of W_j after multiplication by the displayed scalar. Use this same scalar times the same element on good forms of Y₀. This is a transported operator, with the W normalization. [GoodFormTransfer](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Trace/GoodFormTransfer.lean#L24-L56) transfers traces of every word in these elements, by applying the theorem to the product. In particular every full pencil has the same characteristic polynomial by Newton identities, including dimension by the identity word. For relative products use $H_0^{-1}H_t$ in place of $X_t$ by common similarity. Inverse and logarithm can be evaluated by common polynomials on the two spaces by Cayley–Hamilton and Hermite interpolation on the positive spectrum. Hence traces of products of logs transfer exactly. This argument needs no claim that the entire algebra acts by scalars on split eigenspaces.

By [FitTwists](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Selmer/FitTwists.lean#L169-L179) each such Gram commutes with the label projectors from the principal action. For an orthogonal partition into such cuts, the full K is therefore the dimension-weighted sum of the cut kernels. The centered full kernel equals the average centered kernel plus the covariance of cut means. Transfer of the **sum** does not require matching individual labels on Y₀. No transfer from Y₀ to a prime observation has been assumed.

## Falsification and the quantitative arithmetic requirement

On each two-dimensional label take $H_0=B=I$, $H_t=\mathrm{diag}(e^u,e^{-u})$, $U_t=H_t^{1/2}$, $G_t=H_t^{-1/2}$, $A=I$, $\gamma_t=1$. Every ordinary determinant on every union of whole labels is one, with zero leakage. The normalized quadratic energy is $u^2$. This disproves recovery from those endpoint determinants and comparison identities alone. It is not a counterexample to the arithmetic construction.

An additional obstruction concerns the **mean**. For the finite V022 sign law, the centered signal is $-\sum_p\chi_d(p)a_p$. Its entire covariance is independent of the common vector W. Adding any fixed vector to every observation preserves even every pairwise difference. Thus a bound on variation across d alone, however precise, cannot control the required mean. The actual W is fixed by the primes, so this is a test of the inference, not a free modification of those primes.

Use the ten-scale direct sum norm with squared weights $b_i/(2980Z_i)$ on the i-th observation, including expectation over d. If a geometric reconstruction F of the raw observations has squared norm at most G in limsup and the squared residual at most R, the sufficient budget is
$$
 (\sqrt G+\sqrt R)^2\le 1+D.
$$
This follows by the triangle inequality and V022's one diagonal unit. For a reconstruction of the mean alone the right side is D. If one first proves the residual is orthogonal to the reconstruction, the left side becomes G+R. In particular for raw G=4 and D=4.2 the residual norm may be at most $\sqrt{5.2}-2$ by this test, or its squared norm at most 1.2 with orthogonality. These are examples of admissible budgets, not measured errors. The exact limiting D for matching 0.7158748 in the V022 lower-bound formula is $(2-J+C-0.7158748)/(CK)$, about 4.2167607288, where K here denotes the scalar cover constant. Use a strictly smaller D for strict improvement.

The unproved step is an arithmetic identification or domination of the eight-bin observations, including the common component, by these operators with a scale-uniform bound on the resulting mixed determinants and residual. The scalar q in V022 belongs to the short forms, outside the displayed Gram transfer. Neither the real pencils nor the block determinants come with such estimates from the cited Lean statements. No new proportion of simple zeros follows yet.

Related methods include [log-det alpha divergences](https://www.math.fsu.edu/~whuang2/pdf/ASPDM_techrep.pdf) and the [matrix logarithm integral](https://users.cms.caltech.edu/~jtropp/books/Tro14-Introduction-Matrix-FnTML-rev.pdf). No priority claim. Run python3 check.py with NumPy for finite numerical controls.
