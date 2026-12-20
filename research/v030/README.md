# V030 · What common real translations retain from the full comparison

20 December 2026. Ordinary derivation, conditional on the specified compact data. No Lean replay. The arithmetic bound in [V029](../v029/README.md) remains open.

## Compression before any norm estimate

Source paths below are relative to [the frozen compact tree](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src). Fix D and a lift j. Use the complete comparison A into the good forms H on W_j with its Petersson metric as in [V025](../v025/README.md), at twist one. This includes the two theta factors and gluing. The twist scalars can be absorbed in the input. See New/Rows/ComparisonForms.lean 200–228. Only translate the **output** in ambient quotient L². No invariance of H under this translation is assumed.

Write R(h)F(g)=F(gh) at infinity, inner product linear in the second variable. For F,G in H,
$$
 \langle R(h)F,G\rangle=m_u(h)\langle F,G\rangle,\qquad
 m_u=\mathrm{holMinorsPi}(\epsilon,u),\quad u=\mathrm{conjHolWeight}(j).
$$
Indeed, the conjugates have common adelic holomorphic weight u. New/Rows/Separation.lean 203–212 derives this from the auxiliary lift and joint harmonic vectors independently of the orthogonality assumption there. In the Petersson integral substitute $g k_\theta$ for g, using the ordered diagonal circle from Lib/DiscreteSeries/Holomorphic/HolomorphicMinor.lean 41–52. Right invariance is used as in Lib/Adelic/CuspForms/Petersson.lean 141–154. The second factor G contributes the inverse weight character by Lib/DiscreteSeries/Holomorphic/HolomorphicExtension.lean 80–84. Averaging the first conjugate factor times that character gives $m_u(h)\overline{F(g)}$ by the circle mean. Cauchy–Schwarz and unitarity justify interchange. Thus the orthogonal compression of R(h) is $\overline{m_u(h)}I_H$.

Take a mixed signature place with a positive and negative coordinate, for instance j=1 when $m\ge2,\ r>m$ with ranks $r+1-m,m-1$ (New/Seesaw/IndexTypes.lean 295). Insert the block with diagonal $\cosh x$ and off-diagonal $\sinh x$ there, identity elsewhere, to obtain h(x). Then
$$
 \langle R(h(x))Az,R(h(y))Az'\rangle
 =\operatorname{sech}^{k}(x-y)\langle z,A^*Az'\rangle,
 \qquad k=u_- -u_+ .
$$
The block has determinant one. Only thresholds separating the two indices contribute a factor cosh. With $c=2\sum |u_i|$ there are $c+u_+-u_-$ such thresholds upstairs and c downstairs by Lib/DiscreteSeries/FlenstedJensen/RepresentationDefs.lean 30–33,177–184. For inputs $A^*y$ the residual metric is $(AA^*)^2$. No diagonal metric approximation has entered.

Under the compact gap and size conditions (New/Exchange/GridModuli.lean 33–35,78–92 and New/Data/AdmissibleData.lean 31–34,82–85,119), take $X=D.x\ge T$, $r\ge X^5$. Then $k\ge300 n_*=600 f_D(5r)^3\ge75000 T^{15}$ with $f_D$ the number of places. For distinct integers up to $C T^{16/15}$ the raw log translates have scalar overlap at most $\exp(-c_C k/T^{32/15})$ by the minimum log spacing. Direct sampling therefore suppresses the desired off-diagonal.

## Recovering the signed statistic by integration

Use [V027](../v027/README.md)'s real compact smooth f, $c_f=\int f^2$, $s=1.63/T$, $t=v\log T$, $1\le v\le16/15$, and $q(v)=1-15(v-1)$. Let $\rho$ have unit bins starting at zero with heights $(100,115,143,-637,637,-143,-115,-100)/100$, zero elsewhere and $E=\int\rho^2$. Set
$$
 d\nu_t=\sum_n \Lambda(n)n^{-1/2}f(\log n-t)\delta_{\log n}
 - e^{u/2}f(u-t)\,du,\qquad
 w_t(y)=\int\rho((u-y)/s)\,d\nu_t(u).
$$
By Plancherel $L_s(v)=\|w_t\|_2^2/(s E c_f\log T)$ exactly. For any unit F in the image of A put
$$
 I_k=B(1/2,k/2),\quad \phi_k(z)=\operatorname{sech}^k(z)/I_k,\quad
 J_F(w)=I_k^{-1/2}\int w(y)R(h(y))F\,dy .
$$
Substitution of tanh gives $\int\phi_k=1$. The preceding identity gives
$$
 0\le \|w_t\|_2^2-\|J_F(w_t)\|^2
 =\tfrac12\int \phi_k(z)\|\Delta_z w_t\|_2^2\,dz
 \le \tfrac12\,\mathrm{TV}(\rho)^2\|\nu_t\|_{\rm TV}^2\int |z|\phi_k(z)\,dz .
$$
Indeed each step jump contributes at most its absolute size times $\sqrt{|z|}$ in translation difference norm. Apply Minkowski twice. Since $\log\cosh z\gg\min(z^2,|z|)$ and $I_k\gg k^{-1/2}$ by restricting to $|z|\le k^{-1/2}$, the last moment is $O(k^{-1/2})$. The trivial mass bound $O_f(T^{8/15}\log T)$ gives normalized error
$$
 O_f(T^{31/15}\log T/\sqrt{k})=o(1).
$$
Hence replacing the numerator of $L_s$ by this translated squared norm preserves the q integral and the fixed ten-scale weighted limsup H of V029, with data satisfying the size conditions at each scale. The log positions and arithmetic coefficients were supplied externally. For a common F the normalized answer is independent of every cut used to choose F.

## Adversarial check inside the revised window

The transfer also holds with arbitrary $|b(n)|\le\log n$ in place of $\Lambda(n)$. Such inputs can have unbounded q integral even on prime support. Fix $1<\beta<16/15$. Choose a small fixed log shell about $\beta\log T$ and an interval of t of fixed positive length so that f on all differences has constant sign and magnitude bounded below. Partition the shell into cells of width $s/4$. Retain primes in one residue class of cell indices modulo 40 carrying at least 1/40 of the prime log mass, taking $b(p)=\log p$ there and zero elsewhere. The prime number theorem for a fixed ratio gives total retained weighted mass $\sum b(p)/\sqrt p\gg T^{\beta/2}$.

Each retained cell has a common first-bin y interval of length at least $3s/4$ free of other retained cells' contributions. These intervals are disjoint. Cauchy over $O(T)$ cells gives squared norm at least a constant times $s T^{\beta-1}$ for the discrete part. The smooth part is uniformly $O(T^{\beta/2}s^2)$ on bounded support by zero bin sum and the derivative bound. After normalization and integration over v of width comparable to $1/\log T$, the lower bound is $\gg T^{\beta-1}/\log^2 T$. This tests a weight-uniform inference only. It does not model all known constraints on actual primes.

## Remaining arithmetic requirement

If the image vector varies with n, the same computation with a finite-dimensional vector measure retains the Gram entries $\langle Az_n,Az_m\rangle$ multiplying the signed bin correlations. Surjectivity lets one prescribe arbitrary image vectors via $A^*(AA^*)^{-1}$, without a uniform input cost. Thus it supplies no arithmetic selection rule. To use a vector upper bound one must also dominate the scalar statistic on the actual centered coefficients. For instance a common functional taking value one on all assigned vectors including the continuous part suffices at the cost of its squared norm. With unit vectors and norm one this forces all vectors to coincide. This test leaves internal actions on individual theta factors and arithmetically constrained inputs undecided. Neither the full internal symmetry nor $H-1/30\le23/500$ follows here.

[check.py](check.py) tests reduced minor ratios, smoothing and finite Gram identities numerically. It does not test the adelic theorem or prime asymptotics.
