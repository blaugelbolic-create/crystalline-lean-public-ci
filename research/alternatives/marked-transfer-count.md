# Mark-sensitive transfer charge: finite audit

Status: **AMBIGUOUS** for the proposed sharper Lean/global result: the
finite algebra below is a conventional derivation, not a kernel-checked
theorem. The orbit-cardinality identities and the common-witness replay
still need Lean proofs. No novelty is asserted.

## Pinned construction and notation

Upstream is [lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New).
The definitions [LiveSum.lean:28–57](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Curve/LiveSum.lean#L28-L57)
give \(r=\lceil\log_p m\rceil\), \(\delta_p=rf(n_m+r)\), the jet
truncation and the served condition. Fix admissible \(D\), prime \(p\),
`PadicPlace p`, and an actual `IsMarked Λ`. Put
\[
 M=|\Lambda|,\quad E=|\operatorname{evenPlaces}\Lambda|,\quad
 T=|\operatorname{tops}\cap\operatorname{evenPlaces}\Lambda|,\quad
 A=a/x_1,\quad X=x^{60}.
\]
The marked set, `evenPlaces`, and low columns are defined in
[CrudeModularData.lean:77–102](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Exchange/CrudeModularData.lean#L77-L102).
Empty marks are allowed, in which case every marked charge below is zero.
Otherwise `IsMarked.served` supplies the inert, non-short, odd-order
hypotheses. `IsFullMark` is needed only for collision cancellation and
the later gauge application.

## Count and sharp finite bookkeeping

Let \(o=\operatorname{ord}(\operatorname{placeOfInt}(-p))\) and
\(o_0\) be its order modulo \(N_0\). For nonempty marks,
\(m\mid o\), \(o\) is even, and \(o_0\) is odd and divides \(o\).
The actual prime fibers are the even powers of \(-p\), and the top
points in one fiber are the powers divisible by \(o_0\). The disjoint
fibers yield the exact counts
\[
 E=M o/2,\qquad T=M o/(2o_0),\qquad Mo\le f.
\]
Thus \(M\le\lfloor f/o\rfloor\le\lfloor f/m\rfloor\) and \(2E\le f\).
The divisibility \(m\mid o\), orbit condition and marked/non-thick
lemmas are in [JetExponentBound.lean:21–92](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/JetExponentBound.lean#L21-L92).
The fiber identification is independently described in the pinned
[marked-chain chapter, §1](https://github.com/JoseBrox/GRH_distillation/blob/16b62f13bdcc8694919d9224530a5400df5fe7b6/notes/lsernau-marked-chain-charges.md).
These cardinal equalities are not presently claimed as Lean-verified here.

For each \(j<m\), define the **signed exact reserve**
\[
 R_j=M\delta_p+r\sum_{\sigma\in\mathrm{evenPlaces}\Lambda}
 \operatorname{lowColumns}(j,\sigma)-TA.
\]
The source `notMem_thick` and `lowColumns_lowBoxes_bounds` imply
\[
 R_j\le M\delta_p+rEX+(rE-T)A
 =M\left[\delta_p+\frac{o}{2}\left(rX+(r-1/o_0)A\right)\right]. \tag{1}
\]
This keeps both the actual mark count and the reserve, with no division
by the number of marks. Moreover the existing
[sum_lowColumns_le](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/JetExponentBound.lean#L205-L220)
independently proves \(R_j\le L_p/m\), where \(L_p=\mathrm{loss}(p)\).
Consequently one can take the minimum of those two bounds.

If \(p\ge m\), \(r=1\), and the same proof as the unverified local
`evenPlaces_subset_tops_of_m_le` implies \(E=T\), equivalently
\(o_0=1\). Then (1) is \(R_j\le M\delta_p+EX\), retaining \(M\) and
\(E\). If \(p<m\), the \((rE-T)A\) term generally cannot be dropped.
For a uniform embedding-independent envelope, valid in the served case,
\[
 H_p=m\min\left\{L_p/m,\;
 \left\lfloor f/m\right\rfloor\delta_p+
 \frac{rfX}{2}+
 \mathbf1_{p<m}\frac{rfA}{2}\right\}. \tag{2}
\]
This bound uses the actual \(\delta_p\), not a new transfer exponent.
The floor can be sharpened to \(\lfloor f/o\rfloor\) when the order is
uniformly available. The smaller first term ensures \(0\le H_p\le L_p\).

## Gauge, joint witness, and asymptotic conditions

For a **full** mark, the source proves that the collision sum off even
places is zero and supplies the jet lower bound
([JetExponentBound.lean:148–171](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/JetExponentBound.lean#L148-L171)).
With \(L_p=f(\log b)^2a/p\) in the served case, the actual repeated
operator \(Y^m\) therefore has the conventional gauge bound with error
\[
 L_p+\sum_{j<m}R_j
 \le L_p+m\max\{0,\max_{j<m}R_j\}\le L_p+H_p.
\]
The other summand \(p^{\mathrm{jetCeil}(p)}M_{\rm int}\) already has
error \(L_p\). Thus the *same* sum
\(Y^mM_{\rm int}+p^{\mathrm{jetCeil}(p)}M_{\rm int}\) is the
candidate joint gauge/index witness. Source transfer, repetition,
index and local consumer are
[LocalStatement.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/LocalStatement.lean)
`exists_hecke_transfer`, `gaugeLe_markOperator_pow`,
`hasType_prod_markOperator_pow`, `gaugeLe_Bmu_of_isMarked`, and
`exists_indexDvd_Bmu_divisible`; a new proof must preserve all twists,
good data, integral forms, ramified restriction and embedding
quantifiers. An embedding-dependent \(M,E,T\) cannot be inserted into a
single rational rescaling without a uniform bound such as (2).

As a sufficient **uniform** regime for \(H_p/L_p\to0\), require for all
served \(p\ge m\), \(p<x_1\),
\[
 \frac{p f(n_m+1)}{a(\log b)^2}+
 \frac{mpX}{2a(\log b)^2}\to0,
\]
and for all served \(p<m\),
\[
 \frac{prf(n_m+r)}{a(\log b)^2}+
 \frac{mrpX}{2a(\log b)^2}+
 \frac{mrp}{2x_1(\log b)^2}\to0.
\]
These are explicit sufficient hypotheses, not a verified derivation from
all `Data.scale` fields. Even then the marked local cost approaches
\(L_p\), not zero. A global asymptotic improvement additionally requires
a weighted positive contribution of served primes; no density or
nonemptiness is asserted. The error is one-sided.

The current [combined_short_forms](../../extensions/CrystallineSplitCombined.lean#L25-L67)
fixes `allowedLoss` both in its floor and in its local witness call, and
the existing [combined_explicit_star](../../extensions/CrystallineSplitCombined.lean#L96-L116)
fixes the global gauge/index caps. Replace these by a common local
provider for a uniform new loss and the *same* index witness, replay the
floor/ceil inequality and `IndexDvd.sup`, then transfer through
`combined_exists_family`, retaining norm, comparison, certified local
loss, short-form and level savings. A count estimate alone changes none
of these consumers.

## Adversarial checks

Executed Python 3 cyclic count tests, not Lean builds. For
\((m,p,r,o,o_0,M)=(512,13,3,1536,3,2)\), the abstract cyclic model
has \(f=3072,E=1536,T=512\), \(rE-T=4096\). With
\(A=100,X=1,\delta_p=7\), the envelope (1) is 414222, versus 4622
if the non-top reserve term is incorrectly discarded. These numbers
are an algebraic countermodel to that simplification, **not** an
admissible arithmetic `Data` or an actual low-column example.
The \(\delta_p=7\) and \(A,X\) are independent toy values.
Additional cycle counts checked were \((o,o_0,M)=(12,3,2),(12,1,2),
(40,5,3)\), each satisfying \(E=Mo/2\), \(T=Mo/(2o_0)\), and \(Mo=f\).
An embedding-quantifier toy matrix of costs \((1,100),(100,1)\) shows
why separately chosen minima do not imply a common uniform cost 1.
The first exploratory print incorrectly wrote 2043 for a separate
toy example; its correct envelope is 3243. It was not used in (1).

## Literature boundary

The pinned [marked-chain chapter, §§2–4](https://github.com/JoseBrox/GRH_distillation/blob/16b62f13bdcc8694919d9224530a5400df5fe7b6/notes/lsernau-marked-chain-charges.md)
already retains \(|\Lambda|\delta_p\), the low-column reserve and,
conditionally on kernel transport, proposes the sharper exact
stage-dependent transfer exponent
\(E(h,r)=\tfrac{o}{2}(h(t+1)r+r(r-1))\).
It expressly identifies the normalized kernel transport as an
obligation; it is not a verified replacement for upstream `deltaP`.
Its companion [marked-Hecke-index chapter](https://github.com/JoseBrox/GRH_distillation/blob/16b62f13bdcc8694919d9224530a5400df5fe7b6/notes/lsernau-marked-hecke-index.md)
addresses the *index* on the same summand separately and does not
automatically strengthen the gauge. The
[one-lift comparison](https://github.com/JoseBrox/GRH_distillation/blob/16b62f13bdcc8694919d9224530a5400df5fe7b6/notes/lsernau-one-lift-comparison.md)
is a different consumer-side comparison; its stated obligations do
not prove this proposed gauge provider.
