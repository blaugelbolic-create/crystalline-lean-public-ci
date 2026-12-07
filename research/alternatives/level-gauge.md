# Level-prime gauge: independent audit

**Status: AMBIGUOUS.** The pinned local theorem already gives a gauge exponent
`3mfb`; it supports the conventional local rescaling below without improving
the Fourier index. A further improvement using the actual weights is
**OBSTRUCTED** at the explicit scalar and individual kernel bounds, not
disproved for the genuine automorphic data. The global consumer with the
new rescaling has not been replayed in Lean.

Throughout, the upstream source is
[`lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207`](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src).
Let `M = m f b`, where `b` is real, and `N` is the chosen level prime.
The [choice of `N`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Seesaw/IndexTypes.lean#L143-L152)
and [splitting criterion](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/WeilDataOfE.lean#L134-L137)
give `chiK(d,N) = 1`, hence `N` is not in the
[small nonsplit prime set](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/SizeEstimates.lean#L23-L25).

## What the pinned proof actually pays

1. For each twist `ϑ`, the
   [paired-chain identity](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/TwistedHeckeType.lean#L78-L106)
   provides one scalar `t`, valid for **all** data and all
   `φ ∈ ramifiedColumns`, with `‖ι_N(t)‖ ≤ N^(2M)`. The unaggregated
   [composition identity](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Seesaw/NamesAtSplitLevel.lean#L229-L238)
   has the product `∏_{i<ϱ+1} (d_i o_i ∏_{l<2i+2} γ_l)`, including the
   exact counting factors `o_i`. The proof bounds character factors by
   [`N^(2fb)`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/TwistedHeckeType.lean#L31-L41)
   and uses `m = 2(ϱ+1)`. It does not assert equality with the bound.
2. The modified datum at every `j < m` raises the gauge by at most
   [`N^(fb)`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/TwistedHeckeType.lean#L43-L74).
   The [chain estimate](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/ChainValuation.lean#L321-L335)
   sums the `m` exponents; good-datum coefficients are integral under the
   applicable coprimality. Together with
   [`H.chain_at_N`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/ChainValuation.lean#L271-L279),
   this gives the finite bound

   `gauge(Bμ ϑ Ψ φ) ≤ N^(2M) N^(Σ_{j=0}^{m-1} fb) = N^(3M)`.

   This is exactly the conclusion of
   [`gaugeLe_Bmu_at_N`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/TwistedHeckeType.lean#L110-L135),
   provided `F^(ϱ+1) φ` is integral at `diagPointN 0`. Its restriction to
   `Y` incurs no further gauge factor: the diagonal determinant cancels the
   branch normalization, and the integral branching matrix is nonexpanding
   ([proof](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Seesaw/LiftCharacters.lean#L20-L33)).
3. This is separate from the
   [Fourier preimage witness](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Seesaw/LiftCharacters.lean#L125-L169):
   for each `N`-adic embedding, the submodule `S = (F^(ϱ+1))⁻¹
   (integralFormsAt Column (diagPointN 0))` has an index exponent at most
   `4M * dim(Column)`. The proof uses the actual tableau sum `t(inr ())`
   and the exponent `t(inr ()) * (ϱ+2)` before its final coarse estimate.
   The same `S` works for all twists and good data; only the scalar `t`
   may depend on the twist. It may also be intersected with the integral
   columns without increasing this index, since the `IndexDvd` witnesses
   are integral linear combinations of integral inputs. Apply the gauge
   conclusion only to `φ ∈ S ∩ ramifiedColumns`; no index bound for
   `S ∩ ramifiedColumns` in the full column lattice is claimed. Do not
   replace that hypothesis by all columns. It is the range of
   [`∏(1-z_w)`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/ChainValuation.lean#L195-L209),
   and it is essential to the paired-chain identity.

The actual stage weights are
`w_j(σ) = (if σ ∈ thick then b₁ else b₂) + j h + h₂`, with
`n_j = k+j(t+1)` and rounded `b₁,b₂`
([definitions](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/AdmissibleData.lean#L100-L131)).
The character bound substitutes `w_j(σ) ≤ 2b`
([proof](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/Weights.lean#L29-L41)).
The branch exponent is `diagramWeight(κ - keptColumns) + lastEntry_m`
([definition](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/ColumnDefs.lean#L76-L94));
`κ`, `lastEntry`, and `keptColumns` are explicitly
[here](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Curve/LiveSum.lean#L75-L89).
The generic kernel estimate retains `boxes κ (card n')` and the actual
scale/denominator norm
([source](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Curve/ConjugatesOfJets.lean#L135-L143)).
These expressions are not shown to collapse to a smaller uniform sum at
`N`. In particular, the
[nonsplit jet exponent](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/JetExponentBound.lean#L113-L118)
and its [lower bound](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/JetExponentBound.lean#L166-L170)
are not a level-prime gain: the latter assumes `IsSmallNonsplit`, false at
`N`. No branch or jet saving is subtracted a second time.
The finite jet sum can contain `e=0` when `p=d`, unlike the collision
sum which requires `0<e`; this distinction matters in any separate
nonsplit-prime replay.

## Safe finite local refinement and rounding

The upstream
[`allowedLoss`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/SizeEstimates.lean#L81-L84)
is `4M` at `N`, used both for a gauge threshold and for the index.
The [local divisibility statement](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/LocalStatement.lean#L280-L296)
shows why these must be split. Put `A = ⌈3M⌉`, an integer. For every integer
`β < 1-A`, one has `β ≤ -A` and therefore `3M ≤ -β`.
On the **same Fourier preimage witness**, `N^(-β) Bμ ϑ Ψ φ` is integral for
every good datum, admissible twist, and ramified `φ` in that witness, while
the index exponent remains bounded by `4M * dim(Column)`. This is a
conventional consequence of the cited checked local lemmas, not a new
kernel-checked declaration.

In the original common rational rescaling, the exponent of `N` is
`E_old = ⌊4M⌋`
([source](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/blob/0001aa0e3342935d833a63a3f56ad09422f347cb/extensions/CrystallineSplitCombined.lean#L37-L40)).
Since the source uses `1 ≤ M`, `E_old ≥ A`. Replacing `q` by
`q' = q / N^(E_old-A)` preserves every other prime exponent and gives the
required `N`-exponent `A`; the squared archimedean norm contribution changes
by the exact finite amount

`2 log q - 2 log q' = 2 (⌊4M⌋ - ⌈3M⌉) log N ≥ 0`.

This is a candidate common-witness improvement to the **actual rescaling**,
not an already checked replacement of `combined_explicit_star`. The latter
also uses the upper cap `2 KA`, index cap `KI`, short spanning set, height,
comparison and rank-one suppliers
([consumer](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/blob/0001aa0e3342935d833a63a3f56ad09422f347cb/extensions/CrystallineSplitCombined.lean#L21-L36),
[family and endpoint](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/blob/0001aa0e3342935d833a63a3f56ad09422f347cb/extensions/CrystallineSplitCombined.lean#L69-L113)).
Its interface must be replayed with the changed gauge allowance, the same
Fourier index allowance and every other local witness. A smaller Fourier
index alone leaves `q`, `KA`, and the `3M` gauge estimate unchanged.

The tempting replacement `allowedLoss(N) = 3M` in the old strict threshold
is not justified by this proof: if `3M` is not integral, `β = -⌊3M⌋`
satisfies `β < 1-3M` but `3M > -β`. For the exact rational arithmetic
example `M = 11/10`, `β = -3`, one gets `-3 < -23/10` but `33/10 > 3`.
This is an admissible counterexample to the **abstract real/integer
threshold implication**, not a constructed instance of the source's
`Data`, nor a counterexample to its true gauge bound.

## What a sharper bound would need to prove

The full-matrix normalization in the same commit's **expanded** construction
is `N^(2f n_j n_(j+1))` before its estimate by `N^(fb)`
([source](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/ValuationAtLevel.lean#L157-L213)).
It motivates the compact-source candidate

`L_full = 2mfb + 2f ∑_{j<m} n_j n_(j+1) ≤ 3mfb`,

where the last inequality follows if the source's stage-size estimate
`2 n_j n_(j+1) ≤ b` holds at each stage. The first term remains the
compact scalar bound. This is a **candidate proof replay**, not a theorem
established here: the intermediate standard-datum normalization and its
transport through the compact `name` construction must still be checked
with the actual `κ`, local norms, and all twists. The expanded source
also states a `mfb` scalar bound and `2mfb` total gauge bound
([scalar](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/ValuationAtLevel.lean#L403-L439),
[gauge](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/ValuationAtLevel.lean#L502-L557)).
Its source forms, ramification, Fourier operator, good data and branching
must be identified with the compact witnesses before it can replace the
compact theorem; this audit has not checked that identification or built
the expanded file.

An adversarial **abstract** non-Archimedean model shows why the coarse
compact bounds alone cannot give `2M`. Take the `5`-adic line, its
integral lattice `Z₅`, `m=2`, `f=b=1`, and let `z=-1`. The ramified
range `(1-z)Q₅` contains the integral input `1`; take `F=1`, so its
preimage lattice has index one. Let each of the two direct maps multiply
by `5^(-1)` and the scalar `t` by `5^(-4)`. Their norms meet the stated
stage bound `5^(fb)` and scalar bound `5^(2M)` exactly, but the output
from `1` has gauge `5^6 > 5^4 = 5^(2M)`. This is a genuine
countermodel to inferring the smaller bound from those numerical
hypotheses, even with a ramified input and zero Fourier index; it is
**not** an instance of `Data` or a counterexample to the actual theta
operators. An admissible source-data counterexample, or an exact signed
scalar evaluation proving a better bound, remains open.

## Related work and novelty

The fixed
[`JoseBrox/GRH_distillation@16b62f13bdcc8694919d9224530a5400df5fe7b6`](https://github.com/JoseBrox/GRH_distillation/tree/16b62f13bdcc8694919d9224530a5400df5fe7b6)
[level-lift note](https://github.com/JoseBrox/GRH_distillation/blob/16b62f13bdcc8694919d9224530a5400df5fe7b6/notes/lsernau-split-transfer-and-level-lifts.md#L563-L670)
proposes a last-column Fourier cost `f ∑ n_(j+1)` and a signed scalar
formula, yielding at most `mfb + f ∑ n_(j+1)` in its expanded setup.
It retains the original global allowance pending gauge and period
interfaces. This overlaps the intended sharpening, but its assertions and
transfer to the compact source have not been independently checked here.
At the same revision, the
[marked-chain charges](https://github.com/JoseBrox/GRH_distillation/blob/16b62f13bdcc8694919d9224530a5400df5fe7b6/notes/lsernau-marked-chain-charges.md#L320-L356)
explicitly distinguish gauge and index, the
[marked Hecke index](https://github.com/JoseBrox/GRH_distillation/blob/16b62f13bdcc8694919d9224530a5400df5fe7b6/notes/lsernau-marked-hecke-index.md#L315-L355)
discusses a common nonsplit summand, and the
[one-lift comparison](https://github.com/JoseBrox/GRH_distillation/blob/16b62f13bdcc8694919d9224530a5400df5fe7b6/notes/lsernau-one-lift-comparison.md#L1-L14)
retains additional gluing inputs. These are related claims, not checks of
this compact-source candidate. The separate
[common-chain norm note at `cb86f1ca`](https://github.com/JoseBrox/GRH_distillation/blob/cb86f1ca250903bd5930a3d2116c74344691e883/notes/lsernau-common-chain-norm-budget.md#L5-L36)
claims a `108fa log b` replacement for a *norm error term* under its
supplied-chain hypotheses; it is not the central `m * remainder` bound.
No novelty or GRH proof is claimed.

## Validation and remaining obligations

- Research checkout started at `4977c581f560449b0abd1ec795aa3c28ace01c8f`;
  only this note is intended to change. No Lean file, ZIP, allowlist or CI
  setting was modified.
- Reused [baseline CI run 47572147406](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/actions/runs/47572147406),
  job 145837174643: success for commit
  `0001aa0e3342935d833a63a3f56ad09422f347cb`. It does not check this note.
  The separate [experimental run 47578081653](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/actions/runs/47578081653),
  job 145855976588, failed on `CrystallineSplitLinear.lean` at lines
  19, 120 and 126; this is not evidence that the hypothesis is false.
- A `python3` exact-`Fraction` enumeration of `M=n/d`, `1≤d≤20`,
  `d≤n≤200`, checked **3,810** values of
  `⌊4M⌋ ≥ ⌈3M⌉`, all passed; it also printed the rounding counterexample
  above. This is an arithmetic sanity check, not a proof of source-data
  realization. The general inequality follows directly from `M≥1`.
  No new Lean tests, builds, or kernel checks were run: Lean and Lake are
  not installed in this checkout, and no full toolchain was installed.
- Exact arithmetic command and output:

  ```sh
  python3 - <<'PY'
  from fractions import Fraction
  from math import floor, ceil
  cases = [Fraction(n,d) for d in range(1,21) for n in range(d,201)]
  assert all(floor(4*x)>=ceil(3*x) for x in cases)
  print('exact rational checks:',len(cases),'passed: floor(4M) >= ceil(3M) for M>=1')
  x=Fraction(11,10); beta=-floor(3*x)
  print('rounding obstruction: M=',x,', beta=',beta,', beta<1-3M:',beta<1-3*x,', 3M<=-beta:',3*x<=-beta)
  PY
  ```

  ```text
  exact rational checks: 3810 passed: floor(4M) >= ceil(3M) for M>=1
  rounding obstruction: M= 11/10 , beta= -3 , beta<1-3M: True , 3M<=-beta: False
  ```
- A request for the Brox `main` commit through the GitHub API returned
  HTTP 403; comparisons above instead use raw files fetched at the
  explicit fixed commits. No claim relies on the moving branch.

Outstanding: establish or refute the actual-weight signed bound using
the original witnesses; prove any one-column support estimate; validate
expanded-to-compact identification; replay a simultaneous local supplier
and global consumer with unchanged index and all other savings. The
one-sided `m * remainder ≤ C_P f a log b` hypothesis remains unverified;
no absolute big-O or global asymptotic conclusion follows.

## Follow-up: comparison cost and actual thick count

**Status: AMBIGUOUS / OBSTRUCTED.** The finite determinant-count
inequality below follows from the pinned source. The proposed full
comparison cap and its scale reduction still require a replay of the
common comparison witnesses; the numerical inequalities alone do not
prove a new `JointComparisonAt`. This is a separate cost from the
level-prime gauge discussed above.

Write `T = #D.thick`, `B = log b`, `G = D.gProd`, and, for
`j ∈ D.LiftIndex`, define

`S_j = ∑_{τ : D.Φ} #(DetIndex j τ)` and `E_j = bigCharExp j`.

The source proves the exact identity
[`#DetIndex j τ + E_j = w_j(τ)`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/LineCoordinates.lean#L136-L138).
Using the actual [rounded weights](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/AdmissibleData.lean#L87-L109)
and [their definition](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/AdmissibleData.lean#L126-L131),
the equality and nonnegativity of `E_j` give, without any thick-set
equidistribution hypothesis,

`S_j = T b₁ + (f-T) b₂ + f (j h + h₂ - E_j)`
`    ≤ T b₁ + (f-T) b₂ + f (m h + h₂)`.                 (1)

The equality is over the reals; subtraction on the right is **not**
truncated natural subtraction. In particular `T=0` is allowed.
The [rounding bound](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/Magnitudes.lean#L167-L170)
gives `b₁ ≤ a/x + N₁` and `b₂ ≤ a/x₁ + N₁`. Hence the explicit finite
inequality

`S_j ≤ T a/x + (f-T) a/x₁ + f(N₁ + m h + h₂)`.        (2)

There is also a source-backed estimate avoiding an independent check of
that rounding remainder: for `j ≤ 2m`,
[`log_w_le`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/Weights.lean#L49-L54)
gives `log w_j(τ) ≤ log(nominalWeight τ) + 1/x`. Since `x ≥ 1`, weights
and nominal weights are positive, and `nominalWeight` is `a/x` on
`thick` and `a/x₁` elsewhere, exponentiating yields

`S_j ≤ e a (T/x + (f-T)/x₁)`.                            (2a)

This uses the source's proved scale-dependent estimate; (1) and (2)
themselves do not discard any rounding or gap terms.

### Denominator, norm and common witnesses

The [coordinate lemma](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/LineCoordinates.lean#L245-L251)
chooses a **single** `d,H` for all line choices, matrices and coordinates,
with `d ≤ D_j := 31 m S_j`, integer `0 < H ≤ d^(3d)`, and integral
homogeneous coordinates. The
[squared Weyl norm estimate](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/LineCoordinates.lean#L198-L204)
is `‖y‖² ≤ (G^9)^(31m S_j)`, **not** a bound for the unsquared norm.
Consequently, with `H² ‖y‖²` denoting the squared norm after
denominator scaling,

`H² ‖y‖² ≤ exp(6 D_j log(max(1,D_j)) + 9 D_j log G)`. (3)

For `D_j = 0`, use `max(1,D_j)` in the logarithm and the source convention
`0^0 = 1`, giving zero in the exponent. The multiplicative statement
also covers `y = 0`. This retains the actual `S_j`;
the [verified comparison replay](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/blob/0001aa0e3342935d833a63a3f56ad09422f347cb/extensions/CrystallineSplitComparison.lean#L13-L24)
currently replaces the determinant counts by a uniform bound before
closing the estimate.

The [three kernel suppliers](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/LineArithmetic.lean#L33-L53)
choose the **same** nonzero line scalar for all twists and choices; each
kernel has an `exp(x₁)` norm factor under the stated degree/rank and
untwisted hypotheses
([precise statement](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/MemberKernels.lean#L138-L150)).
The two nested class sums and `chosenGroupOrder²` contribute their
class counts and the square of that scalar to squared norms. The
`lPlusDatum` is a sum over a finite `GL` and contributes its cardinality
([definition](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/LineCoordinates.lean#L166-L183)).
None of these factors may be dropped merely because `S_j` is small.

The gluing map multiplies by `G^loss`, where the **actual**
[`DividedSplitting.loss`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/CartanIntegrality.lean#L17-L20)
is `∑τ (|CarrierIndex| ∑ colsPlus + |SmallIndex| ∑ colsMinus)`.
The first sum is `S_j` by
[`card_detIndex`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/LineCoordinates.lean#L189-L192),
and `|CarrierIndex|=3m`; the second sum is a real additional cost.
The factor is needed for the original
[integrality cancellation](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/CartanIntegrality.lean#L53-L58).
Its squared norm costs `2 loss log G`. The small hook number appears on
the **left** of the
[comparison norm](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/ComparisonForms.lean#L128-L163);
bounding it costs up to `3Z log(max(1,Z))`, with
`Z = f |SmallIndex|² h`, by `colsMinus ≤ h` and
[`hookNumber_le`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/GLn/SchurModule/Hook.lean#L111-L112).
The gluing class counts must be included as well; the pinned uniform
[class bound](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/SizeEstimates.lean#L62-L65)
is `exp(x^29 (1 + log G'))`, with the appropriate level parameter `G'`.

For an auditable **candidate**, define `c = x^29(1 + 2 log G)`,
`O = chosenGroupOrder`, `U = max(1, #GL_(3m)(O_E/ϖ²))`,
`V = max(1, #(MemberIndex j × SmallClasses))`,
`K = smallHookNumber j`, and `L = (splittingV j 1).loss`. A factor-by-factor
replay suggests the following exponent for the desired common witness:

`A_candidate = 6x₁ + 6 log O + 7c + 2 log U + 2 log V`
`              + log K + 2L log G`
`              + 6D_j log(max(1,D_j)) + 9D_j log G`.    (C)

The provisional terms respectively account for three kernels, the
line scalar and comparison stabilizer, two line class sums and three
gluing/target class factors, the `GL` and table sums, the hook and
Cartan loss, and (3). In particular all these are **squared-norm**
costs. This is a proposed finite cap, **not a proved source theorem**:
the exact class-level inclusions, ranks, stabilizer and product-form
norms must be replayed with all quantifiers. The existing `lineScale` is
an opaque choice satisfying the old coarse estimate; it cannot simply
be asserted to satisfy (C). A successful replay must select a new
common scalar while preserving every original integrality and adjoint
property.

The true condition on `g` is `g_i ∈ [exp(B)^10, exp(B)^11]`, **not**
`[exp(B^10), exp(B^11)]`; therefore `20B ≤ log G ≤ 22B`
([data](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/AdmissibleData.lean#L38-L43),
[log bounds](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/Magnitudes.lean#L163-L165)).
If `D_j ≤ G`, combining (2a), (3), `log G ≤ 22B`, and `m² ≤ 4x`
gives the **finite coordinate contribution**

`m (6D_j log(max(1,D_j)) + 9D_j log G)`
`    ≤ 40920 e a B (T + (f-T)x/x₁)`.                     (4)

is only for the coordinate and denominator factors: it is **not** yet a
bound for `m A_G`.

To turn it into the requested comparison result one must bound the
remaining kernel, class, choice, small-hook and gluing terms by a common
`C f m (a/x₁) B`, with constants independent of admissible `D`, and
replay them for the same `c`, `gl`, `A` and all twists. The existing
[`JointComparisonAt`](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/blob/0001aa0e3342935d833a63a3f56ad09422f347cb/extensions/CrystallineJointHeight.lean#L141-L147)
requires the adjoint, testedness, surjectivity and all local integrality
properties **together** with the squared-norm cap. The
[consumer](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/blob/0001aa0e3342935d833a63a3f56ad09422f347cb/extensions/CrystallineSplitRankOne.lean#L51-L56)
then charges `m A_G`. No source theorem found in this audit supplies
the needed sharpened common cap, and (4) alone does not establish
`m A_G ≤ C a B (T + f x/x₁)`.

As an adversarial check, for `T=0` the *existing* supplier's exponent
`2rB₀/B`, after multiplying by `m` and dividing by the desired scale
`a B f x/x₁`, has ratio `2(r/k) B x₁/x`, using
[`B₀ = faB³/(mk)`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Selmer/FitTwists.lean#L249-L250)
and the [budget definition](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/AdmissibleData.lean#L140-L143).
For the abstract arithmetic values `x=16`, `x₁=256`, `b=2^128`,
`m=4`, `r=81`, `k=78`, the ratio exceeds `27648/13`. These values do
**not** satisfy the `Data` scale hypotheses: this is a countermodel
only to reading the coarse cap itself as the desired sharp cap, not to
the desired bound for admissible `Data`. Similarly, a sum of `V`
aligned unit vectors has squared norm `V²`; replacing the corresponding
naive factor by `V` requires a separate Cauchy–Schwarz argument and
its input norm sum. Neither example disproves the source construction.

At fixed [`JoseBrox/GRH_distillation@16b62f13bdcc8694919d9224530a5400df5fe7b6`](https://github.com/JoseBrox/GRH_distillation/blob/16b62f13bdcc8694919d9224530a5400df5fe7b6/notes/lsernau-one-lift-comparison.md#L135-L225),
related finite gluing estimates explicitly retain class counts, the
small hook and common first-factor input. They concern an expanded
construction and do not by themselves prove the compact supplier or
the thick-count asymptotic stated here.

### Validation and remaining work

The following exact arithmetic check of (1)'s inequality and (2) ran in
this follow-up and printed `abstract exact rounded-weight checks: 3960
passed`. It covers `T=0` and `T=f` and several rounding residues; these
toy tuples are **not** constructed admissible `Data`, and the test
does not check (C), the common witness, or the asymptotic claim.

```sh
python3 - <<'PY'
from fractions import Fraction
from math import ceil
n = 0
for f in range(1, 9):
 for T in range(f + 1):
  for x, x1, b, N in [(2, 4, 17, 3), (3, 9, 31, 4), (4, 16, 47, 5)]:
   a = N * ceil(Fraction(x*b, N)); b1 = N * ceil(Fraction(a, x*N)); b2 = N * ceil(Fraction(a, x1*N))
   for m in range(1, 5):
    for j in range(1, m + 1):
     h, h2 = 4, 2
     for E in (0, 1, 2):
      S = T*b1 + (f-T)*b2 + f*(j*h+h2-E)
      assert S <= T*b1+(f-T)*b2+f*(m*h+h2)
      assert S <= T*Fraction(a,x)+(f-T)*Fraction(a,x1)+f*(N+m*h+h2)
      n += 1
print(f'abstract exact rounded-weight checks: {n} passed')
PY
```

`git diff --check` passed. No Lean test, build or kernel check was run in
this follow-up. In particular, proving (C) for a shared supplier,
establishing uniform absorption of all residual terms, and connecting it
to the global family remain open; no new unconditional `O(fa log b)`
claim is made.

## Follow-up: coarse-weight replay and two-log target

**Status: OBSTRUCTED, not disproved.** The current
[`CrystallineSplitComparison.lean`](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/blob/a5d16832423a2a51f58b6511c0f25d9ad43c7f0b/extensions/CrystallineSplitComparison.lean)
is byte-for-byte identical to the file at `a5d16832423a2a51f58b6511c0f25d9ad43c7f0b`.
The existing supplier and witness replay at that revision passed
[run 47581683756](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/actions/runs/47581683756),
including its 14-declaration split axiom audit. This does **not** verify
the new cap below. The earlier thick-sensitive cap is not necessary for
the weaker uniform target in this follow-up.

Put `B = D.logB`, `G = D.gProd`, `W = b₁+b₂+h+mh`,
`F = faB/m`, `D₀ = 31mfW`, and `Z = f |SmallIndex|² h`. The replay's
[`card_detIndex`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/LineCoordinates.lean#L189-L192)
bound gives `S_j ≤ fW`. Its degree `n` and denominator satisfy
`n ≤ D₀`, `n ≤ G` and `0 < H ≤ (n^n)^3`.
The [rounding definitions](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/AdmissibleData.lean#L87-L109)
give the explicit sufficient scale check
`x₁ ≥ x` and `2N₁+(m+1)h ≤ a/x`, which implies `W ≤ 3a/x`.
This finite scale check has **not** been replayed in Lean here.

The denominator and coordinates alone have the exact finite upper
expression

`Q_coord = 6n log(max(1,n)) + 9D₀ log G`.

Since `G ≥ 1`, including the `n=0` case, `log(max(1,n)) ≤ log G`;
the [pinned `g_mem` bound](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/Magnitudes.lean#L163-L165)
then gives `Q_coord ≤ 15D₀ log G ≤ 10230 mfWB`. Moreover the plus-column
part of the gluing loss is `3m S_j`; using `colsMinus ≤ h` gives the
finite bound `loss ≤ 3mfW+Z`, so its squared-norm exponent is at most
`132mfWB + 44ZB`. If `W ≤ 3a/x` and `m² ≤ 4x`, the contributions
proportional to `W` are at most `122760 F` and `1584 F` respectively.
This keeps `log G`; replacing it by `G` would lose this scale.

For a concrete **proposed** full finite replay, let `O` be
`chosenGroupOrder`, let `U = max(1,#GL_(3m)(O_E/ϖ²))`, let
`V = max(1,#(MemberIndex j × SmallClasses))`, let `K` be
`smallHookNumber j`, and let `C_out` and `C_row` be positive upper bounds
for the actual target and row-fixing class counts occurring in
[`normSqAt_comparisonForm_le_divlog`](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/blob/a5d16832423a2a51f58b6511c0f25d9ad43c7f0b/extensions/CrystallineSplitComparison.lean#L170-L202).
Writing `R = #(untwistedModulus 2).ResRing`,
`N = #BigIndex j`, `C_flat` for the flat principal-level class count,
`C_small = #SmallClasses`, and `h' = reducedHalfGap`, the
[definitions of the indices](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/LineCoordinates.lean#L34-L52)
and [`MemberIndex`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/LineCoordinates.lean#L125-L128)
give the exact finite table cardinality
`V = max(1, R^(3mN) C_flat (6m+1)^(2mf h') C_small)`.
The following finite expression displays the candidate squared-norm
cost without replacing the logarithms by their arguments:

```
Q_line = 6x₁ + 4 log O + 4x^30 + 2 log U + Q_coord
Q_glue = 2 log O + log C_out + 2 log C_row + 2 log V
         + log K + 2 loss log G
```

`6x₁` comes from three ordinary-norm kernel bounds squared; `4x^30`
from two line class sums squared using
[`card_stdClasses_le_exp`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/SizeEstimates.lean#L67-L71).
The other factors retain the denominator, `GL`, comparison stabilizer,
class sums, table sum, hook and Cartan loss. The expression is an
**audit target**, not the printed Lean goal or a certified inequality:
the exact class and stabilizer powers and their level/rank side
conditions still need to be checked in the replay. In particular,
`C_out` and `C_row` must bound the actual levels in that proof, uniformly
in the row choice; they are not free assumptions of the desired theorem.

The following explicit sufficient inequalities expose the outstanding
majorizations. After establishing the finite replay with these factors,
one may choose `C_out,C_row ≤ exp(x^29(1+2 log G))` as justified by
the source class-level and rank hypotheses, and prove

```
R_line := 6x₁ + 4 log O + 4x^30 + 2 log U ≤ 100000 F
R_glue := 2 log O + log C_out + 2 log C_row + 2 log V
          + log K + 44ZB ≤ 100000 F
```

along with `W ≤ 3a/x`, `n ≤ G`, and `log G ≤ 22B`. These are **proof
obligations**, not new hypotheses on the requested supplier. If they
and the factor replay hold, then `Q_line+Q_glue ≤ 324344 F`. Since
`B₀=faB³/(mk)` and `k ≤ r`, the requested cap is
`10^6 rB₀/B² = 10^6(r/k)F ≥ 10^6 F`. Thus there is explicit numerical
slack; no stronger thick-set estimate is required for this calculation.
The `100000 F` residual budgets are a proposed convenient split and
have not themselves been proved.

For the existing `exp L * exp L` proof structure, set
`L = 500000 rB₀/B²`. Under those same obligations,
`Q_line ≤ 222760 F ≤ L` and `Q_glue ≤ 101584 F ≤ L`; consequently the
requested comparison exponent would be `2L`. This is a conditional
budget calculation, not a proof of either Lean norm lemma. Multiplying
that exponent by `m` gives `10^6(r/k)faB`; the source bounds
`100m ≤ k` and `r+1=k+m` also give `r/k ≤ 101/100`.

To implement this without changing witnesses, retain the
[line proof](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/blob/a5d16832423a2a51f58b6511c0f25d9ad43c7f0b/extensions/CrystallineSplitComparison.lean#L13-L56)
through its final `grw [d]`, and the comparison proof through its
[`simp [log_mul, ...]`](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/blob/a5d16832423a2a51f58b6511c0f25d9ad43c7f0b/extensions/CrystallineSplitComparison.lean#L170-L197).
Fresh names and a new line-scale choice based on the replay are needed
because `lineScale_divlog` exposes only the old bound. Use
`Data.le_of_hasLogBound` for strictly smaller polynomial residuals only
when its inferred log-exponent inequality is available; cancel the
common factors and handle the weight-linear terms explicitly.
The existing class bound in that replay is already replaced by `exp(b)`
before the final `simp`; using a different class majorant may require
changing that earlier estimate, rather than merely the final tactics.
All adjoint, testedness, surjectivity and all-twist integrality witnesses
must remain those of the same replay.

Validation this follow-up: a Python text comparison printed
`a5 fetched == local: True`. An exact integer test of the two leading
coefficient inequalities for `1 ≤ m ≤ 20` and `1 ≤ x ≤ m²`, filtered by
`m² ≤ 4x`, printed `abstract coefficient checks: 2165 passed`. An earlier
run incorrectly printed a hard-coded count of 3050; the corrected run
counts the iterations. The tests cover only arithmetic coefficients,
not admissible `Data`, residual estimates, or Lean elaboration. `lean`,
`lake` and the local dependency cache are unavailable; no new Lean test,
full build, or axiom audit was run. Fixed-revision related gluing work is
linked above; no novelty or global remainder claim follows.
