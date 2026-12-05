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
