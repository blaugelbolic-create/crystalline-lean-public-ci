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
   for each `N`-adic embedding, the submodule `S = F^-(ϱ+1)
   (integralFormsAt Column (diagPointN 0))`, intersected with the integral
   columns as required by `IndexDvd`, has an index exponent at most
   `4M * dim(Column)`. The proof uses the actual tableau sum `t(inr ())`
   and the exponent `t(inr ()) * (ϱ+2)` before its final coarse estimate.
   The same `S` works for all twists and good data; only the scalar `t`
   may depend on the twist. Intersect with `ramifiedColumns` where used;
   do not replace that hypothesis by all columns. It is the range of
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
