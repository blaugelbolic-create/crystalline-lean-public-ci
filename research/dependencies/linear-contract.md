# Common local-to-global witness contract

## Status and scope

This is a dependency ledger for the candidate split chain, not a proof-module
change or a verification of the proposed linear remainder bound. The source
replays discussed below are at repository revision
`d3ceb6edda612ff6b6bf91d09cf9a2274b391f1b`; the mathematical upstream is
`lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207` (`grh-compact`).
The repository's verified baseline and run are
`0001aa0e3342935d833a63a3f56ad09422f347cb` and `47572147406`
([coordination record](/home/runner/work/crystalline-lean-public-ci/crystalline-lean-public-ci/research/STATE.md:4-11)).

**Overall status: AMBIGUOUS / candidate.** The dependency and cost identities
below follow the displayed source signatures. The sharpened local supplier,
linear chain-norm supplier, and combined consumers are source replays, not a
kernel-checked extension of the verified baseline. In particular, this ledger
does not verify `m * remainder ≤ C_P f a log b`, nor turn an upper bound on a
remainder into an absolute big-O statement.

## Witness graph and quantifiers

1. **One scalar and one short-form/index conclusion.**
   [`CrystallineSplitCombined.lean:25-70`](/home/runner/work/crystalline-lean-public-ci/crystalline-lean-public-ci/extensions/CrystallineSplitCombined.lean:25-70)
   defines `combined_short_forms`. Its inputs include one norm provider,
   finite caps for `allowedLoss` and `splitIndexLoss`, a short-column spanning
   condition, and a level-height bound. It selects a single positive rational
   `q` on
   `S₀ := D.nonsplitPrimes ∪ {D.N}` with exponents
   `eₚ := ⌊Aₚ - gₚ⌋`, where
   `Aₚ := D.allowedLoss p` and
   `gₚ := if p ∈ D.nonsplitPrimes then D.gain p else 0`.
   The same `B := (q : ℂ) • D.projectedPoincare` occurs in both conclusions:
   a spanning subset of `D.integralRamified` has the norm bound, and
   all finite translates from that scaled form have `IndexLe`. The scalar
   witness supplies its logarithmic and local p-adic equalities; they must be
   used together, not replaced by unrelated primewise scalars.

2. **Local integrality witnesses.**
   [`columns/CrystallineSplitLocal.lean:11-17,25-92`](/home/runner/work/crystalline-lean-public-ci/crystalline-lean-public-ci/extensions/columns/CrystallineSplitLocal.lean:11-17)
   defines the candidate `Iₚ := D.splitIndexLoss p` and states
   `Data.exists_indexDvd_Bmu_divisible_split`. At an admissible prime and
   integer `β`, its contract is
   ```
   β < gₚ - Aₚ + 1 →
     ∃ l : ℕ, l ≤ Iₚ * finrank ℂ D.Column ∧ ∃ Mₚ,
       IndexDvd integralColumns Mₚ (p ^ l) ∧
       ∀ ϑ Ψ, IsGoodDatum ϑ Ψ → p.Coprime ϑ.levelNorm →
         ∀ φ ∈ Mₚ, φ ∈ D.ramifiedColumns →
           (p : ℂ)^(-β) • Bμ ϑ Ψ φ ∈ integralFormsAt ⊤ 1
   ```
   The common-submodule requirement is the placement of `Mₚ` *outside* the
   twist and datum quantifiers: one `Mₚ` works for every eligible twist and
   good datum at that prime. It is primewise, not necessarily the same
   submodule for distinct primes. For the scalar above choose `βₚ := -eₚ`;
   since `ρₚ := Aₚ - gₚ - eₚ ∈ [0,1)`, this satisfies the strict hypothesis.
   The resulting `p^(-βₚ)` is the scalar's p-factor `p^eₚ`. The use of
   `IndexDvd.sup` in `combined_short_forms` (lines 53-61) is essential for
   combining the primewise submodules into integrality for the one `q`.

3. **One fit family, then one selected row family.**
   `combined_exists_family` ([`CrystallineSplitCombined.lean:72-93`](/home/runner/work/crystalline-lean-public-ci/crystalline-lean-public-ci/extensions/CrystallineSplitCombined.lean:72-93))
   obtains one `θ` and `FitFamilyAtBudget` witness from
   `exists_fitFamily_certified_budget`, then selects a linearly independent
   basis `y` from the image of the same scaled form, finite translate set, and
   spanning short-form family. It carries both
   ```
   (1 - 4 / D.b^2) * D.rowDim ≤ n
   δ ≤ 5 * D.rowDim * log (1 + D.b^2) * K_I
   ```
   and the all-embedding covolume bound. The pinned upstream
   [`FitTwists.lean`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Selmer/FitTwists.lean)
   defines `Data.IsFitFamily`: the same twist family is indexed at every
   prime-adic embedding and its denominator cap is quantified over every
   finite prime set. A different independently selected twist family for
   each prime would not meet this consumer.

4. **Global transfer.**
   [`CrystallineSplitRankOne.lean:240-290,299-334`](/home/runner/work/crystalline-lean-public-ci/crystalline-lean-public-ci/extensions/CrystallineSplitRankOne.lean:240-290)
   shows the signatures consumed by `linked_integral_forms_long` and
   `linked_star_from_split_family`: the same `y`, its rank and `IndexLe`
   witnesses, its all-embedding covolume bound, one fit family, a cap for
   every finite prime set, and comparison data for every lift index. The
   dimension deficit contributes `4 * D.x^99`; the index witness contributes
   `10 * log (1 + D.b^2) * K_I` after the row-dimension normalization.
   `combined_explicit_star`
   ([`CrystallineSplitCombined.lean:96-113`](/home/runner/work/crystalline-lean-public-ci/crystalline-lean-public-ci/extensions/CrystallineSplitCombined.lean:96-113))
   connects this transfer to the common scalar and family.

## Sufficient abstract provider interface

For `S₀ = nonsplitPrimes ∪ {N}`, a sufficient replacement provider must
establish the local contract in item 2 for each `p ∈ S₀`, at
`βₚ = -⌊Aₚ-gₚ⌋`, with the *same* `Aₚ`, `gₚ`, and `Iₚ` used by the scalar
and both finite caps. In addition, it must provide the following joint
invariants:

- one rational `q > 0` whose logarithm is
  `∑ p ∈ S₀, eₚ * log p` and whose p-adic valuations match those exponents
  on all supported primes (zero exponent off support);
- one fit family `θ`, usable for every lift and every embedding, whose
  denominator cap is valid on every finite prime set;
- one spanning integral ramified-column family for the norm conclusion, with
  its norm bound uniform in rows, twists, and archimedean embeddings;
- the primewise `Mₚ` witnesses with the uniform quantifiers above, so the
  local divisibility statements can be combined by `IndexDvd.sup` for the
  *same* scaled form `q • projectedPoincare`;
- one selected linearly independent row family `y` retaining that
  covolume bound and the combined index bound; and
- one comparison supplier for every lift index, with all of its twist,
  adjoint, surjectivity, test-form, and integrality conditions intact.

The candidate local theorem already exposes the per-prime `Iₚ` estimate, but
the end-to-end obligation is the joint composition above. A local estimate
for one twist, separate scalars `qₚ`, separate row families, or submodules
that vary with the twist is insufficient.

## Exact finite accounting

Let
```
S₀ = D.nonsplitPrimes ∪ {D.N}
Aₚ = D.allowedLoss p
Iₚ = D.splitIndexLoss p
gₚ = if p ∈ D.nonsplitPrimes then D.gain p else 0
eₚ = ⌊Aₚ - gₚ⌋
ρₚ = Aₚ - gₚ - eₚ
K_A = ∑ p ∈ S₀, Aₚ * log p
K_I = ∑ p ∈ S₀, Iₚ * log p.
```
`CrystallineSplitMain.lean:22-56` proves these caps are supported on `S₀`.
`Iₚ` is `splitMarkedIndex` at nonsplit primes, the separate `4*m*f*b`
allowance at `N`, and zero elsewhere
([`CrystallineSplitLocal.lean:11-17`](/home/runner/work/crystalline-lean-public-ci/crystalline-lean-public-ci/extensions/columns/CrystallineSplitLocal.lean:11-17)).
The marked-index expression already contains `jetCeil p`.

The scalar floor and the gain term in `ChainNormAt` combine exactly as
```
2 * log q + 2 * ∑ p ∈ D.nonsplitPrimes, D.gain p * log p
  = 2 * ∑ p ∈ S₀, (eₚ + gₚ) * log p
  = 2 * K_A - 2 * ∑ p ∈ S₀, ρₚ * log p.
```
Here `0 ≤ ρₚ < 1`. Thus the floor's exact rounding term is a favorable
finite rebate, not a new positive cost. The ordinary candidate cap discards
that rebate and uses `2*K_A`; retaining it is legitimate only when the exact
logarithmic scalar identity is supplied. The `Int.ceil_lt_add_one` conversion
in the local index proof and the `jetCeil` contribution in `Iₚ` are separate
from this scalar-floor identity. Do not silently add an extra “one per prime”
index reserve: the provider must prove the strict local threshold and its
index estimate as stated.

For a finite set `E` of certified primes, write
```
Δ_E = ∑ p ∈ E,
  4 * D.f * (loss D p - certifiedLoss D p) * log p
R_E = factRowCap D - Δ_E.
```
`certified_fact_budget_subtract`
([`CrystallineDirectCap.lean:50-97`](/home/runner/work/crystalline-lean-public-ci/crystalline-lean-public-ci/extensions/CrystallineDirectCap.lean:50-97))
transfers this saving to the denominator cap for every finite prime set;
its union argument permits overlap between `E` and `S₀`. No disjointness
assumption is needed, and `Δ_E` is not part of `Aₚ` or `Iₚ`.

Consequently, the exact floor-retaining version of the candidate global
finite cost has the form
```
linkedTheoremCCost D R_E A_G
  + C + L_s + L_l + 5 * D.x^99
  + 2 * ∑ p ∈ S₀, (Aₚ - ρₚ) * log p
  + 10 * log (1 + D.b^2) * ∑ p ∈ S₀, Iₚ * log p.
```
Without using the floor rebate, replace the penultimate term by `2*K_A`.
The `5*x^99` is the `x^99` in the common length cost plus the separate
`4*x^99` dimension-deficit term; counting either twice is incorrect.
At present the source theorem is stated with the capped version
`combinedLengthCost D C K_A L_s L_l + 4*x^99 + 10*log(1+b^2)*K_I`
([`CrystallineSplitCombined.lean:21-22,100-104`](/home/runner/work/crystalline-lean-public-ci/crystalline-lean-public-ci/extensions/CrystallineSplitCombined.lean:21-22)).
The exact floor rebate is an accounting refinement conditional on preserving
the scalar equality through that proof, not a separately verified theorem.
If the proposed linear chain-norm and div-log comparison suppliers are both
accepted, substitute `C = 200 * D.f * D.a * D.logB` and
`A_G = 2 * (D.r * D.B₀ / D.logB)` in this expression. The finite prime terms
remain exactly those displayed; they are not absorbed into either supplier.

### Preserve comparison, rank-one, and certified savings

`JointComparisonAt j A_G` ([`CrystallineJointHeight.lean:141-151`](/home/runner/work/crystalline-lean-public-ci/crystalline-lean-public-ci/extensions/CrystallineJointHeight.lean:141-151))
keeps one common surjection and adjoint relation while quantifying the lift
maps over all twists. The original comparison value is `2 * (r * B₀)`.
The div-log replay proposes `A_G = 2 * (r * B₀ / logB)`
([`CrystallineSplitComparison.lean:233-275`](/home/runner/work/crystalline-lean-public-ci/crystalline-lean-public-ci/extensions/CrystallineSplitComparison.lean:233-275));
it is a candidate supplier, not a replacement assumption to build into the
local contract.

The rank-one term remains
`linkedRankOneCost D = min D.B₀ (linkedRankOneRaw D)`, with
`linkedRankOneRaw D = log chosenGroupOrder + f*(8*r*log gProd + 8)`
([`CrystallineSplitRankOne.lean:9-13,51-56`](/home/runner/work/crystalline-lean-public-ci/crystalline-lean-public-ci/extensions/CrystallineSplitRankOne.lean:9-13)).
The exact algebraic comparison in
[`CrystallineSplitCombined.lean:117-128`](/home/runner/work/crystalline-lean-public-ci/crystalline-lean-public-ci/extensions/CrystallineSplitCombined.lean:117-128)
separates the retained improvements:
```
m * (A_G - A_G')
+ m * k * (B₀ - linkedRankOneCost)
+ m * (r + k) * Δ
+ (budget - C).
```
Here `Δ` reduces the fit-family cap from `R` to `R-Δ`; for the finite
certified saving above, `Δ = Δ_E`. This identity is bookkeeping only: it
does not prove sharper providers exist. The gain is already combined with
the scalar floor in `2*∑(Aₚ-ρₚ)` (or bounded by `2*K_A`); adding it once more
as a cost double-counts it. The comparison parameter, rank-one substitution,
and certified row-budget saving affect distinct inputs and must remain
visible.

## Obligations, adversarial checks, and validation status

- Check floor boundaries at integral and nonintegral `Aₚ-gₚ`, especially
  `p=N` where `gₚ=0`, and verify `βₚ=-eₚ` satisfies the strict inequality.
- Check the local witness for unserved nonsplit primes: `Iₚ` is charged in
  the coarse cap even where the actual witness can have exponent zero.
- Verify primewise `IndexDvd.sup` uses one `Mₚ` for all twists and that the
  resulting `IndexLe` belongs to the same `y` used in the covolume bound.
- Verify the fit cap and comparison hypotheses hold for every finite prime
  set and every lift index, not only the support or one selected twist.
- Keep `E` and `S₀` arbitrary and possibly overlapping; rely on the finite
  union transfer, not an unstated disjointness assumption.
- The pinned upstream witness source is
  [`FitTwists.lean`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Selmer/FitTwists.lean)
  and the denominator source is
  [`DenominatorBound.lean`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Selmer/DenominatorBound.lean).
  No novelty comparison against the related works listed in
  `research/STATE.md:20` is claimed here.

This change is documentation-only. No Lean build or test was run: the
checkout has no local `lakefile`/toolchain, and the task explicitly excludes
proof-module edits and expensive builds. The relevant baseline status remains
the recorded run `47572147406`; the separate candidate failure recorded in
`research/STATE.md:4-11` is not evidence for or against the mathematics of
this interface. The requested linear remainder inequality remains
**INSUFFICIENT** on the evidence recorded here.
