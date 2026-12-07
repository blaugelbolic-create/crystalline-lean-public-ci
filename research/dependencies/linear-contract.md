# Common local-to-global witness contract

## Status and scope

This is a dependency ledger, a source-level finite theta majorant, and a
record of the generic proof replay. The mathematical upstream is
`lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207` (`grh-compact`).
The repository's verified baseline and run are
`0001aa0e3342935d833a63a3f56ad09422f347cb` and `47572147406`
([research state](../STATE.md#L4-L11)).

**Overall status: AMBIGUOUS / asymptotic inference insufficient.** Run
47572147406 successfully built and axiom-audited the existing local split
provider, linear chain-norm, combined, comparison, and global consumer
modules. Run 47578081653 repeated the 11 prior module checks successfully
and failed only the new `CrystallineSplitLinear` module; see
[research state](../STATE.md#L4-L11). The b342/e53 generic provider replay and
depth adapter later built and their declarations passed the recorded axiom
audit in run 47590059292; that overall workflow run still concluded failure,
as detailed below. The new theta majorant here is an elementary source-level
derivation, not a Lean theorem. None of these finite-cost results verifies
`m * remainder ≤ C_P f a log b` as a linear asymptotic bound, nor turns a
one-sided upper bound on a remainder into an absolute big-O statement.

## Witness graph and quantifiers

1. **One scalar and one short-form/index conclusion.**
   [`CrystallineSplitCombined.lean`](../../extensions/CrystallineSplitCombined.lean#L25-L70)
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
   [`columns/CrystallineSplitLocal.lean`](../../extensions/columns/CrystallineSplitLocal.lean#L11-L17)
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
   `combined_exists_family` ([`CrystallineSplitCombined.lean`](../../extensions/CrystallineSplitCombined.lean#L72-L93))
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
   [`CrystallineSplitRankOne.lean`](../../extensions/CrystallineSplitRankOne.lean#L240-L290)
   shows the signatures consumed by `linked_integral_forms_long` and
   `linked_star_from_split_family`: the same `y`, its rank and `IndexLe`
   witnesses, its all-embedding covolume bound, one fit family, a cap for
   every finite prime set, and comparison data for every lift index. The
   dimension deficit contributes `4 * D.x^99`; the index witness contributes
   `10 * log (1 + D.b^2) * K_I` after the row-dimension normalization.
   `combined_explicit_star`
   ([`CrystallineSplitCombined.lean`](../../extensions/CrystallineSplitCombined.lean#L96-L113))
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

The follow-on candidate
[`CrystallineSplitDepthProvider.lean`](../../extensions/CrystallineSplitDepthProvider.lean)
adapts `Data.exists_indexDvd_Bmu_divisible_depth` from
[`CrystallineSplitDepthLocal.lean` at b342f7138769b22d42ba34a5be842125f8127add](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/blob/b342f7138769b22d42ba34a5be842125f8127add/extensions/CrystallineSplitDepthLocal.lean)
to the provider's `witness` field. It defines the exact finite cap
`∑ p ∈ S₀, splitDepthIndexLoss(p) * log p`, proves the arbitrary-finite-set
cap from support and nonnegativity, and specializes the global theorem
without assuming the old `splitIndexCap`. The adapter is a source candidate,
not an elaborated theorem.

The new candidate replay,
[`CrystallineSplitProvider.lean`](../../extensions/CrystallineSplitProvider.lean),
packages the per-prime estimate as `JointLocalProvider D A I`. Its
`provider_short_forms`, `provider_exists_family`, and `provider_explicit_star`
replay the existing chain with one scalar and the same selected family; the
last theorem retains the old comparison, rank-one, and certified-row-budget
inputs. `provider_explicit_star_original` specializes it to the existing
`allowedLoss` and `splitIndexLoss` suppliers and caps. This module has not
been elaborated, so these are candidate signatures, not verified Lean
results.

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
[`CrystallineSplitMain.lean`](../../extensions/CrystallineSplitMain.lean#L22-L56) proves these caps are supported on `S₀`.
`Iₚ` is `splitMarkedIndex` at nonsplit primes, the separate `4*m*f*b`
allowance at `N`, and zero elsewhere
([`CrystallineSplitLocal.lean`](../../extensions/columns/CrystallineSplitLocal.lean#L11-L17)).
The marked-index expression already contains `jetCeil p`.
The support-sensitive depth replay instead uses zero at unserved nonsplit
primes and the depth-sensitive marked and level-prime bounds at served
primes and `N` ([`CrystallineSplitDepthLocal.lean` at b342](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/blob/b342f7138769b22d42ba34a5be842125f8127add/extensions/CrystallineSplitDepthLocal.lean)).
Its finite cost is the sum displayed by the depth adapter, not `K_I` from
the old cap.
The generic `I : ℕ → ℝ` is a prime-by-prime provider budget, including at
`p = D.N`; it does not assert that `I(D.N) = ceil(3*m*f*b)`. The pinned
`TwistedHeckeType.lean` gauge estimate has exponent `3*m*f*b`, whereas the
available `LiftCharacters.lean` Fourier-operator index estimate is
`4*m*f*b*finrank`. Thus the requested `N`-level `ceil(3*m*f*b)` index bound
is a separate unproved obligation, not a consequence of the gauge estimate.
The original specialization keeps the existing `4*m*f*b` index allowance.

### Depth-split theta bound for the finite index cost

The verified finite endpoint uses the exact support sum
```
K_depth(D) = ∑ p ∈ S₀, splitDepthIndexLoss(p) * log p.
```
There is a direct elementary majorant which does not replace the local
witness or assume a prime number theorem. Let
```
T_j = {p ∈ D.nonsplitPrimes | D.IsServed p ∧ D.ceilLogM(p) = j}
Θ_j = ∑ p ∈ T_j, log p
Θ(X) = ∑ p prime, p ≤ X, log p
R = ⌈log₂ m⌉.
```
At a served nonsplit prime, `p < x₁`, `j = ceilLogM(p) ≥ 1`, and the
definition of `ceilLogM` gives `m ≤ p^j`. Hence `j ≤ R`,
`p^(-2*j) ≤ m^(-2)`, `p^(-1) ≤ m^(-1/j)`, and
`jetCeil(p) ≤ 2*m*f*a/p + 1 ≤ 2*m*f*a/m^(1/j) + 1`.
Substitution into the exact `splitDepthMarkedIndex` formula yields
```
c_j = 2*m*f*a * (m^(-2) + j^2/(k*m^(1/j)))
      + m*f * (x^(-14) * (2*m*f*a/m^(1/j) + 1) + x^40)

K_depth(D) ≤ ((varrho + 2)*f*a/k) * log N
             + ∑_{j=1}^R c_j * Θ_j
           ≤ ((varrho + 2)*f*a/k) * log N
             + Θ(x₁) * max_{1≤j≤R} c_j
           ≤ ((varrho + 2)*f*a/k) * log N
             + x₁*log(x₁) * max_{1≤j≤R} c_j.
```
The final inequality is the elementary bound `Θ(X) ≤ X log X`: there are
at most `X` positive integers at most `X`, and each summand is at most
`log X`. The first inequality retains the precise served-prime/depth split;
the later theta bounds deliberately forget some support information. These
are source-level elementary inequalities from the pinned definitions of
`splitDepthIndexLoss`, `splitDepthMarkedIndex`, `ceilLogM`, and `jetCeil`
([depth local replay at b342](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/blob/b342f7138769b22d42ba34a5be842125f8127add/extensions/CrystallineSplitDepthLocal.lean#L13-L31);
pinned upstream [`LiveSum.lean`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Curve/LiveSum.lean)).
This estimate has not been added as a Lean theorem or checked by the kernel.
No analytic estimate such as `Θ(X) = O(X)` is needed for the displayed crude
bound; any sharper Chebyshev/PNT input would be a separate, explicitly
unformalized premise. The bound is not by itself a `C*f*a*log b` estimate:
the `x^40` term and the parameter dependence of `x₁`, `m`, and `k` remain.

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
([`CrystallineDirectCap.lean`](../../extensions/CrystallineDirectCap.lean#L50-L97))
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
([`CrystallineSplitCombined.lean`](../../extensions/CrystallineSplitCombined.lean#L21-L22))
and its explicit global theorem ([same file](../../extensions/CrystallineSplitCombined.lean#L96-L113)).
The exact floor rebate is an accounting refinement conditional on preserving
the scalar equality through that proof, not a separately verified theorem.
If the proposed linear chain-norm and div-log comparison suppliers are both
accepted, substitute `C = 200 * D.f * D.a * D.logB` and
`A_G = 2 * (D.r * D.B₀ / D.logB)` in this expression. The finite prime terms
remain exactly those displayed; they are not absorbed into either supplier.

### Preserve comparison, rank-one, and certified savings

`JointComparisonAt j A_G` ([`CrystallineJointHeight.lean`](../../extensions/CrystallineJointHeight.lean#L141-L151))
keeps one common surjection and adjoint relation while quantifying the lift
maps over all twists. The original comparison value is `2 * (r * B₀)`.
The div-log replay proposes `A_G = 2 * (r * B₀ / logB)`
([`CrystallineSplitComparison.lean`](../../extensions/CrystallineSplitComparison.lean#L233-L275));
it is a candidate supplier, not a replacement assumption to build into the
local contract.

The rank-one term remains
`linkedRankOneCost D = min D.B₀ (linkedRankOneRaw D)`, with
`linkedRankOneRaw D = log chosenGroupOrder + f*(8*r*log gProd + 8)`
([`CrystallineSplitRankOne.lean`](../../extensions/CrystallineSplitRankOne.lean#L9-L13)).
The exact algebraic comparison in
[`CrystallineSplitCombined.lean`](../../extensions/CrystallineSplitCombined.lean#L117-L128)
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
- For unserved nonsplit primes, distinguish the source proof's zero-exponent
  branch from the coarse `splitIndexLoss` cap. The generic provider accepts
  arbitrary `Iₚ` and its local existential can use exponent zero, but the
  current structure does not require that branch or expose a sharper
  unserved-prime estimate as a separate field. Strengthening that contract
  while proving the original specialization remains an obligation.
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
  [research state](../STATE.md#L20) is claimed here.

The baseline and earlier linear-module history remain recorded in
[research state](../STATE.md#L4-L11). The first provider build
`47583125867` failed on the reserved field name `local`; commit b342 changed
that projection to `witness`. At integration commit e53c654, run
`47590059292` reports `New.Selmer.CrystallineSplitDepthProvider PASS` and
its independent axiom audit lists `split_depth_local_provider`,
`splitDepthIndexCap_bound`, and `provider_explicit_star_depth` with only
`propext`, `Classical.choice`, and `Quot.sound`. The overall run nevertheless
has conclusion `failure` at verification step 14; the available failed-job
log shows the depth-provider pass and does not expose a distinct cause for
the step's nonzero exit. Do not describe the overall workflow as successful.

The setup workflow `47590129656` on main (`56989a5`) succeeded: it restored
the public cache and built 9862 targets. Its setup applies to Actions runners,
not this checkout. Here, `lean --version` and `lake --version` both report
that no default toolchain is configured; `research/check-lean.sh` and
`upstream/grh-compact/.lake` are absent. Therefore no targeted local build
was run. The explicit theta majorant above is a source-level derivation, not
a Lean theorem or CI-tested analytic estimate. The requested linear
remainder inequality remains **INSUFFICIENT** on the evidence recorded here.
