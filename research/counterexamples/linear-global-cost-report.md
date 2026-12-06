# Adversarial report: proposed linear global cost

## Follow-up correction: support-sensitive index replacement

The ramified-prime obstruction described later in this report applies to the
older all-nonsplit `splitIndexLoss`, not to the replacement
\(I(p)=0\) at unserved \(p\ne N\). In particular, \(p=d\) is unserved and
has index exponent zero under that replacement. The support-sensitive
weighted index sum is \(O_P(fa)\) under `Data.scale`: split at
\(\sqrt m,m\), use \(\vartheta(t)=\sum_{p\le t}\log p=O(t)\) for the
\(p>m\) tail, and use the pinned bounds \(k\gg e^{5\log x}\),
\(m\ll e^{(\log x)/2}\), \(f\ll_P x^{11}(\log b)^{1/5}\),
\(a\ge xb\), and \(\log x_1\le(\log b)/10^6\) for the remaining terms.
The detailed source-scale calculation and its exact-rational boundary tests
are recorded in `linear-cost.md` and `linear_cost_arithmetic.py`.

This only repairs the index-cost objection. The checked-out consumer still
uses the coarse `splitGaugeCap` based on `allowedLoss=3*loss` at nonsplit
primes, and pinned `le_jetExponent` only states the coarser
\(f(\log b)^2a/(pm)\) gauge loss. A sharper joint gauge/IndexDvd proof must
retain the finite \(e\le\lfloor\log_p M_j\rfloor\) cutoff, the negative
\(e=0,p=d\) contribution, actual \(p^{-e}\) coupling decay, and the marked
reserve. No actual remainder counterexample has been found.

The original detailed audit below records the earlier all-nonsplit proposal.
Its repeated-\(x^{40}\) concern is superseded for the support-sensitive
candidate by the scale estimate above and in `linear-cost.md`; it is not a
separate obstruction to the replacement.

## Result and scope

**Status: INSUFFICIENT** for the proposed global claim; **OBSTRUCTED** as a
verified Lean result. I found several exact rational counterexamples to
intermediate implications if they are used without their stated source
conditions. They are counterexamples to arithmetic surrogates or to missing
assumptions—not counterexamples to an admissible `Data P` instance or to the
upstream kernel-checked theorem. No independence from shared model biases is
claimed.

I read `AGENTS.md` and `research/STATE.md`. The pinned upstream is
`lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207`; the verified
baseline is `blaugelbolic-create/crystalline-lean-public-ci@0001aa0e...`.
The experimental source discussed here is commit
`17a9fd4fc4a45e58bf81420f411434101c908290` (not the checked-out `HEAD`).
I did not access `.github/agents`.

The upstream defines `budget = f*a*(logB)^3`, not a linear budget
(`src/New/Data/AdmissibleData.lean:141-143`). Its original local theorem
retains all primes/twists and gives `IndexDvd` with exponent at most
`allowedLoss(p)*dim` (`src/New/Columns/LocalStatement.lean:280-307`).
The original all-conjugates bound has the explicit `+ D.budget` term
(`LocalStatement.lean:198-226`). The experimental norm replay claims the
stronger `+200*f*a*logB` at
`extensions/CrystallineSplitNorm.lean:11-43`, but is not a verified source
theorem.

## Reconstructed dependency chain

1. `Data.localAsk` is the weighted positive-part series over **positive**
   exponents `e` with `e` odd or `p=d`;
   `forcedPart` sums these asks; `gain` multiplies top asks plus the forced
   contribution by `m`
   (`src/New/Curve/LiveSum.lean:17-28`). `loss` is
   `f*(logB)^2*(a/p)` with an extra factor `m` at short primes
   (`LiveSum.lean:34-39`).
2. `collisionSum` is an infinite sum over positive-exponent collisions with
   both ends outside `ev`; `couplingCount` is the sum of two minima plus the
   middle `r` term (`LiveSum.lean:59-73`). The finite `jetExponent` instead
   sums `e ≤ p.log N` with filter `Odd e ∨ p=d`, and does **not** put
   `0<e` in that displayed filter (`src/New/Columns/JetExponentBound.lean:
   113-118`). Its `le_jetExponent` bound carries a separate collision term
   and top/even-place reserve (`JetExponentBound.lean:165-204`).
3. Full marks eliminate the collision sum only outside the even places;
   the marked low-column reserve is bounded using `loss/m` plus an explicit
   `#(tops ∩ evenPlaces)*a/x1` term
   (`JetExponentBound.lean:146-151,206-221`; `LocalStatement.lean:252-276`).
   Mark exponents satisfy `sum_{l∈Λ} A_l ≤ a*f` and `#Λ≤f` in the
   experimental replay (`extensions/columns/CrystallineSplitLocal.lean:
   29-37`); this controls mark mass, not the per-prime finite remainder.
4. The candidate local cost is
   `m*(128*a*f*logB/(m*p) + f*(jetCeil/x^14 + x^40))`
   for every nonsplit prime, including unserved ones
   (`extensions/columns/CrystallineSplitLocal.lean:11-17`).
   Its finite cap sums `splitIndexLoss(p)*log p` over the nonsplit set and
   `N` (`extensions/CrystallineSplitMain.lean:22-26,43-56`).
5. The common finite consumer still assumes a chain norm, finite gauge and
   index caps, short-form spanning and a level-height bound. It yields the
   right side containing `linkedTheoremCCost`, `x^99` and
   `10*log(1+b^2)*splitIndexCap`—not `C_P*f*a*log b`
   (`extensions/CrystallineSplitCombined.lean:21-36,95-113`).
   The comparison supplier is common across twists, but its norm is a
   **squared** norm with `smallHookNumber` and exponent
   `2*r*B0/logB` (`extensions/CrystallineSplitComparison.lean:167-171,
   233-258,273-289`). The comparison proof also retains class-count and
   gluing terms; the proposed chain-norm improvement alone does not remove
   those (`CrystallineSplitComparison.lean:104-125,177-180`).

## Prime regimes and witness routing

The original all-prime theorem splits into (i) `p` in `nonsplitPrimes`, where
the proof chooses a served/full marked set or the unserved collision fallback;
(ii) `p=N`, where it uses the Fourier-operator index witness; and (iii) all
remaining primes, where it uses the integral-column witness of exponent zero
(`src/New/Columns/LocalStatement.lean:292-307`). The experimental routing has
the same shape (`extensions/columns/CrystallineSplitLocal.lean:75-92`):
first the nonsplit case, then `N`, then zero-index fallback. Its reserve
`splitIndexLoss` is defined by this prime partition at lines 11-17; the
nonsplit clause takes priority, so proving the `N` cost requires the source
separation assumptions on `N` and the small-prime interval.

The candidate Fourier supplier is a separate lemma with
`k*e ≤ (ϱ+2)*f*a*finrank` and an `N^e` index witness
(`extensions/CrystallineSplitLinear.lean:16-19`). It must be checked against
the original Fourier theorem and the exact `p=N` exponent cap, not inferred
from the nonsplit marked-prime arithmetic. In particular, the CI failure at
candidate line 19 is not evidence that the bound is false.

## Exact adversarial findings

All calculations below are over `Fraction` in the executable file. They
evaluate source-defined arithmetic in simplified toy states; none assert that
the toy is realized by a `Data P`.

* **`e=0` at `p=d` is a real boundary mismatch.** For `p=d=2`, `N=4`, and
  one height-one source/target, the displayed jet filter retains `e=0`;
  `couplingCount=1`; its jet coefficient is `(chi-1)/2=-1/2`. In contrast,
  `localAsk` and `IsCollision` require `0<e`, so both discard `e=0`.
  This requires the special `e=0` case treated in
  `JetExponentBound.lean:192-204`; an odd-exponent-only or collision-only
  rewrite is not valid.
* **`e=1` cancellation is local, not the whole infinite ask.** In the inert
  zero-weight toy at `p=3`, the `e=1` ask is `1/3`; the `e=1` coupling term
  with coefficient `-1` is `-1/3`. The full ask is `3/8`, leaving a positive
  higher-power tail `1/24`. At `p=d=2`, the analogous `e=1` terms cancel
  (`1/4-1/4=0`) but the higher powers leave `1/4`.
* **Finite truncation is not an identity with the infinite local series.**
  At inert `p=3`, `N=9`, the `e≤floor(log_p N)=2` ask is `1/3`, while the
  full ask is `3/8`, with exact tail `1/24`. At `p=d=2`, `N=4`, full ask
  `1/2` minus terms through `e=2` leaves `1/8`. `le_jetExponent` must pay
  for these tails; they cannot be silently discarded.
* **`p≥m` does not mean “not short”.** With `m=6,p=7`, `p≥m` but
  `m | p-1`, so this is short and `ceilLogM=1`. Any branch that applies the
  nonshort served-prime argument from `p≥m` alone omits a hypothesis.
* **The source-style `+1` threshold does not imply the needed real
  inequality absent integrality.** Let `gain=5/2`, `loss=1`, `β=2`.
  Then `β < gain-loss+1` holds (`2<5/2`), while
  `loss-gain≤-β` fails (`-3/2≤-2` is false). The stronger candidate
  `linear_rounding_buffer` uses `exponent < gain-(loss+1)+1`, i.e.
  `exponent<gain-loss`, which is sufficient
  (`CrystallineSplitLinear.lean:154-157`). This is a missing-assumption
  counterexample to the weaker generic implication, not a proof that the
  original Lean theorem is false; check whether its integer/floor facts
  establish the stronger premise in every branch. Notably, the candidate
  local theorem still states the weaker `β < gain-allowedLoss+1` at
  `CrystallineSplitLocal.lean:65-70`, while its helper asks for
  `c≤-β` at line 72. This is a concrete obligation for that replay, not an
  assertion that a checked Lean theorem is unsound.
* **The candidate index reserve has a repeated `x^40` term.** Its exact
  formula contributes at least `m*f*x^40` per marked nonsplit prime after
  summing mark cardinality, and the finite cap adds these terms over primes.
  For `m=6,f=2,x=2`, that is at least `12*2^40` per prime. The `a*f` mass
  bound does not bound the number of primes or remove this additive charge.
  No source relation reducing this to `C_P*f*a*log b` is included in the
  candidate cap.
* **Thick and thin weights cannot be conflated.** With `a=1,p=2,y=1`,
  thick `x=2` gives `(1/2-1/2)^+=0`, while thin `x1=3` gives
  `(1/2-1/3)^+=1/6`; `nominalWeight` explicitly branches this way
  (`AdmissibleData.lean:129-139`).
* **Prime-power weights and logarithmic multiplicities matter.** The
  source identity is `primeSum = Σ_p 2*localAsk*log p` over primes with a
  finite support condition (`SizeEstimates.lean:27-39`). For inert `p=3`,
  `2*localAsk=3/4 = Σ_{e odd}(1-(-1)^e)/3^e`; for ramified `p=d=2`,
  `2*localAsk=1 = Σ_{e≥1}1/2^e`. Truncating to `e=1` loses positive mass.
  Any prime-only surrogate must keep these weights and the source's
  `U≥ceil(x1)` support hypothesis.
* **Simultaneous twists are a quantifier requirement.** The original local
  statement has one `S` before `∀ϑ Ψ` (`LocalStatement.lean:285-288`).
  Candidate replay preserves that order (`CrystallineSplitLocal.lean:
  65-70`). The executable two-twist witness example has a witness for each
  twist separately but no common witness; replacing `∃S ∀twist` by
  `∀twist ∃S` is not valid.
* **Squared comparison norms retain a factor 2.** The comparison input is
  `smallHookNumber*normSqAt ≤ exp(A_G)*Σ normSq`, not a bound for an
  unsquared norm. From a norm exponent `1`, the square has exponent `2`.
  Dropping the factor is false. Current `comparison_divlog` correctly keeps
  `2*r*B0/logB`; the source does not show that `r*B0/logB` suffices.
* **Comparison costs remain downstream.** The fixed powers `x^99` and
  `x^999` are negligible relative to `f*a*log b` under the pinned
  `Data.scale` and `a≥xb`; they are not independent asymptotic obstructions.
  The class counts, hook factor, and glued forms still require their own
  uniform source-derived bounds (citations above).

The elementary candidate lemmas `linear_min_error`, `linear_box_error`, and
`linear_rounding_buffer` are not themselves falsified by the control case.
The specific rounded implication above only refutes replacing their stronger
rounding premise by the weaker original-style `+1` premise without an
integrality condition.

## Verification actually run

Command:

```text
python3 research/counterexamples/test_linear_cost_surrogates.py -v
```

Result: **18 tests run, 18 passed**. They are exact-rational surrogate tests,
not a Lean build, proof checker, or source theorem test. No Lean test was run
in this session. The first run of the same 18 cases produced 2 harness
failures because the helper computed the weight `1/2` as a Python float;
the helper was changed to `Fraction`, then the final run passed all 18.
The first run ended `FAILED (failures=2)`; the corrected run ended `Ran 18
tests ... OK`.
Per `research/STATE.md`, the experimental CI run
`47578081653` failed elaboration at `CrystallineSplitLinear.lean` lines 19,
120 and 126; the state file explicitly classifies those as proof/elaboration
failures, not mathematical counterexamples. The prior 11 modules passed in
that run, but this does not verify the new claims.

## Strongest falsification and next tests

Strongest exact counterexample to a proposed intermediate inference:
`gain=5/2, loss=1, β=2` refutes the weak `β<gain-loss+1 ⇒
loss-gain≤-β` implication. Strongest source-structure objection to the
global linear conclusion in the checked-out consumer is its coarse
`splitGaugeCap`/`allowedLoss` charge. The support-sensitive index replacement
removes the old \(p=d\) index obstruction and its weighted sum is linear as
shown above; the \(x^{40}\), \(x^{99}\), and \(x^{999}\) terms are negligible
under `Data.scale`. The remaining gauge refinement and uniform bounds for
class counts, hook factors, and gluing are still unproved.

Before asserting the global conclusion, run Lean checks that retain original
definitions and witnesses and test, separately:

1. the `p=d,e=0` jet term against the positive-exponent `localAsk` and
   collision definitions;
2. `e=1` cancellation plus the complete `e>1` tail, both inert and `p=d`;
3. the finite `p.log N` coupling sum against the infinite local-ask tail;
4. `p=m±1`, `p=m`, and both served/nonserved cases with exact ceil/floor
   boundaries;
5. the full `splitIndexLoss*log p` sum, including repeated `x^40` and
   `jetCeil` reserves, over all eligible primes;
6. simultaneous-twist common-witness order, comparison norm squares, hook
   and class-count exponents, the actual gluing witnesses, and thick-place
   weights;
7. the full consumer with `x^99`, `x^999`, and all comparison/lift costs,
   under explicit source-derived parameter assumptions and uniformity.

No theorem, CI, or pinned source file was modified. Only this report and its
test script were added.

## Pinned source links

* [Upstream `LiveSum.lean`, pinned commit](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Curve/LiveSum.lean#L17-L73)
* [Upstream `JetExponentBound.lean`, pinned commit](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/JetExponentBound.lean#L113-L221)
* [Upstream `LocalStatement.lean`, pinned commit](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/LocalStatement.lean#L198-L307)
* [Upstream `AdmissibleData.lean`, pinned commit](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/AdmissibleData.lean#L129-L151)
* [Upstream `SizeEstimates.lean`, pinned commit](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/SizeEstimates.lean#L23-L103)
* [Candidate `CrystallineSplitLinear.lean`](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/blob/17a9fd4fc4a45e58bf81420f411434101c908290/extensions/CrystallineSplitLinear.lean#L16-L19)
* [Candidate `CrystallineSplitLocal.lean`](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/blob/17a9fd4fc4a45e58bf81420f411434101c908290/extensions/columns/CrystallineSplitLocal.lean#L11-L92)
* [Candidate `CrystallineSplitNorm.lean`](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/blob/17a9fd4fc4a45e58bf81420f411434101c908290/extensions/CrystallineSplitNorm.lean#L11-L43)
* [Candidate `CrystallineSplitCombined.lean`](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/blob/17a9fd4fc4a45e58bf81420f411434101c908290/extensions/CrystallineSplitCombined.lean#L21-L113)
* [Candidate `CrystallineSplitComparison.lean`](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/blob/17a9fd4fc4a45e58bf81420f411434101c908290/extensions/CrystallineSplitComparison.lean#L104-L180)
* [Candidate `CrystallineJointHeight.lean`](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/blob/17a9fd4fc4a45e58bf81420f411434101c908290/extensions/CrystallineJointHeight.lean#L13-L21)
