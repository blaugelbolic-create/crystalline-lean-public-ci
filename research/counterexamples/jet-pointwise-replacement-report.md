# Falsification report: finite pointwise replacement for `jetExponent`

## Result

**Status: INSUFFICIENT** for the proposed replacement as phrased. The
geometric treatment of the `x^60` error is valid only for error terms already
proved to have source-side decay. For every prime `p≥2`,
\[
\sum_{1\le e\le L} \frac{\Delta}{p^e}\le \frac{\Delta}{p-1}\le\Delta,
\qquad \Delta=x^{60}.
\]
Thus two separately established `Delta/p^e` errors cost at most `2 Delta`
over any finite positive-exponent cutoff. This does **not** bound the combined
`(a/x+Delta)/p^e` contribution by `2 Delta`: the `a/x` summand remains and
must be paid by a separate source term/reserve. More importantly, the
displayed `couplingCount` minima have a source argument divided by `p^e` and
an unscaled target argument. A target-side `Delta` perturbation need not
decay as `Delta/p^e`; the exact min countermodel below refutes that proposed
pointwise step from the low-column bounds alone. The ramified `e=0` term is
also not in this geometric sum and is genuinely negative. The infinite
`localAsk` tail past the finite jet cutoff vanishes if one proves the source
scale condition `N≥x₁` (and `x≥1`); absent that condition, exact rational
counterexamples have positive tails.

These findings concern arithmetic implications and missing hypotheses, not a
counterexample to an admissible `Data P` or to the pinned theorem. No Lean
verification/build was run. No claim of independence from shared model biases
is made.

## Original definitions and dependency route

The pinned source is
`lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207`.

* `Data.localAsk` sums only `e>0` and only odd `e` or `p=d`, with coefficient
  \(\omega_p=(1-\chi_K(p))/2\) and positive part
  \((y/p^e-\mathrm{nominalWeight}((-p^e)\sigma))^+\)
  ([`LiveSum.lean:17-20`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Curve/LiveSum.lean#L17-L20)).
  `gain` includes top asks and `k` forced asks (lines 22-28).
* `couplingCount` is exactly
  \[
  \min(t_\sigma/p^e,r_{\sigma'}+t_{\sigma'})
     +r_\sigma/p^e+\min(B_\sigma/p^e,B_{\sigma'}),
  \]
  with only the source-side terms explicitly divided by \(p^e\)
  ([`LiveSum.lean:67-73`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Curve/LiveSum.lean#L67-L73)).
* `jetExponent` instead sums over `e ≤ p.log N` with filter
  `Odd e ∨ p=d`, without a displayed `0<e` guard
  ([`JetExponentBound.lean:113-118`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/JetExponentBound.lean#L113-L118)).
  The original `le_jetExponent` proof chooses \(u=a/(pm)\), subtracts
  `4*u` at each finite exponent in the summand construction, adds the two
  infinite `localAsk` sums and a top/`ev` reserve, and then handles
  `e=0` separately in the remaining pointwise proof
  ([`JetExponentBound.lean:165-204`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/JetExponentBound.lean#L165-L204)).
  Its hypothesis is specifically `IsSmallNonsplit p`, so it concerns inert
  and ramified primes below `x₁`, not split primes or the other prime cases
  in the global local-statement routing.
* The stated placewise column/box errors are at most
  \(\Delta=x^{60}\), not already a proven `Delta/p^e` estimate
  ([`JetExponentBound.lean:153-163`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/JetExponentBound.lean#L153-L163)).
  In a `min(A/p^e,B)` term, the first input's perturbation scales by
  `p^-e` but the target perturbation in `B` does not. The generic
  Lipschitz bound is therefore at best `Delta`, not `Delta/p^e`.
  Exact countermodel: `p=2`, `e=3`, source `A=80`, target changes from
  `B=5` to `B=6=5+Delta`, where `Delta=1`. Then `min(A/p^e,B)` changes
  from `5` to `6`, exceeding `Delta/p^e=1/8`. This has the same source/target orientation
  as `couplingCount`; it is not asserted to be realized by a full `Data`
  witness. To recover geometric decay, prove that target-side errors are
  nonbinding (or themselves decay) using the actual orbit/column structure.
  The source theorem does not state that sharper pointwise lemma; it uses
  the coarse `4u` route.

## Exact tests of the proposed accounting

The executable checks are in
[`test_jet_pointwise_replacement.py`](test_jet_pointwise_replacement.py).
All quantities are `fractions.Fraction`; these are arithmetic surrogates, not
Lean `Data` instances.

1. **The `Delta`-only geometric part works.** Since `p≥2`,
   \(\sum_{e=1}^L p^{-e}\le1\); two such errors sum to at most `2 Delta`.
   This is independent of parity and remains true for the ramified positive
   exponents. It excludes `e=0`. But it applies only after a source-side
   `Delta/p^e` estimate has actually been proved; `lowColumns_lowBoxes_bounds`
   alone provides unscaled errors.
2. **Target-side minimum error does not have geometric decay.** For
   `p=2,e=3`, source `A=80`, and target increasing `5→6`, the exact
   `min(A/p^e,B)` change is `1`, not at most `1/8`. As the target side of
   each `couplingCount` minimum is unscaled, the proposed geometric
   pointwise error is not implied by the displayed `lowColumns`/`lowBoxes`
   inequalities. A structural nonbinding/orbit argument is a missing
   hypothesis or proof obligation.
3. **The full claimed error does not collapse to `2 Delta`.** At `p=2`,
   `L=2`, `Delta=1`, and `a/x=100`, the exact sum of
   `(a/x+Delta)/p^e` is \(101(1/2+1/4)=303/4>2\). Even after removing `e=1`,
   the ramified `e=2,3` sum is \(101(1/4+1/8)=303/8>2\).
   Therefore the `a/x` portion needs a quantitatively matched reserve or
   cancellation; `e=1` removal alone does not establish a `2 Delta` bound.
4. **Marked reserve mismatch is an explicit obligation.** The lower bound
   in `le_jetExponent` supplies
   \(\omega_p\,\#(\mathrm{tops}\cap ev)\,a/x₁\)
   ([`JetExponentBound.lean:165-170`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/JetExponentBound.lean#L165-L170)).
   The full-mark estimate likewise returns only
   `#(tops ∩ evenPlaces Λ) * a/x₁` in addition to `loss/m`
   ([`JetExponentBound.lean:206-221`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/JetExponentBound.lean#L206-L221)).
   These statements do not by themselves pay an arbitrary
   `(a/x)/p^e` term; `x₁` is the thin-place denominator while `x` is the
   thick-place denominator (`AdmissibleData.lean:129-134`). A replacement
   must show that its actual `e=1` subtraction is bounded by the reserve
   for precisely the same top/marked set, and separately dispose of all
   higher `a/x` terms.
5. **Ramified \(e=0\) is a separate negative contribution.** At `p=d=2`,
   the finite filter includes `e=0`, while the local ask does not. A
   height-one toy with `couplingCount=1` gives coefficient
   \((\chi-1)/2=-1/2\). It cannot be absorbed into the positive-exponent
   geometric estimate; the source proof explicitly branches on `e=0`
   ([`JetExponentBound.lean:192-204`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/JetExponentBound.lean#L192-L204)).
6. **The localAsk tail can vanish, but only after a source-scale lemma.**
   Let \(L=\lfloor\log_pN\rfloor\). For `e>L`, \(p^e>N\). If `N≥x₁`,
   `x≥1`, `nominalWeight≥a/x₁`, and the asks have `y≤a` (top asks) or
   `y≤a/x` (forced asks), then
   \[
   y/p^e\le a/p^e<a/x₁\le
   \mathrm{nominalWeight}((-p^e)\sigma),
   \]
   so every omitted positive part is zero. The nominal-weight case uses
   `p^e>N≥x₁≥x₁/x`. The source definitions give
   `a=roundUp(xb)≥xb` and tops include the identity; the scale assumptions
   make `b` much larger than `x₁`, suggesting `N≥a≥x₁`, but the exact
   `N≥x₁` bound must be stated and carried into the replacement proof.
   The bare finite cutoff does not imply it: for `p=2,N=4,x₁=32`, the
   omitted `e=3` term in a zero-target model with `y=32` is positive.
   More generally, absent vanishing the exact crude tail is at most
   \(\omega_p y\,p^{-(L+1)}/(1-1/p)\); for inert primes parity can improve
   this, but does not make it zero.

## Collision and rounding obligations

* For any prime, if all collisions have `e≥o`, the pinned bound is
  `collisionSum ≤ 2fa/p^o`
  ([`JetExponentBound.lean:120-144`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/JetExponentBound.lean#L120-L144)).
  `IsCollision` itself requires `e>0`; its source lemma says collisions
  imply `p≠d`, odd `e`, and `o₀(p)|e` (same lines). In the short case, the
  generic `o=1` estimate gives `m*collisionSum≤2mfa/p`, paid by
  `loss=f logB²(a/p)m` when `logB²≥2`. In the nonshort unserved inert
  case, an odd order `o₀≤ceilLogM` would make the prime served; otherwise
  collisions have `e≥ceilLogM+1`, and \(m≤p^{ceilLogM}\) gives
  `m*collisionSum≤2fa/p`, again paid when `logB²≥2`. The pinned proof uses
  exactly these branches and source hypotheses
  ([`LiveSum.lean:34-57`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Curve/LiveSum.lean#L34-L57),
  [`JetExponentBound.lean:135-144`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/JetExponentBound.lean#L135-L144)).
  This supports the original unserved collision fallback; it does not pay
  a newly introduced `a/x` truncation error unless that error is shown to be
  exactly of collision form.
  At ramified `p=d`, the collision implication `p≠d` forces the collision
  sum to vanish, but it does not remove the `e=0` finite-jet term. The
  short-prime condition is the congruence `p≡±1 (mod m)`, not merely a
  small-prime condition: both `p=m−1` and `p=m+1` are short whenever those
  values are prime. The executable tests include both boundaries.
* The original local statement quantifies over integer `β` with
  `β < gain - allowedLoss + 1`, then needs a gauge exponent
  `c≤-β` ([`LocalStatement.lean:280-307`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/LocalStatement.lean#L280-L307)).
  The generic implication `β<G-L+1 ⇒ c≤-β` is false even for integer `β`
  if all that is known is `c=L-G`: `G=5/2,L=1,β=2` satisfies the premise
  but `-3/2≤-2` fails. **This does not falsify the pinned rounding step.**
  On its nonsplit branch, the source defines `allowedLoss=3*loss`
  ([`SizeEstimates.lean:81-84`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/SizeEstimates.lean#L81-L84))
  and proves `1≤loss` via `D.le_loss` and the scale bound
  ([`JetExponentBound.lean:30`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/JetExponentBound.lean#L30),
  [`LocalStatement.lean:297-298`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/LocalStatement.lean#L297-L298)).
  The source gauge exponents are at most `2*loss-gain` in the marked
  branch (the two separate terms are `2*loss-gain` and `loss-gain`) and
  `2*loss-gain` in the unserved branch (`m*collisionSum≤loss` plus `loss`).
  Thus, writing `L=loss≥1`, its premise gives
  \[
  \beta<G-3L+1\le G-2L,
  \]
  which implies `2L-G≤-β`, as required. The `p=N` and zero-allowance
  branches are split separately in lines 292-307; do not transfer the
  generic countermodel to those branches. The executable suite contains
  both the false generic implication and the source-specific slack check.

## Executed tests and limits

Command:

```text
python3 research/counterexamples/test_jet_pointwise_replacement.py -v
```

The exact command result is: **15 tests run, all passed**. These tests are
exact-rational countermodels and conditional arithmetic checks, not a Lean
proof or a test of admissible `Data`. No Lean check or full build was run,
and no theorem, CI, or pinned-source file was changed.

## Pinned source references

* [`LiveSum.lean`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Curve/LiveSum.lean#L17-L100)
* [`AdmissibleData.lean`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/AdmissibleData.lean#L100-L143)
* [`AdmissibleData.lean` scale assumptions](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/AdmissibleData.lean#L36-L55)
* [`JetExponentBound.lean`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/JetExponentBound.lean#L113-L221)
* [`SizeEstimates.lean` allowed loss](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/SizeEstimates.lean#L81-L103)
* [`LocalStatement.lean`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/LocalStatement.lean#L280-L307)
