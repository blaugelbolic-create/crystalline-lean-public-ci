# Source check: depth-split theta bound

## Result

**No counterexample found; the displayed finite majorant follows from the
pinned source definitions, provided the inherited admissible-data hypotheses
are kept explicit.** This is a source-level argument plus executable
exact-rational checks, **not** Lean elaboration, kernel verification, or
verification of a `C*f*a*log b` asymptotic bound.

The original definitions checked were:

- [`CrystallineSplitDepthLocal.lean` at b342, lines 14–24](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/blob/b342f7138769b22d42ba34a5be842125f8127add/extensions/CrystallineSplitDepthLocal.lean#L14-L24):
  `splitDepthMarkedIndex` has coefficients `2*m*f*a` and `m*f`; its
  denominator terms are `p^(2*ceilLogM p)` and `k*p`; `splitDepthIndexLoss`
  uses the `N` branch first, the marked expression only for served
  nonsplit primes, and zero otherwise.
- Pinned [`LiveSum.lean` at upstream commit
  72fead102f663d5c7a407964a13dc0cf9d977207, lines 30–57](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Curve/LiveSum.lean#L30-L57):
  `ceilLogM p = p.clog m`, `jetCeil p = ceil(2*m*f*a/p)`, and `IsServed`
  requires `ceilLogM p ≥ o₀ p` with `o₀ p` odd and positive. The corresponding
  nonsplit-prime definition is in pinned
  [`SizeEstimates.lean`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/SizeEstimates.lean)
  and restricts to primes below `x₁`.
- Pinned [`AdmissibleData.lean`, lines 29–34 and 51–55](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/AdmissibleData.lean#L29-L55)
  gives `m = 2^(e+1)` and `x₁ = exp(logX₁)`. Pinned
  [`Magnitudes.lean`, lines 195–197](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/Magnitudes.lean#L195-L197)
  supplies `k_pos`; the scale hypotheses at `AdmissibleData.lean` lines
  29–34 make `x₁ > 1`. The b342 local
  witness proof itself records `p < x₁` for nonsplit primes and `x₁ ≤ N`
  at [lines 91–96](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/blob/b342f7138769b22d42ba34a5be842125f8127add/extensions/CrystallineSplitDepthLocal.lean#L91-L96).

## Derivation and coefficient audit

For a served nonsplit prime put `j = ceilLogM(p)`. Since it is prime,
`p ≥ 2`; since `m = 2^(e+1)`, `m ≥ 2` and
`R = ceil(log₂ m) = e+1 ≥ 1`. The definition of `clog` gives
`m ≤ p^j`, while the positive odd order in `IsServed` gives `j ≥ 1`.
Also `p ≥ 2` implies `p^R ≥ 2^R = m`; minimality of `clog` therefore gives
`j ≤ R`.

All bases are positive and `k > 0`. Taking reciprocals and the positive
`j`-th root gives
```
1/p^(2*j) ≤ 1/m^2,     1/p ≤ 1/m^(1/j).
```
The natural ceiling in the pinned `jetCeil` definition obeys
```
jetCeil(p) = ceil(2*m*f*a/p)
           ≤ 2*m*f*a/p + 1
           ≤ 2*m*f*a/m^(1/j) + 1.
```
Substitution into the source formula, term-by-term and without changing
either prefactor, gives exactly
```
c_j = 2*m*f*a * (m^(-2) + j^2/(k*m^(1/j)))
      + m*f * (x^(-14) * (2*m*f*a/m^(1/j) + 1) + x^40).
```
In particular, the `j²` remains in the second denominator term, the `k`
remains in that term only, and the `x^40` term is not dropped or absorbed.
No coefficient or exponent correction was found.

## Support and theta audit

The support is the disjoint decomposition
```
S₀ = {N} ∪ (served nonsplit primes).
```
Indeed, `splitDepthIndexLoss` is zero for unserved nonsplit primes and
outside the nonsplit set except at `N`. A nonsplit prime has `p < x₁`, while
`x₁ ≤ N`, so `N` is not in the nonsplit set; the `N` branch contributes
exactly `((ϱ+2)*f*a/k)*log N`. The served primes partition disjointly into
the sets `T_j`, `1 ≤ j ≤ R`. Each lies below `x₁`, hence also in the wider
prime cutoff `p ≤ x₁`. As `c_j ≥ 0`,
```
K_depth(D)
 ≤ ((ϱ+2)*f*a/k)*log N + ∑_{j=1}^R c_j*Θ_j
 ≤ ((ϱ+2)*f*a/k)*log N + Θ(x₁)*max_{1≤j≤R} c_j.
```
For `x₁ ≥ 1`, there are at most `x₁` positive integers `≤x₁`, and each
prime summand satisfies `0 ≤ log p ≤ log x₁`; therefore
`Θ(x₁) ≤ x₁*log x₁`. This is a finite counting/monotonicity bound, not a
Chebyshev estimate or PNT input.

## Boundary cases and corrections to state

- **`m=1`:** the displayed maximum would be over an empty range because
  `R=0`; moreover a positive odd order cannot be `≤ ceilLogM(p)=0`, so there
  are no served primes. This is not an admissible-data counterexample:
  `m_pow` enforces `m=2^(e+1)`, hence `m≥2`. The report/ledger should retain
  that hypothesis rather than present the maximum formula as valid for
  arbitrary `m`.
- **`p=1` and `p<2`:** not prime, so `p≥2` is available on precisely the
  support where `ceilLogM` is used. The prime `p=2` is included in the
  checks and causes no boundary loss.
- **`k=0` or `x≤0`:** excluded by pinned `k_pos` and
  `x=exp(logX)>0` (the `x` definition is at `AdmissibleData.lean` lines
  51–55).
  Positivity is necessary for the denominators and monotonic reciprocal
  steps.
- **`x₁` at a prime boundary:** nonsplit support uses strict `p<x₁`;
  using `p≤x₁` in `Θ(x₁)` only enlarges the support. If `x₁=N`, the prime
  `N` is still not in nonsplit support and is counted only in the explicit
  `N` branch.
- The source result is a **finite bound**, not the desired linear
  asymptotic estimate: `x^40` and the dependence of `x₁,m,k` remain.

Thus the ledger's displayed finite theta inequality is mathematically
correct under the source's admissible-data assumptions. It should not be
described as kernel-verified, and it does not establish a bound of the form
`C*f*a*log b`.

## Executable checks

Run from the repository root:
```
python3 research/counterexamples/test_depth_theta_bound.py
```
Result on 2026-12-06:
```
PASS: 35640 exact-rational local parameter rows; 117 support/theta cutoff cases; 3 domain-edge groups; 0 counterexamples.
```
The local checks use the exact source formula and exact `Fraction`
arithmetic. To avoid floating-point evaluation of `m^(1/j)`, they set
`q=ceil(m^(1/j))`; then `q≤p`, and the tested rational majorant with `q` is
no larger than the stated real `c_j`. The support checks exercise strict
`p<x₁`, the `N`-branch precedence, the served/unserved split, depth
partition, and the wider `p≤x₁` cutoff.

The first test run failed at the support dictionary comparison because the
test representation omitted explicit zero-valued unserved-prime entries.
Adding those zeros made both sides represent the same source-level function;
the rerun above passed. This was a test-harness representation issue, not a
mathematical counterexample. No Lean command was run.
