# Adversarial checks for the split-depth bound

These are finite arithmetic checks, not Lean proof checks. The reproducible
script is [`test_split_depth_bounds.py`](test_split_depth_bounds.py); it was
run with:

```
python research/alternatives/test_split_depth_bounds.py
```

It tests the three-bin decomposition against actual prime sums, using
`Cθ=log 4`, the constant in pinned mathlib's
`Chebyshev.theta_le_log4_mul_x` theorem
([revision `56a0058`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/NumberTheory/Chebyshev.lean)).
For a prime subset rather than all primes, these sums only overestimate the
served-prime contribution. The script checked:

```
m=4, x1=40: bins=(1, 1, 10), depth=4.64871549<=25.0575115,
  p^(-2j)=0.230071269<=1.95566526, 1/p=2.51038243<=5.53926112
m=64, x1=500: bins=(4, 14, 77), depth=32.3739433<=157.169032,
  p^(-2j)=0.0137215814<=0.0955398179, 1/p=4.94448996<=9.0406645
m=1024, x1=5000: bins=(11, 161, 497), depth=89.4576411<=455.326532,
  p^(-2j)=0.000776109561<=0.00555421892, 1/p=7.20087632<=12.2327252
depth endpoints/counterexample: (64,64)->1; (8,64)->2; (7,64)->3;
  (13,2^20)->6
jet counterexample without scale: y=0.347826087, ceil(y)=1>y
jet scale check: x1<=2*m*f*a makes ceil(y)<=2*y for p<x1
```

The structural adversarial checks are:

1. **Depth varies substantially below `√m`.** Since `j_p` is the least
   exponent with `m≤p^j` (upstream
   [`LiveSum.lean`, lines 41–42](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Curve/LiveSum.lean#L41-L42)),
   `m=2^20,p=13` gives `j_p=6`. A proof that replaces all low-range `j_p²`
   by `4` is false. This is a structural numerical test, not a claim that
   `13` is served for a particular admissible datum.
2. **Endpoint assignment is exact.** At `m=64`, `p=m` has depth 1 and
   belongs to the high bin; `p=√m=8` has depth 2 and belongs to the low bin;
   `p=7` has depth 3. Treating the middle range as closed at either
   endpoint changes its depth assertion.
3. **The ceiling's additive unit cannot be omitted without a scale
   hypothesis.** At `m=f=a=1,p=23`, `y=2mfa/p=2/23` and `ceil(y)=1>y`.
   With `x₁≤2mfa` and `p<x₁`, one has `y>1` and hence
   `ceil(y)≤y+1≤2y`. This tests the exact distinction between bounds (4)
   and (5) in the derivation.
4. **An absolute `O(1)` does not follow from the theta premise.** For any
   nonempty served support, the exact `m*f*x^40` summand contributes at
   least `m*f*x^40*log p` at each served prime. The premise `(Θ)` bounds
   prime mass but does not neutralize this parameter factor. This is a
   counterexample to the inference from `(Θ)` alone, not an assertion that
   any particular fixed prime is served in the pinned arithmetic data.

The numerical tests check instances and endpoint/counterexample arithmetic;
they do not prove the finite inequalities for all parameters, establish
which primes are served, or verify the extension's Lean witness/global
provider. The general derivation and the additional pinned scale argument
are in [`split-depth-marked-index.md`](split-depth-marked-index.md).
