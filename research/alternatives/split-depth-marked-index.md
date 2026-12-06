# Finite bounds for the split-depth marked-index cost

**Scope/status.** This is an independent source-level derivation for the exact
`splitDepthMarkedIndex` and `splitDepthIndexLoss` expressions in
`CrystallineSplitDepthLocal.lean` at extension commit
[`1986adf`](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/blob/1986adf/extensions/CrystallineSplitDepthLocal.lean#L14-L24),
using the mathematical definitions in
[`grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207`](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact).
No Lean source or verified proof was changed, and no Lean build was run.
This note proves a finite upper bound conditional only on the stated
Chebyshev premise and scale hypotheses. The separate asymptotic conclusion
below additionally uses the pinned admissible-data regime. It is not a
novelty claim.

## 1. Start with the exact construction

Write
```
j_p := D.ceilLogM p
    = p.clog D.m,
J_p := D.jetCeil p
    = ⌈2*m*f*a/p⌉₊.
```
The upstream definitions say that `j_p` is the least natural number with
`m ≤ p^j`, that `J_p` is the displayed ceiling, and that a served prime is
non-split, not short, and has odd order at most `j_p`
([`LiveSum.lean`, lines 41–57](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Curve/LiveSum.lean#L41-L57)).
The extension's exact local index allowance is
```
I_p = 2*m*f*a * (p^(-2*j_p) + j_p^2/(k*p))
      + m*f * (x^(-14)*J_p + x^40).
```
At `p=N` the definition instead uses `(ϱ+2)*f*a/k`, and it is zero
off the stated support
([extension `1986adf`, lines 14–24](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/blob/1986adf/extensions/CrystallineSplitDepthLocal.lean#L14-L24)).

Let
```
T := {p ∈ D.nonsplitPrimes | D.IsServed p},
Θ(X) := ∑_{p prime, p≤X} log p,
K_depth := ∑_{p∈D.nonsplitPrimes ∪ {N}} splitDepthIndexLoss(p)*log p.
```
By the upstream definition of `nonsplitPrimes`, every `p∈T` is prime and
`p<x₁`
([`SizeEstimates.lean`, lines 18–20](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/SizeEstimates.lean#L18-L20)).
The exact finite identity is therefore
```
K_depth = ((ϱ+2)*f*a/k)*log N
          + ∑_{p∈T} I_p*log p,
```
provided `N∉D.nonsplitPrimes`; the pinned data have `x₁≤N`, so this
disjointness follows from `p<x₁`
([`IndexTypes.lean`, lines 143–170](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Seesaw/IndexTypes.lean#L143-L170)).

## 2. Finite theta lemmas and the three depth ranges

Assume explicitly that
```
Θ(X) ≤ Cθ*X   for every real X≥2, with Cθ≥0.                 (Θ)
```
For the pinned mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`
(the `mathlib` revision in the upstream `lake-manifest.json`),
`Chebyshev.theta_le_log4_mul_x` supplies (Θ) with `Cθ=log 4`; this is the
unconditional Chebyshev bound, not a prime number theorem. See the pinned
[Mathlib `Chebyshev.lean`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/NumberTheory/Chebyshev.lean)
and the theorem name `Chebyshev.theta_le_log4_mul_x`.

Two elementary consequences of (Θ), used below, are:
```
∑_{u≤p<v} log(p)/p ≤ Cθ*(1+log(v/u))                  (2≤u≤v),
∑_{p≥u} log(p)/p^α ≤ 2*Cθ*u^(1-α)/(1-2^(1-α))        (u≥2, α>1).
```
The first follows by partial summation on the interval, using its theta
function bounded by `Cθ*t`; the second follows by summing dyadic intervals
`[2^r*u,2^(r+1)*u)`. Both also hold when the prime sum is restricted to `T`.

For the following explicit bound assume
```
m≥4,  x₁≥m,  k>0,  x>0,  a,f>0,  N≥x₁,
```
and use natural logarithms. Partition `T` into
```
T_H = {p∈T : m≤p<x₁},
T_M = {p∈T : √m<p<m},
T_L = {p∈T : p≤√m}.
```
The endpoints matter: `p=m` is in the high range, and `p=√m` (when it
is prime) is in the low range. From the least-exponent definition,
`j_p=1` on `T_H`, `j_p=2` on `T_M`, and `p^{j_p}≥m` on `T_L`.

Put
```
R := floor(log₂ √m),
J_r := ceil(log(m)/(r*log 2))   (1≤r≤R),
Q_L := 2*Cθ * ∑_{r=1}^R J_r²,
Q := Cθ*(1+log(x₁/m))
     + 4*Cθ*(1+(log m)/2)
     + Q_L,
W := Cθ*(1+log(x₁/2)).
```
Then the following are finite inequalities:
```
∑_{p∈T_H} log(p)/p^(2*j_p) ≤ 4*Cθ/m,
∑_{p∈T_M} log(p)/p^(2*j_p) ≤ (16/7)*Cθ/m^(3/2),
∑_{p∈T_L} log(p)/p^(2*j_p) ≤ Cθ/m^(3/2),              (1)

∑_{p∈T} j_p²*log(p)/p ≤ Q,                             (2)
∑_{p∈T} log(p)/p ≤ W.                                  (3)
```
For (1), the high range uses `j=1` and the dyadic `α=2` estimate; the
middle range uses `j=2` and the `α=4` estimate starting at `√m`; the low
range uses `p^(2*j_p)≥m²` and `Θ(√m)≤Cθ√m`. For (2), partial summation
gives the high- and middle-range terms. In the low range, split into
`[2^r,2^(r+1))`: there `j_p≤J_r` and
`∑ log(p)/p ≤ 2*Cθ`, giving the displayed finite sum. Inequality (3) is
partial summation on `[2,x₁)`.

No uniform `j_p≤2` bound was used in the low range. In fact, for
`m=2^20`, `p=13` one has `p≤√m` and `j_p=6`.

## 3. The ceiling term: general and source-scale bounds

Without a scale condition, the exact safe bound is
```
J_p ≤ 2*m*f*a/p + 1,
∑_{p∈T} J_p*log p ≤ 2*m*f*a*W + Cθ*x₁.                 (4)
```
The `+1` is necessary in general; it must not be silently dropped.

For the pinned admissible data, the stronger condition
```
x₁ ≤ 2*m*f*a                                               (S_jet)
```
does hold. Indeed, `a=roundUp(x*b)≥x*b` by
[`Data/Magnitudes.lean`, lines 167–177](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/Magnitudes.lean#L167-L177);
the scale assumptions give `x≥1` and `b≥x₁` (the data store `x`, `x₁`,
and `b` as exponentials of `logX`, `logX₁`, and `logB`, while
`logB≥10⁶*logX₁`:
[`AdmissibleData.lean`, lines 25–32, 51–58](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/AdmissibleData.lean#L25-L58)).
Also `m,f≥1` in the admissible setting. Thus for every `p∈T`,
`y=2*m*f*a/p≥1`, and `ceil(y)≤y+1≤2y`. Consequently
```
J_p ≤ 4*m*f*a/p,
∑_{p∈T} J_p*log p ≤ 4*m*f*a*W.                          (5)
```
This is the useful scale-sensitive jet estimate. The additive term in (4)
remains mandatory if `(S_jet)` is not assumed.

## 4. Resulting exact finite cost bound

Substituting (1)–(3) and (5) into the exact index formula gives, under
`(Θ)` and `(S_jet)`:
```
K_depth ≤ ((ϱ+2)*f*a/k)*log N
  + 2*m*f*a*Cθ*(4/m + (23/7)/m^(3/2))
  + (2*m*f*a/k)*Q
  + (4*m²*f²*a/x^14)*W
  + m*f*x^40*Cθ*x₁.                                      (6)
```
The constants are finite and explicit. In particular, the `s²/(k*p)`
contribution is exactly the `(2*m*f*a/k)*Q` term with `s=j_p`; the
`jetCeil` contribution is the fourth term. If `(S_jet)` is unavailable,
replace the fourth term by
```
(m*f/x^14)*(2*m*f*a*W + Cθ*x₁).
```
No assumption about the number or distribution of served primes was made
beyond their being a subset of primes below `x₁`.

For clarity, a sufficient, explicit criterion for `K_depth≤C*f*a*L`,
where `L:=log b>0`, is
```
(ϱ+2)*log N/(k*L)
+ Cθ*(8 + 46/(7*√m))/L
+ 2*m*Q/(k*L)
+ 4*m*f*W/(x^14*L)
+ Cθ*m*x^40*x₁/(a*L) ≤ C.                              (7)
```
Thus Chebyshev alone is not an `O(1)` conclusion: (7), or comparable
parameter bounds, is also needed. It also distinguishes an absolute
`O(1)` claim from a normalized `O(f*a*log b)` claim.

## 5. Original data regime and the asymptotic that is actually supported

The pinned admissible-data definition has
```
m∈[exp(logX/2),2*exp(logX/2)],
r∈[exp(5*logX),3*exp(5*logX)],
k=r+1-m,
s=22*(e+1) when m=2^(e+1),
logX₁≥10⁶*logX,   logB≥10⁶*logX₁.
```
These are source hypotheses, not optional simplifications
([`AdmissibleData.lean`, lines 25–34](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/AdmissibleData.lean#L25-L34)).
For the particular eventual data from `DataExist`, fixed
`0<ε<1/100` gives
```
x→∞,  m=Θ(√x),  k=Θ(x^5),
log x₁=x^(ε/6),  L=log b=x^ε,
a≥x*b,  log N≤30*m*L.
```
The last level bound is pinned at
[`IndexTypes.lean`, lines 154–170](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Seesaw/IndexTypes.lean#L154-L170).
The level reserve uses `ϱ=floor(m/2)-1`
([same file, lines 251–253](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Seesaw/IndexTypes.lean#L251-L253)).
Finally
`f=numInfPlaces(E)=towerDeg(s)*φ(N₀)`,
`towerDeg(s)=3^(floor(log₃s)+5)*2^s`, and `2^s=m^22`
([`Different.lean`, lines 39–44, 166–170](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/Different.lean#L39-L44);
the `towerDeg` formula is also used in `Data/Magnitudes.lean`).
For fixed upstream `P`, this gives `f=O_P(m^22 log m)=O_P(x^11 log x)`.

Under these exact scales and the fixed Chebyshev constant:
```
Q = O(Cθ*(log²m + log x₁)),      W=O(Cθ*log x₁),
```
so the terms in (7) are, respectively,
```
O(m²/k)=O(x^-4),
O(1/L),
O(m*(log²m+log x₁)/(k*L)),
O_P(m*f*log x₁/(x^14*L)),
O(m*x^40*x₁/(a*L)).
```
The last term is at most
`O(m*x^39*x₁/(b*L))`; with
`b=exp(x^ε)` and `x₁=exp(x^(ε/6))` it tends to zero despite the explicit
`x^40`. The jet term tends to zero using
`f=O_P(x^11 log x)` and `ε<1/100`; the `j_p²/(k*p)` term tends to zero
using `k=Θ(x^5)`. The level term tends to zero because
`ϱ=O(m)` and `logN≤30mL`. Therefore the source-level finite cap satisfies
```
K_depth = o(f*a*log b)
```
along this fixed-`P`, fixed-`ε` eventual-data regime, conditional on `(Θ)`.
This is a normalized statement, not an absolute `O(1)` bound. It does not
assert that the extension's local witness theorem or its global replay has
been kernel-checked.

## 6. Witness and global-consumer caveat

The depth-local witness puts one common integral submodule outside the twist
and datum quantifiers; the same marked set is used to establish the local
index budget. The provider then sums that exact `splitDepthIndexLoss` on
`nonsplitPrimes∪{N}`. The candidate global adapter multiplies the cap by
`10*log(1+b²)` in `provider_explicit_star_depth`
([extension `1986adf`, `CrystallineSplitDepthLocal.lean`, lines 31–38](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/blob/1986adf/extensions/CrystallineSplitDepthLocal.lean#L31-L38);
provider source at repository commit
[`6fdb69e`](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/blob/6fdb69ee7bace8fbbdb74112fecab1f56fea0bdb/extensions/CrystallineSplitDepthProvider.lean#L36-L67)).
Consequently (6) alone is not a substitute for the common witness, and even
`K_depth=o(f*a*log b)` feeds a term of order
`o(f*a*(log b)²)` into that candidate global inequality. One cannot silently
drop the global logarithmic multiplier or swap independently chosen
primewise witnesses.

## 7. Pinned comparison and novelty limit

The closest checked analytic comparator is the unconditional
`Chebyshev.theta_le_log4_mul_x` theorem in the exact mathlib revision pinned
by upstream; it supplies precisely `(Θ)` and no stronger information is
needed for (6). The upstream
[`SizeEstimates.lean`, lines 37–39 and 72–87](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/SizeEstimates.lean#L37-L39)
has a harmonic estimate for its *different* `allowedLoss` budget. That result
does not bound the new `j_p²/p` or `jetCeil` terms. Searches for the exact
identifier/formula did not establish an independent published result; this
source-level comparison is not evidence of novelty.

## 8. Caveats

- The extension definition and witness are the assigned pinned candidate,
  not part of the verified upstream theorem. This derivation does not edit
  or certify either proof.
- The Chebyshev hypothesis must hold for every `X≥2`; if one uses a
  different `Cθ`, it must be a fixed constant in the regime under discussion.
- The finite derivation uses `m≥4`, `x₁≥m`, and `k>0`. For smaller `m` or
  `x₁<m`, use the original finite sum or adjust the empty ranges; do not
  apply the displayed three-bin formulas unchanged.
- If `x₁≤2mfa` is not established, retain the `+Cθ*x₁` term in (4).
- The absolute cost includes `m*f*x^40`; it is not absolutely `O(1)` on a
  nonempty served support as parameters grow. Its negligibility above is only
  after normalization by `f*a*log b` and use of the stated data scales.
- No inference here upgrades a one-sided remainder bound to an absolute
  big-O bound.
