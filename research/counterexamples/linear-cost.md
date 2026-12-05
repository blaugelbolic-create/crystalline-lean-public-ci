# Linear global-cost candidate: adversarial audit

## Result

**Status: INSUFFICIENT for falsifying the actual remainder inequality; the proposed global cost majorant is not linear.**

The exact cost in `extensions/CrystallineSplitComparison.lean` cannot be
bounded by \(C_P f a\log b\) with a constant depending only on the fixed
parameter set \(P\), uniformly over admissible data. A single term in
`splitIndexCap`, at the ramified prime \(p=d\), already grows by an unbounded
factor relative to \(f a\log b\). This falsifies linearity of the *displayed
cost majorant*, not the separate inequality
\(m\cdot\mathrm{remainder}\le C_P f a\log b\): the source only proves an
upper bound of the remainder by that majorant, and a large upper bound is not
a lower bound on the remainder.

No exact counterexample to the actual `Data.remainder` was found. It is the
prime-error combination in `New.Endgame.ShortAndEnough.remainder_eq`; a
lower bound for that combination would be needed to refute the actual
one-sided inequality. Neither the arithmetic checks below nor the failed
experimental Lean build provide such a lower bound.

## Exact cost obstruction

Use the pinned experimental source in
`extensions/columns/CrystallineSplitLocal.lean:11-17` and
`extensions/CrystallineSplitMain.lean:25-26`. Write \(L=\log b=\texttt{D.logB}\).
For any admissible \(D\) with \(d<x_1\), the prime \(p=d\) belongs to
`D.nonsplitPrimes`: \(d\) is prime and \(\chi_K(d)=0\). The source formula gives

\[
\begin{aligned}
\texttt{splitIndexLoss}(d)
&=m\left(128fa\,\frac{L}{md}
  +f\left(x^{-14}\texttt{jetCeil}(d)+x^{40}\right)\right)\\
&\ge 128fa\,\frac{L}{d}.
\end{aligned}
\]

Consequently, because \(d\in\texttt{nonsplitPrimes}\),

\[
10\log(1+b^2)\,\texttt{splitIndexCap}
\ge 1280fa\,\frac{L}{d}\log(1+b^2)
>2560fa\,L^2\,\frac{\log d}{d}.
\]

The last strict inequality uses \(b=e^L\), \(L>0\), and
\(\log(1+b^2)>2L\). Dividing by \(faL>0\), this term alone has ratio
greater than \(2560L\log(d)/d\). For fixed \(P\), \(d\) is fixed, so the ratio
is unbounded as \(L\to\infty\).

This term is explicitly additive in `combinedDivLogCost`
(`extensions/CrystallineSplitComparison.lean:277-282`), and the other terms
are nonnegative for the empty saving set \(A=\varnothing\). This is not a
prime-distribution surrogate: it uses the one ramified prime, not an
asymptotic count of inert primes. The pinned existence theorem
`lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207`,
`grh-compact/src/New/Data/DataExist.lean:47-51`, supplies admissible data for
arbitrarily large \(x\), with \(\log\log b=\epsilon\log x\) and
\(\log x_1=x^{\epsilon/6}\). Thus \(L=\log b\to\infty\) and eventually
\(d<x_1\).

The executable test `linear_cost_arithmetic.py` uses rational inequalities
\(\log d>1/2\) for \(d\ge2\) and \(\log(1+b^2)>2L\), so its lower bound is the
strictly weaker but exact rational expression \(1280L/d\). Given any
rational proposed constant \(C\), it selects rational \(L\) with
\(1280L/d>C\). The script is an arithmetic audit of the encoded cost formula;
it does not construct a Lean `Data` value.

## Dependency and edge-case audit

The relevant pinned definitions are in `LiveSum.lean:19-20` (`localAsk`),
`LiveSum.lean:61-73` (`IsCollision`, `collisionSum`, `couplingCount`), and
`JetExponentBound.lean:115-118` (`jetExponent`). The consumer is
`JetExponentBound.lean:168-204`; the mark reserve is
`JetExponentBound.lean:206-210`. The following deterministic checks are
arithmetic surrogates for these definitions, not kernel-checked instances of
the upstream theorem.

* **\(e=0,\ p=d\):** `jetExponent`'s finite sum admits \(e=0\) when \(p=d\),
  whereas `localAsk` requires \(0<e\). With one top, \(\kappa(1)=3\), and
  `ev = ∅`, the source `couplingCount` formula gives \(3\) at \(e=0\), hence a
  nonzero \((\chi_K(d)-1)/2=-1/2\) contribution. It must not be silently
  discarded as a local-ask term. The source proof explicitly cases on the
  exponent at `JetExponentBound.lean:193-199`; this audit found no
  counterexample there.
* **\(e=1\) cancellation:** the local summand is
  \((y/p-w(-p\sigma))^+\), not simply \(y/p\). The test sets \(y=p\) and the
  corresponding nominal weight to \(1\), giving exact cancellation to zero.
* **\(p\ge m\):** for \(p=m+1\), \(p\) is short and the `loss` definition
  retains its factor \(m\). Separately, `ceilLogM = p.clog m` is exactly \(1\)
  when \(p\ge m>1\). These branches must not be combined into an assumption
  that all \(p\ge m\) are non-short.
* **Ceil/floor buffer:** at integral `gain-loss`, `floor(gain-loss)` equals
  `gain-loss`, so the strict premise in the experimental
  `linear_rounding_buffer` does not follow from a floor bound. The desired
  non-strict conclusion still holds; this is a premise/provenance warning,
  not a counterexample to that implication. The actual consumer uses
  `Int.floor_le` in `CrystallineSplitCombined.lean`, and this check does not
  establish a failure there.
* **Prime powers:** the pinned support is all \(e\ge1\) for \(p=d\), and odd
  \(e\ge1\) for inert \(p\ne d\). The finite rational sums agree with the
  geometric limits \(1/(p-1)\) and \(p/(p^2-1)\), respectively. The
  prime-power identity `primeSum_eq_sum_localAsk` is in the pinned
  `New/Columns/SizeEstimates.lean`; no discrepancy was found in the
  arithmetic surrogate.
* **Simultaneous twists / comparison:** the candidate comparison theorem
  supplies one uniform comparison bound per lift index and the combined
  consumer retains one shared cost; no extra twist-count factor appears in
  `combinedDivLogCost`. This does not discharge the linearity obstruction:
  the shared `splitIndexCap` remains in the same global cost.
* **Class counts, gluing, hook, powers, and thick places:** these enter the
  candidate comparison supplier in
  `CrystallineSplitComparison.lean` (in particular its `comparisonForm`,
  `smallHookNumber`, and `exists_comparison_forms_divlog` proofs). This audit
  did not independently verify those proof obligations. The only falsified
  claim here is that the *final encoded global cost* is already
  \(O_P(fa\log b)\).

## Validation and remaining work

Run from the repository root:

```text
python3 research/counterexamples/linear_cost_arithmetic.py
```

Result: **6 tests run, 6 passed**. The checks use only Python's standard
library and exact `Fraction` arithmetic.

No Lean build or test was run. The pinned experimental attempt
recorded in `research/STATE.md` (run `47578081653`, job `145855976588`) failed
to elaborate the new source at lines 19, 120, and 126; those are not
mathematical counterexamples and were not rerun.

**What remains open:** decide whether the actual remainder has an independent
lower bound contradicting \(C_Pfa\log b\), or whether a sharper replacement
for the explicit `splitIndexLoss`/`splitIndexCap` contribution can remove the
extra factor. Until one of those is supplied, the actual one-sided linear
remainder hypothesis remains unverified, not disproved.
