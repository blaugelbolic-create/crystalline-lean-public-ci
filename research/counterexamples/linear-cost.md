# Linear global-cost candidate: adversarial audit

## Result

**Status: INSUFFICIENT for falsifying the actual remainder inequality.** The
old all-nonsplit index cap is not linear, but that obstruction does not apply
to the support-sensitive replacement in the follow-up review.

The old checked-out cost in `extensions/CrystallineSplitComparison.lean`
cannot be bounded by \(C_P f a\log b\) with a constant depending only on the
fixed parameter set \(P\), uniformly over admissible data. A single term in
the old `splitIndexCap`, at the ramified prime \(p=d\), already grows by an
unbounded factor relative to \(f a\log b\). This falsifies linearity of that
*displayed cost majorant*, not the separate inequality
\(m\cdot\mathrm{remainder}\le C_P f a\log b\): the source only proves an
upper bound of the remainder by that majorant, and a large upper bound is not
a lower bound on the remainder.

No exact counterexample to the actual `Data.remainder` was found. It is the
prime-error combination in `New.Endgame.ShortAndEnough.remainder_eq`; a
lower bound for that combination would be needed to refute the actual
one-sided inequality. Neither the arithmetic checks below nor the failed
experimental Lean build provide such a lower bound.

## Exact cost obstruction in the old cap

This obstruction is specific to the checked-out, older `splitIndexLoss` in
`extensions/columns/CrystallineSplitLocal.lean:15-17`. It does **not** apply
to the support-sensitive replacement described in the follow-up review, which
assigns zero index cost to unserved primes.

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

Result at the initial audit: **6 tests run, 6 passed**. After the
support-sensitive follow-up, the same script runs **11 tests, all passed**.
The checks use only Python's standard library and exact `Fraction`
arithmetic. The separate surrogate suite was also rerun: **18 tests passed**.
Follow-up commands were
`python3 research/counterexamples/linear_cost_arithmetic.py -v` and
`python3 research/counterexamples/test_linear_cost_surrogates.py -v`.
One intermediate run failed the new short-prime assertion because its helper
arguments were reversed; the fixture was corrected to prime \(127\) with
\(64\mid127+1\), and both final commands passed.

No Lean build or test was run. The pinned experimental attempt
recorded in `research/STATE.md` (run `47578081653`, job `145855976588`) failed
to elaborate the new source at lines 19, 120, and 126; those are not
mathematical counterexamples and were not rerun.

**What remains open:** decide whether the actual remainder has an independent
lower bound contradicting \(C_Pfa\log b\), or whether sharper gauge and index
suppliers remove the excess in the displayed majorant. Until one of those is
supplied, the actual one-sided linear remainder hypothesis remains
unverified, not disproved.

## Follow-up: support-sensitive index candidate

The proposed replacement is

\[
I(p)=
\begin{cases}
0,&p\ne N\text{ is unserved},\\
2mfa\bigl(p^{-2s_p}+s_p^2/(kp)\bigr)
 +mf\bigl(\texttt{jetCeil}(p)/x^{14}+x^{40}\bigr),
 &p\text{ is served},\\
(\varrho+2)fa/k,&p=N,
\end{cases}
\qquad s_p=\lceil\log_p m\rceil.
\]

**Correction:** the old \(p=d\) index obstruction above does not refute this
candidate. At \(p=d\), \(\chi_K(d)=0\), so \(d\) is unserved; also \(d\ne N\)
because the level prime lies above the small-prime interval. Thus \(I(d)=0\).
The prior repeated-\(x^{40}\) concern also does not by itself obstruct this
candidate under `Data.scale`: the \(x^{40}\) sum is exponentially smaller than
\(fa\log b\), since \(a\ge xb\), \(\log x_1\le(\log b)/10^6\), and
\(\log b\ge10^{12}\log x\).

### Weighted index sum

Write \(X=\log x\), \(Y=\log x_1\), and \(B=\log b\). The pinned
`Data.scale` (`AdmissibleData.lean:29-33`) gives

\[
10^{12}X\le B,\qquad 10^6Y\le B,\qquad
\log B\le X/100.
\]

The magnitude bounds give \(m\le2e^{X/2}\), \(k\ge e^{5X}/2\) (using
\(m\ge10^4\), `Magnitudes.lean:137-145`), \(f\le C_Pe^{11X}B^{1/5}\), and
\(a\ge xb\) (`Magnitudes.lean:154-177`). In particular,
\[
Y\le e^{X/100}/10^6\ll e^{X/2}=\sqrt{x}.
\]
This is the direction implied by the scale: \(Y\) is much smaller than
\(\sqrt{x}\); no converse comparison is used.

For the first summand, split served primes at \(\sqrt m\) and \(m\). Since
\(m\) is a power of two and \(m\ge10^4\), it is not prime, so
\(s_p=2\) on \(\sqrt m<p\le m\), and \(s_p=1\) on \(p>m\). For
\(p\le\sqrt m\), \(p^{s_p}\ge m\), hence \(p^{-2s_p}\le m^{-2}\).
The elementary Chebyshev bound
\(\vartheta(t)=\sum_{p\le t}\log p\le Ct\) and dyadic summation give
\[
m\sum_{p<x_1}\frac{\log p}{p^{2s_p}}=O(1).
\]
Indeed, the first two ranges contribute \(O(m^{-1/2})\) and
\(O(\log(m)/\sqrt m)\); on \(p>m\),
\(\sum_{p>m}\log p/p^2=O(1/m)\). This yields an \(O(fa)\) weighted
contribution from \(2mfa\,p^{-2s_p}\), not the \(O(fa\log m)\) bound obtained
by replacing primes with all integers in the tail.

For the \(s_p^2/(kp)\) term, comparison with all integers gives
\[
\sum_{p<x_1}s_p^2\frac{(\log p)^2}{p}
=O\bigl(X^3+Y^3\bigr).
\]
Thus its contribution divided by \(fa\) is
\(O((m/k)(X^3+Y^3))=o(1)\), using
\(m/k\le4e^{-4.5X}\) and \(Y\le e^{X/100}/10^6\).

Using \(\texttt{jetCeil}(p)\le2mfa/p+1\),
\(\sum_{p<x_1}\log p/p=O(Y)\), and \(\vartheta(x_1)=O(x_1)\), the two
remaining local terms are bounded by
\[
\frac{mf}{x^{14}}\left(O(mfaY)+O(x_1)\right)
+O(mf x^{40}x_1)=o(fa).
\]
Here the scale inequalities and \(a\ge xb\) control \(x_1/a\) and
\(x^{40}x_1/a\). At \(N\), \(\log N\le30mB\) and
\(\varrho+2\le m\), so
\[
I(N)\log N\le30faB\,m^2/k=o(fa),
\]
because \(m^2B/k=O(e^{-3.99X})\). Therefore the **proposed index cap alone**
\[
\sum_{\substack{p<x_1\\p\ {\rm served}}} I(p)\log p+I(N)\log N
=O_P(fa)
\]
is consistent with a linear \(fa\log b\) global charge after multiplication
by the consumer's \(O(\log b)\) factor. This is a conventional bound using
the elementary Chebyshev upper estimate, not a Lean theorem and not a lower
bound on the actual remainder. The executable checks added below validate
the exact candidate formula and finite support/tail cases; they do not prove
the uniform prime-sum estimate.

### Gauge and common IndexDvd witness

The local witness quantifiers are compatible with a single integral module
across twists, provided the proposed marked-depth theorem is proved:

* If \(p\ne N\) is unserved, the pinned route uses the integral columns with
  index exponent zero. At \(p=d\), `IsCollision.ne_and_odd_and_dvd` rules out
  collisions, while the gauge estimate still has to retain the finite-jet
  \(e=0\) case.
* If \(p\) is served, one marked set gives the common module
  \(Y^mM+p^{\texttt{jetCeil}}M\), before the universal twist/good-datum
  quantifiers. The gauge estimates hold for every such twist on that same
  module. Its proposed index cost is the sum of the marked-operator depth
  bound and is exactly the displayed \(I(p)\).
* At \(N\), the Fourier supplier has
  \(ke\le(\varrho+2)fa\,\texttt{finrank}\), giving the stated \(I(N)\);
  `gaugeLe_Bmu_at_N` supplies the common gauge witness. The Fourier index
  argument and the small-prime marked argument are separate branches.

For the gauge arithmetic, the actual finite jet is not an infinite
prime-power sum: it uses \(0\le e\le\lfloor\log_p M_j\rfloor\), with filter
\(\texttt{Odd}(e)\lor p=d\) (`JetExponentBound.lean:115-118`). The coefficient
is \((\chi_K(p)-1)/2\), and `couplingCount` contains the three actual terms
\[
\min(t_\sigma/p^e,r_{\sigma'}+t_{\sigma'})
+r_\sigma/p^e+\min(B_\sigma/p^e,B_{\sigma'}).
\]
For \(e\ge1\), the source-side terms retain their \(p^{-e}\) decay and their
geometric sum is finite. Replacing them by a uniform per-exponent error and
then multiplying by the cutoff can introduce an unnecessary
\(\lfloor\log_p M_j\rfloor\) factor. At \(p=d,e=0\), however, the coefficient
is \(-1/2\): this is a genuine negative term in the gauge lower bound, not a
local-ask or collision term, and it cannot be dropped. The pinned proof
handles this branch explicitly (`JetExponentBound.lean:192-204`).

The source also has the polynomial error
\(\Delta=x^{60}\) in `lowColumns_lowBoxes_bounds` and a marked-place reserve:
\[
\#\Lambda\,\delta_p+s_p\sum_{\sigma\in\mathrm{evenPlaces}(\Lambda)}
\mathrm{lowColumns}_j(\sigma)
\le \mathrm{loss}(p)/m+
\#(\mathrm{tops}\cap\mathrm{evenPlaces}(\Lambda))\,a/x_1.
\]
The reserve pairs with the positive \(a/x_1\) term in `le_jetExponent`; it
must not be counted again as an independent global charge. From the pinned
scale, \(a/(pm)\ge xb/(2x_1\sqrt{x})\ge x^{60}\) for \(p<x_1\), so the
polynomial error is below the available \(u=a/(pm)\) margin. Also
\(\log x_1=Y\le e^{X/100}/10^6<\sqrt{x}\). These comparisons use
`Data.scale`, not a construction-specific choice of \(x_1\).

**Unresolved gauge obligation:** the pinned `le_jetExponent` theorem
(`JetExponentBound.lean:168-204`) concludes only with the coarse loss
\(fB^2a/(pm)\); its proof pays for the finite cutoff using
\(5p.\log M_j+5\le B^2\). Summing that coarse loss does not establish a
linear gauge cap. A sharper proof must preserve the geometric \(p^{-e}\)
terms, separately pay the \(e=0,p=d\) contribution, and pair the marked
reserve without double counting. The current checked-out global consumer
still uses `splitGaugeCap = \sum \texttt{allowedLoss}(p)\log p`
(`CrystallineSplitMain.lean:22-23`), where `allowedLoss=3*loss` at nonsplit
primes (`SizeEstimates.lean:81-84`). Thus the candidate index estimate does
not make the current combined cost linear. The \(p=d\) term in this old
**gauge majorant** is still superlinear; as before, that is an obstruction to
the displayed majorant, not a counterexample to the actual remainder. Once
\(m>d+1\), \(d\) is not short, so
\(\texttt{allowedLoss}(d)=3faB^2/d\); the \(2\,\texttt{splitGaugeCap}\)
charge therefore contains \(6faB^2\log(d)/d\).

### Follow-up result status

* **Index candidate:** the old ramified-prime objection is corrected; the
  support-sensitive weighted index sum is \(O_P(fa)\) by the split above.
* **Joint gauge/IndexDvd:** the witness routing is compatible, but the
  support-sensitive gauge estimate is not established by the pinned coarse
  `le_jetExponent` bound. In particular, retain \(e=0\) at \(p=d\), the
  finite cutoff, and the marked reserve.
* **Actual one-sided remainder:** **INSUFFICIENT**. Neither the old-cap
  obstruction nor the candidate index sum proves or disproves
  \(m\,\mathrm{remainder}\le C_Pfa\log b\). The proposed mark-depth supplier
  is not kernel-checked in this checkout, and no lower bound for the actual
  remainder was found.

## Follow-up: finite pointwise coupling refinement

This section audits the refined gauge request directly against the pinned
`JetExponentBound.lean` definitions. It gives a finite arithmetic replacement
under the displayed source bounds and `Data.scale`; it is **not** a Lean proof
or a theorem already available to the global consumer.

Let \(q=p^e\), \(\Delta=x^{60}\), \(w_\sigma=\mathrm{nominalWeight}(\sigma)\),
\(B_\sigma=\mathrm{lowBoxes}_j(\sigma)\), and let
\(r_\sigma=\sum_{h\ne1}\kappa_\sigma(h)\). The pinned bounds and column
definition give
\[
w_\sigma\le a/x,\quad w_\sigma\ge a/x_1,\quad
kw_\sigma\le B_\sigma\le kw_\sigma+\Delta,\quad
\mathrm{lowColumns}_j(\sigma)\le w_\sigma+\Delta,\quad
r_\sigma\le B_\sigma/k.
\]
The last inequality follows because every non-height-one column has height
\(h\ge k\). These are the bounds at
[`JetExponentBound.lean:153-163`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/JetExponentBound.lean#L153-L163)
and the definition of `lowBoxes`/`r` in
[`LiveSum.lean:67-73`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Curve/LiveSum.lean#L67-L73).

### Scale resolves the target-side minimum error

Write \(X=\log x\), \(Y=\log x_1\), \(B=\log b\). `Data.scale` gives
\(Y\ge10^6X\), \(B\ge10^6Y\), and therefore \(B\ge10^{12}X\);
`Data.a` gives \(a\ge xb\). Also \(Y\le B/10^6\). Hence
\[
\log(a/x_1)\ge X+B-Y\ge60X,\qquad
\log(a/(xx_1))\ge B-Y\ge60X,
\]
so \(a/x_1\ge\Delta\) and \(a/(xx_1)\ge\Delta\). In particular, if a
forced ask is active, \(w_\sigma/q>w_{\sigma'}\ge a/x_1\), then
\(a/(xq)\ge w_\sigma/q>\Delta\). If a top ask is active,
\(a/q>w_{\sigma'}\ge a/x_1\), so \(q<x_1\) and
\(a/(xq)>a/(xx_1)\ge\Delta\).

This matters for interpreting the generic minimum countermodel in
`jet-pointwise-replacement-report.md`: the target-side change in
\(\min(A/q,B)\) really can be \(\Delta\), not \(\Delta/q\), from the
low-column bounds alone. But in the actual active-ask cases that unscaled
\(\Delta\) is absorbed by \(a/(xq)\) using `Data.scale`. Thus the generic
countermodel refutes the \(\Delta/q\)-only step; it is **not** a counterexample
to the combined source error with the admissible scale hypotheses.

For a noncollision, the top contribution satisfies
\[
\min(t_\sigma/q,r_{\sigma'}+t_{\sigma'})
 +\mathbf1_{\sigma\in\mathrm{tops}}(a/q-w_{\sigma'})^+
\le {\kappa_\sigma(1)\over q}+{a\over xq}.
\]
Indeed, \(t_\sigma\le\kappa_\sigma(1)\); when the top ask is active, the
target cap is at most \(w_{\sigma'}+\Delta\), and the scale inequality above
absorbs \(\Delta\). A collision is handled by adding its actual \(a/q\)
collision summand. At \(e=1\), if
\(\sigma\in\mathrm{tops}\cap\mathrm{evenPlaces}(\Lambda)\), then
\(t_\sigma=0\) and the marked reserve pairs exactly:
\[
(a/p-w_{\sigma'})^+ + a/x_1\le a/p,
\]
since \(w_{\sigma'}\ge a/x_1\) and \(p<x_1\). This is the source reserve,
not an additional independent loss.

For the box and forced-ask terms, split on whether
\(w_\sigma/q\le w_{\sigma'}\). If so, the minimum is at most
\(B_\sigma/q\) and the forced ask is zero. Otherwise,
\[
\min(B_\sigma/q,B_{\sigma'})
+k(w_\sigma/q-w_{\sigma'})^+
\le B_\sigma/q+\Delta
\le B_\sigma/q+a/(xq).
\]
Adding \(r_\sigma/q\le B_\sigma/(kq)\) and
\(B_\sigma\le kw_\sigma+\Delta\) yields the conservative bound
\[
{r_\sigma\over q}
+\min(B_\sigma/q,B_{\sigma'})
+k(w_\sigma/q-w_{\sigma'})^+
\le {B_\sigma\over q}
+{2a\over xq}+{\Delta\over kq}.
\]
Combining the two displays, including the marked reserve and collision case,
gives the following pointwise replacement for every supported \(e\ge1\):
\[
\boxed{\;
\texttt{couplingCount}_{\sigma,e}
+A^{\rm top}_{\sigma,e}+kA^{\rm forced}_{\sigma,e}
+R^{\rm mark}_{\sigma,e}
\le {\kappa_\sigma(1)+B_\sigma\over p^e}
+\mathbf1_{\mathrm{IsCollision}}{a\over p^e}
+{3a/x\over p^e}+{\Delta/k\over p^e}.
\;}
\]
Here \(A^{\rm top}\) and \(A^{\rm forced}\) are the unweighted positive-part
summands of `localAsk`, and \(R^{\rm mark}=a/x_1\) only at \(e=1\) on
`tops ∩ evenPlaces`; the actual `localAsk` coefficient is
\(\omega_p=(1-\chi_K(p))/2\). The \(\Delta\)-part above is a source-side
geometric error (at most \(\Delta/k\) after summing all positive exponents),
not a repeated per-cutoff charge. The coarser \((a/x+\Delta)/p^e\) form also
follows, with a larger constant.

### Finite cutoff, ramified zero exponent, and resulting bound

Let \(M_j\) be the box count in `jetExponent` and
\(E=\lfloor\log_p M_j\rfloor\). The source writes
\(M_j=\#(\mathrm{tops})\,a+\sum_\sigma B_\sigma\), with the identity top,
so \(M_j\ge a\). Since \(a\ge xb\ge x_1\), every omitted exponent \(e>E\)
has \(p^e>M_j\ge a\); for every local ask numerator \(y\le a\),
\(y/p^e<1\le a/x_1\le w_{\sigma'}\). Thus the `localAsk` tail past the jet
cutoff is exactly zero under `Data.scale`, not an uncontrolled infinite
tail. The finite source weight sum is at most its infinite geometric sum, so
the \((1/(p-1)-\rho_p)M_j\) term cancels the positive-exponent source term;
the omitted tail of that source geometric series is nonnegative in the lower
bound.

At \(p=d,e=0\), keep a separate term. `localAsk` and collisions both exclude
zero exponent, while the finite jet filter admits it. The original source
proof subtracts \(4u\), \(u=a/(pm)\), before its pointwise comparison and
explicitly cases on \(e=0\); its zero-exponent branch is
\(\texttt{couplingCount}_{\sigma,0}\le4u\)
([`JetExponentBound.lean:168-204`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/JetExponentBound.lean#L168-L204)).
Retain this \(4u\) charge once at \(p=d\); do not apply the positive geometric
sum to \(e=0\). For \(e\ge1\), the displayed refinement avoids the old
\(4u(E+1)\) cutoff loss.

Summing the finite pointwise inequality gives the candidate lower bound
\[
\texttt{jetExponent}(p)\ \ge\
{\texttt{gain}(p)\over m}-\texttt{collisionSum}(p)
+\omega_p\,\#(\mathrm{tops}\cap\mathrm{evenPlaces})\,{a\over x_1}
-\omega_p f\left(
4u\,\mathbf1_{p=d}
+{3a/x+\Delta/k\over p-1}\right).
\]
The positive polynomial \(+\omega_p f n^3(E+1)\) already present in
`jetExponent` may be retained or dropped. This inequality is a conventional
finite derivation from the source definitions above, not kernel-checked. Its
adversarial checks were added to `linear_cost_arithmetic.py` using exact
`Fraction` comparisons. In particular, they include the scale-sensitive
target-minimum case, the `e=1` reserve, and the geometric error split; they do
not instantiate Lean `Data`.

The collision contribution is unchanged: `IsCollision` requires \(e>0\),
\(p\ne d\), odd \(e\), and \(o_0(p)\mid e\)
(`LiveSum.lean:34-57`). Served primes have no collision on the marked
`evenPlaces`, while for unserved inert primes the pinned short/nonshort order
split bounds the collision sum by `loss`
(`JetExponentBound.lean:135-151`). For nonsplit strict rounding, the source
has `allowedLoss=3*loss` and `loss≥1`, whereas the gauge exponent is at most
\(2\,\texttt{loss}-\texttt{gain}\); hence
\[
\beta<\texttt{gain}-3\,\texttt{loss}+1
\le\texttt{gain}-2\,\texttt{loss}
\quad\Longrightarrow\quad
2\,\texttt{loss}-\texttt{gain}<-\beta.
\]
The \(p=N\) Fourier branch and zero-allowance branch remain separate and are
not covered by this nonsplit rounding argument.

**Status:** the generic \(\Delta/q\) countermodel is not admissible evidence
against the scale-aware combined pointwise inequality. The finite replacement
above survives the arithmetic audit under its explicitly stated source
bounds, but still needs a Lean proof and a checked integration with the joint
gauge/`IndexDvd` witness and the global consumer. No full build was run here.

## Follow-up: exact `hasSum_le` source splice

The new experimental file
`extensions/CrystallineSplitJet.lean` now defines the exact one-place series
used by the pinned `hasSum_le` comparison:

* `Data.refinedJetCouplingTerm` keeps the finite cutoff
  \(e\le\lfloor\log_p M_j\rfloor\) and the original filter
  `Odd e ∨ p = d`.
* `Data.refinedJetAskTerm`, `refinedJetSourceTerm`,
  `refinedJetCollisionTerm`, and `refinedJetMarkTerm` mirror the summands in
  `LiveSum.lean:19-28,67-73` and `JetExponentBound.lean:113-118`.
* `Data.refinedJetPenalty` is \(4u\) only at \(e=0,p=d\), plus
  \((3a/x+x^{60})/p^e\) on positive supported exponents. Its exact `HasSum`
  is proved from `hasSum_ite_eq 0` and `hasSum_live_inv_pow`.
* `Data.refinedJet_hasSum_le_of_pointwise` performs the actual finite-jet,
  top-ask, forced-ask, mark-reserve, source-geometric, collision, and penalty
  `HasSum` additions, then applies `hasSum_le`. Thus the proposed correction
  is added on the comparison's right side, not tested only as a rational
  surrogate.

This is still **INSUFFICIENT for a refined `le_jetExponent` theorem**. The
splice explicitly takes `Data.refinedJetPointwiseBound` as a premise; the
file does not prove that premise from `Data.scale` and the pinned order/collision
lemmas. Its remaining pointwise work is concrete: use the original e=0
`grind` branch to establish `couplingCount ≤ 4u` only when \(p=d\); for
positive e split tops into collision, marked/even, and noncollision cases;
derive \(\Delta\le a/(x p^e)\) from the active-ask condition and scale; and
prove the ask vanishes beyond the finite cutoff using \(M_j\ge a\ge x_1\).
Finally, after summing over σ, the pre-existing
\(-f n_{j+1}^3(\lfloor\log_p M_j\rfloor+1)\) term in `jetExponent` still has
to be budgeted against the new finite/geometric error. That cutoff-polynomial
comparison is not asserted by the `HasSum` splice.

The referenced run `47584933260` failed in
`New.Selmer.CrystallineSplitDepthLocal`, at its local gauge bound (the log
ends with goal `False`); it did not build this jet module and is not evidence
against the jet estimate. Run `47588192489` was still in progress at its
Mathlib preparation step when inspected. At that earlier point no new or
repeated full build was triggered, and the extension could not be compiled
because Lean/Lake were unavailable in that session.

## Follow-up validation on the Ubuntu 24 cache

The later setup run `47626077775` (`ae729a184db68a0b1597d8466ded4ab44fb310fb`)
completed on `ubuntu-24.04`: the cache restore step succeeded, the setup job
built 9,862 targets, and it saved the native cache key
`public-crystalline-v1-Linux-X64-ubuntu24-72fead102f663d5c7a407964a13dc0cf9d977207-f1cd8679f89ea429d38e2e963b5bfa1ef0e48b5aba0933cd3cb214671fabe95a-consumers-v3-staged-v1-copilot-warm-1986adf-v1`.
In this session `lean --version` reported Lean 4.35.0 and `lake --version`
reported Lake 5.0.0. The helper and upstream `.lake` directory were present;
the local build tree contained the pinned `LiveSum.olean`,
`JetExponentBound.olean`, and `AdmissibleData.olean` (816 `.olean` files in
total).

The bounded `bash research/check-lean.sh New.Selmer.CrystallineSplitJet`
attempt reached the candidate and reported proof/elaboration errors in the
then-current extension. After local repairs, the direct targeted command
`lake env lean src/New/Selmer/CrystallineSplitJet.lean -o /tmp/CrystallineSplitJet.olean`
completed with exit code 0 (warnings only). This kernel-checks the current
extension's scalar helper proofs and the conditional `HasSum` splice, not the
source-specific pointwise bound: `refinedJet_hasSum_le_of_pointwise` still
requires `refinedJetPointwiseBound` as an explicit premise. No `lake build`
of the candidate after these changes, full build, Python test suite, or axiom
audit was run.

**Remaining status: OBSTRUCTED.** The current blocker is a proof of
`Data.refinedJetPointwiseBound` from the pinned `couplingCount` definition and
`Data.scale`, with the required exponent partition: `e = 0, p = d` must retain
the `4u` reserve; unsupported `e = 0` must vanish; positive supported
exponents must separate collision from noncollision and retain the `p^{-e}`
geometric error; and `e = 1` must use the same marked reserve as
`sum_lowColumns_le`. The helper theorem `finite_coupling_noncollision` is
only a scalar inequality and does not discharge those source cases or derive
its active-ask scale premises. The later global integration also remains open:
budget the finite `-f * n^3 * (E + 1)` term and thread the coefficient through
the `chiK_cases` branches. No refined `Data.le_jetExponent` theorem, global
linear-cost conclusion, or counterexample to the actual remainder inequality
is established by this validation.
