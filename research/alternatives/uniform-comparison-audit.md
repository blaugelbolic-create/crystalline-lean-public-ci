# Uniform comparison audit

Status: OBSTRUCTED; no new Lean theorem or numerical global bound is verified.
Repository revision examined: `aab429c952f55ceefca43dfbf5f65fe2182808c3`.
Let `B = D.logB`, `x = D.x`, `a = D.a`, and
`U = D.f * D.m * (a / x) * B`.

The [source denominator and norm bounds](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/LineCoordinates.lean#L189-L204)
and [common denominator](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/LineCoordinates.lean#L245-L251)
give `d ≤ D_j = 31 m S_j`, `0 < H ≤ d^(3d)` and squared
coordinate norm at most `G^(9D_j)`, where `S_j` sums determinant counts
and `G = D.gProd`. Thus their combined contribution is at most
`6 D_j log(max 1 D_j) + 9 D_j log G`. Using the exact determinant
identity, the [weight bound](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/Weights.lean#L49-L54),
`x₁ ≥ x`, `D_j ≤ G`, and `log G ≤ 22 B`, it is at most
`10230 e U`. This is only one part of the exponent, not a supplier.

An exact sufficient conditional interface is a single scalar `c_j ≠ 0`,
valid for all twists and choices, with original integrality and line
norm exponent `Q_j`, and a uniform gluing estimate `E_j` for the same
scalar such that `Q_j + E_j ≤ C U`. The gluing overhead must retain
the hook, `2 loss log G`, chosen group order, class counts, and table
sum. The [original construction](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/LineArithmetic.lean#L27-L53)
uses three common kernel scalars and the common denominator, while the
[comparison existential](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/ComparisonForms.lean#L236-L265)
couples integrality, period, surjectivity, testedness and norm.
The numerical bound for all overhead and its exact Lean replay remain
unproved. A factor-level candidate and its limitations are recorded in
`level-gauge.md`, equations (3) and (C).

Since `B₀ = f a B³/(m k)` and `x ≤ m²`, the *conditional* cap
`A_G = 2 r B₀/B²` would satisfy `A_G ≤ (101/50) U`: use
`100m ≤ k` and `r+1=k+m`. This is a scale sufficiency result, not a
proof that the original witnesses attain this cap. In contrast the
verified original comparison exponent `2rB₀` has ratio
`2(r/k) B² x/m²` to U, and the divlog replay candidate has ratio
`2(r/k) B x/m²`; neither gives a uniform constant from this cap alone.

`Data.le_of_hasLogBound` compares independently inferred log upper and
lower exponents and requires a strict gap
([source](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/Magnitudes.lean#L109-L124)).
At the target scale the degree/coordinate term has the same leading
logarithmic exponent, not a separating scale. In particular upper and
lower instances for f differ by `log B/5 + P.c` and those for m differ
by 2. First cancel common positive factors and prove explicit
constant-sensitive inequalities; one cannot infer feasibility from the
old final `use D.le_of_hasLogBound` calls. At lines 17–19 and 48–56 of
`extensions/CrystallineSplitComparison.lean`, preserve the determinant
sum, the common denominator, and `d ≤ G`; at lines 179–197 expose and
bound all gluing factors without replacing them by the old coarse `b`.
No Lean or lake executable was available, so no elaboration was run.

The downstream `combined_explicit_star` charges `m A_G` and separately
retains the fitted family, rank-one, allowed-loss and split-index costs
([source](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/blob/aab429c952f55ceefca43dfbf5f65fe2182808c3/extensions/CrystallineSplitCombined.lean#L96-L116)).
A comparison cap alone neither sharpens those costs nor proves a
remainder asymptotic.

The pinned [JoseBrox finite gluing calculation](https://github.com/JoseBrox/GRH_distillation/blob/16b62f13bdcc8694919d9224530a5400df5fe7b6/notes/lsernau-one-lift-comparison.md#L135-L225)
uses common first factors, class and hook terms and a Cauchy–Schwarz
improvement; its first-factor input is of order `f m b B²`, and the
expanded-to-compact identification is not automatic. No novelty claim.

Tests run: an exact rational Python enumeration of rounded abstract
determinant weights: 3,024 cases passed; these are not admissible Data.
For abstract `m=4, x=16, r=81, k=78, B=1000`, ratios to U are
2,076,923.0769, 2,076.9231, and 2.0769231 for the original, divlog and
two-log caps respectively; the tuple is not admissible Data. Four
aligned unit vectors have squared sum 16, not 4. No full build or
axiom audit was run.
