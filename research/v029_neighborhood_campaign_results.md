# V029 neighborhood research campaign: verified results of eight CPU shards

Frozen corrected commit `c484c4c68190e9b33db927b78eee5caeda276481`.
[All eight successful jobs](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/actions/runs/52618297972).
[Aggregate job](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/actions/runs/52618838277/job/162827814692) independently downloaded all eight JSON artifacts.
Initial run 52618159821 failed before any experiment due to variable shadowing in the source hash check; fixed before the successful run.

## Original ordinates: actual data, artificial multiplicities

Four Odlyzko blocks: first 100,000 ordinates and 10,000 each near zero indexes 10^12, 10^21, 10^22. The source files are the author's public tables; the latter two are not accuracy-guaranteed by the author. All multiplicities introduced by merging are counterfactual. There are 4,480 prespecified stratified localizer evaluations (640 original and 3,840 artificial centers), plus phase coverage diagnostics at 110,649 eligible counterfactual centers across the six merging schemes (not unique independent observations). Each selected center is checked at radii 10 and 25.

Across all 24 dataset/merger combinations the hypothetical counted-mass weighted shared localizer slack averaged between 0.0032988888 and 0.0043291562. At least 22 greedily separated phases (.25 spacing units, excluding wrap collision) were found at all eligible centers in five merging schemes; clustered scheme lowest fraction 0.6425532. These are finite samples, not asymptotic statements.

**Crucial negative control:** all six merging schemes fail to reproduce the known full short-pair energy. For the Fejér test at alpha=1, the *truncated positive* statistic is already between approximately 1.4351 and 1.5419, above the limiting reference 4/3. Original blocks show 1.3063–1.3330. Therefore these artificial distributions must not be used by themselves as viable models of an asymptotic zeta counterexample.

## Synthetic, spectral-fit periodic target-failure models

40 independent seeded periodic configurations (five patterns, eight trials per pattern), each 169 counted zeros per period, 24 double sites, 121 simple sites, 145 distinct locations. Fractions s=121/169≈0.7159763, d=145/169≈0.8579882, B=1+48/169≈1.2840237 satisfy the scalar constraints and fail the .71604 target. Positions optimized within disjoint counted cells to fit ten equal-width Fourier-power bins on (0,1]. 1,920 double-site neighborhood evaluations before/after optimization. Largest optimized mean squared relative bin discrepancy 5.2867e-13.

Optimized shared localizer slack at radius 25, normalized per counted zero:
- minimum 0.0022168585256994036 (periodic2, model 7, clustered)
- maximum 0.003272075731049208.
- comparison: remaining improvement in distinct fraction to reach the V029 threshold .85802 is 0.0003884762108.

These are not a uniform bound. Matching ten bins does not impose the full short law, detector moments, or real zeta structure. Numerically evaluated periodic full Fejér energies at alpha 1 are 1.336535–1.344291, slightly above 4/3. Lowering the slack itself, while preserving the ten bin constraints, is the subsequent targeted adversarial search. Its status and results must be reported separately.

Data, per-center measurements, positions and seeds are retained in the eight 30-day artifacts. No claim of an improved asymptotic zero fraction.
