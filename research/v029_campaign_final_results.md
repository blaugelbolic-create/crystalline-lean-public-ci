# Final cross-shard results — constrained adversarial V029 campaign

- [Eight-shard original campaign (all success)](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/actions/runs/52618297972), frozen `c484c4c68190e9b33db927b78eee5caeda276481`.
- [Targeted optimization (all success)](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/actions/runs/52618838277), frozen `c275f8d2b65c09206d71f4feda5ae0ca639bd2cc`.
- [Restoration of 10 bin or 14 bin-and-tent constraints (all success)](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/actions/runs/52619456009), frozen `1ce5bf544522c4029f0bc85ca83f233032ea0c4e`.
- [Final cross-shard analysis (success)](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/actions/runs/52619879187), frozen `0dc70e3ec603d353e1c53d9c2282c8f20f8955fe`. Full machine-readable JSON available in its artifacts.

## Actual data and finite-model geometry

130,000 Odlyzko ordinates across four heights. 4,480 sampled data-based neighborhoods, of which 3,840 contain hypothetical coalesced double sites. Across the 3,840 counterfactual centers, the median common/separate minimum ratio on radius 10 is 909.985, minimum 372.943, maximum 1431.693. Expanding radius from 10 to 25 increases the median by factor 1.16930. All 24 merger models give finite truncated Fejér energies above the asymptotic reference, so they are not viable verified short-law countermodels. They are diagnostic only. At least 22 separated phases at radius 25 were found in 3,838/3,840 samples (two exceptions still had positive slack); this sufficient condition is not necessary.

40 periodic models with 169 counted points, 24 double sites, and the target-failure scalar proportions matched ten Fourier-bin masses with maximum mean squared relative error 5.29e-13. Their initial optimized slack over the total counted mass at radius 25 ranged from 0.0022168585 to 0.0032720757.

## Direct adversarial minimization and restoration

Eight selected models (two per shard, distinct labeling strategies) were then optimized specifically to minimize the actual fixed certificate's joint localizer slack, with an analytic objective gradient independently finite-difference checked and 60 SLSQP iterations. A smooth radius-25 cutoff is used for optimization; all reported hard25 values are reevaluated with the full truncated neighborhood. Near-feasible candidates were returned to 10 bin equalities and, separately, 10 bin plus 4 full Fejér energy equalities at α=.25,.5,.75,1. All 16 restorations met relative tolerances in the numerical test.

| Model conditions | Lowest observed hard25 slack |
|---|---:|
| 40 spectral-bin fits before explicit slack minimization | 0.0022168585256994036 |
| 8 targeted minima restored to ten bin constraints | 0.0011969794192023561 |
| 8 targeted minima restored to ten bins and four Fejér values | 0.001701048754501851 |
| Increment in distinct fraction sufficient for V029 target, relative to present bound | 0.0003884762108 |

For the 14-constraint restored configurations minimum smooth slack is 0.0016248407884552059, mean hard25 0.002099775866324699. This is a finite **observed** minimum, not a proven universal minimum. The stronger constraints increased the slack for the tested restores. The 14-constraint solutions were *restored* from ten-constraint targeted optima, not globally minimized directly under all 14 constraints.

This is evidence that the actual certificate's common neighbor dependence deserves more investigation, even in adverse models chosen to mimic the short-law moments. It is not proof of any improved asymptotic fraction. In particular these periodic models are finite numerical surrogates, only ten frequency intervals and four tent tests are enforced, not the entire correlation law and not all zero-dependent detector moments. No claimed direct transfer to real zeta zeros.

Next: minimize directly under all 14 constraints and higher-resolution bins; then form a certifiable analytic lower bound on localizer slack using genuine short-law constraints and double-centered packing (not merely further random samples). All branches remain experimental.
