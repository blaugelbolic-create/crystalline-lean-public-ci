# GitHub reproduction results — 29 December 2026

Frozen experiment commit: `080570920af6a710a70b90788a98e335c0ee9bb8`.
[Successful standard-CPU GitHub Actions run 52614076560](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/actions/runs/52614076560);
[full JSON artifact](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/actions/runs/52614076560/artifacts/18183357468) (7-day retention).
Artifact ZIP SHA-256: `3e7c33df401d05dc7c2ed28f61c5bd2e7529e03daecf5a32a5923a7609039eb0`.

All checks passed: original packet FNV32 and lengths, exact modular ranks, positive exact rational inverse-trace bound, finite packing rational calculation, joint versus separate numerical tests, phase controls.

| Result | Verified value |
|---|---:|
| Full localizer factor rank | 104 |
| Nonconstant block rank | 104 |
| Constant block rank | 40 |
| Odd-window block rank | 20 |
| Rigorous lower bound on normalized odd Gram smallest eigenvalue (exact inverse trace; rounded here) | 1.133064001927384e-8 |
| Finite grid packing bound (exact rational; rounded here) | 0.001132004834534991 |
| Two synthetic neighbors: joint / separate | 34.68 |
| Four synthetic neighbors: joint / separate | 740.06 |
| Six synthetic neighbors: joint / separate | 947.92 |
| Four double-weighted synthetic neighbors: joint residual | 0.00017776481435529635 |
| Mixed neighborhood: joint residual | 0.009542669285946348 |
| Regular 22 synthetic phases: joint residual | 0.021885817997944656 |
| Irregular 22 synthetic phases: joint residual | 0.02058287547443741 |
| Highly clustered 22 synthetic phases: joint residual | 0.000039835037446309915 |
| Period-degenerate synthetic neighbors at gaps 40, 80 | zero analytically (floating-point residual ~5.6e-37) |

The independent reproduction corroborates the exact rank relations and the numerical examples in the research note. The inverse-trace result is a new rigorous numerical component for the conditional phase-separated lower bound. It is not a certified lower bound on the averaged localizer slack over real multiple zeros. In particular 22 distinct phases without uniform separation do not give a usable universal numerical constant; the clustered and exactly periodic controls demonstrate why the remaining geometric distribution question matters.

No Lean compilation, no new global proportion, no claim of novelty or publication readiness. The complete proof source is third-party public code pinned in the reproduction script, and not redistributed here.
