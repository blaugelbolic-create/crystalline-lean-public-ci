# Research state and task coordination

## Fixed evidence
- Upstream: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact
- Verified baseline: https://github.com/blaugelbolic-create/crystalline-lean-public-ci/tree/0001aa0e3342935d833a63a3f56ad09422f347cb
- Baseline verification: https://github.com/blaugelbolic-create/crystalline-lean-public-ci/actions/runs/47572147406
- Experimental source: https://github.com/blaugelbolic-create/crystalline-lean-public-ci/blob/17a9fd4fc4a45e58bf81420f411434101c908290/extensions/CrystallineSplitLinear.lean
- Failed experimental run: https://github.com/blaugelbolic-create/crystalline-lean-public-ci/actions/runs/47578081653 ; job 145855976588. All 11 previous modules passed; new module failed at lines 19 (unsolved goals), 120 (dependent rewrite), 126 (strict positivity). These are elaboration/proof failures, not yet mathematical counterexamples.

## Central hypothesis (NOT verified)
One-sided m * remainder <= C_P f a log b. Baseline comparison cap A_G <= 2 r B0/log b is verified; stronger comparison with actual thick-place count is a candidate. Baseline combined consumer fixes allowedLoss and splitIndexLoss, so a new common local witness interface and global transfer remain necessary. Do not infer the final inequality merely from isolated bounds.

## Work streams
A: repair experimental Fourier and marked Hecke depth theorem proofs against pinned source and exact failed log. Preserve statements and witnesses; submit patch relative to experimental branch.
B: falsify linear order, including jet e=0 at p=d, finite truncation, collision and mark reserves, ceil/floor, simultaneous twists, comparison constants and uniform scale bounds.
C: dependency ledger for combined_short_forms -> combined_exists_family -> combined_explicit_star; establish sufficient joint local witness contract and precise cost accounting; preserve all baseline savings.
D: derive independent N-level gauge bound from New/Columns/TwistedHeckeType.lean (gaugeLe_Bmu_at_N) and chain₂_pairTranslates_eq_smul_chain; distinguish Fourier index from gauge and retain ramification constraints.

## Acceptance
Separate PRs with exact evidence. No automatic merge. Consolidate only after adversarial review, targeted checks and regression/axiom audit. Related work: JoseBrox/GRH_distillation, notes/lsernau-marked-chain-charges.md, lsernau-marked-hecke-index.md, lsernau-one-lift-comparison.md; pin versions before novelty judgment. No claim of a GRH proof.
