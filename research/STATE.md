# Research state and task coordination

## Fixed evidence
- Upstream: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact
- Verified baseline: https://github.com/blaugelbolic-create/crystalline-lean-public-ci/tree/0001aa0e3342935d833a63a3f56ad09422f347cb
- Baseline verification: https://github.com/blaugelbolic-create/crystalline-lean-public-ci/actions/runs/47572147406; successful complete split-budget verification, including the combined, comparison, and norm modules and the 14-declaration axiom audit.
- Experimental source: https://github.com/blaugelbolic-create/crystalline-lean-public-ci/blob/17a9fd4fc4a45e58bf81420f411434101c908290/extensions/CrystallineSplitLinear.lean
- Failed experimental run: https://github.com/blaugelbolic-create/crystalline-lean-public-ci/actions/runs/47578081653; job 145855976588. The run repeated the 11 prior module checks successfully and failed only the new `CrystallineSplitLinear` module. Its errors were at line 19 (unsolved goal `↑D.a ≤ ↑D.a`), line 120 (dependent rewrite/type mismatch; remaining goal `orderOf c * D.a = 2 * (D.a * #{s | T.isEven s = true})`), and line 126 (strict positivity). These are elaboration/proof failures, not yet mathematical counterexamples.
- Baseline combined-provider evidence is distinct from the experimental linear module: run 47572147406 succeeded for the complete split-budget workflow, including `CrystallineSplitCombined`, `CrystallineSplitComparison`, and `CrystallineSplitNorm`; see the module build and audit list in [`.github/workflows/joint-split.yml`](.github/workflows/joint-split.yml).
- Depth-provider verification: at integration commit `e53c654e8627f50790363e221f1380326df05c27`, run [47590059292](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/actions/runs/47590059292) built `New.Selmer.CrystallineSplitDepthProvider` and audited `split_depth_local_provider`, `splitDepthIndexCap_bound`, and `provider_explicit_star_depth` with only `propext`, `Classical.choice`, and `Quot.sound`. The overall run concluded failure at verification step 14 despite that target PASS; accessible logs do not establish the failure's cause.
- Lean setup: [run 47590129656](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/actions/runs/47590129656) on main commit `56989a5a0a02b8f52758bc986b19cf41eef74e2c` succeeded, restored cache, and built 9862 targets. The setup is Actions-runner-only. In the current sandbox, `lean --version` and `lake --version` both report no default toolchain; `research/check-lean.sh` and `upstream/grh-compact/.lake` are absent, so no targeted local Lean command was run.

## Central hypothesis (NOT verified)
One-sided m * remainder <= C_P f a log b. Baseline comparison cap A_G <= 2 r B0/log b is verified; stronger comparison with actual thick-place count is a candidate. Baseline combined consumer fixes allowedLoss and splitIndexLoss, so a new common local witness interface and global transfer remain necessary. Do not infer the final inequality merely from isolated bounds.

## Work streams
A: repair experimental Fourier and marked Hecke depth theorem proofs against pinned source and exact failed log. Preserve statements and witnesses; submit patch relative to experimental branch.
B: falsify linear order, including jet e=0 at p=d, finite truncation, collision and mark reserves, ceil/floor, simultaneous twists, comparison constants and uniform scale bounds.
C: dependency ledger for combined_short_forms -> combined_exists_family -> combined_explicit_star; establish sufficient joint local witness contract and precise cost accounting; preserve all baseline savings. Candidate generic replay: [extensions/CrystallineSplitProvider.lean](extensions/CrystallineSplitProvider.lean); built and axiom-audited with its depth adapter in run 47590059292 at e53c654, although that overall workflow run concluded failure.
D: derive independent N-level gauge bound from New/Columns/TwistedHeckeType.lean (gaugeLe_Bmu_at_N) and chain₂_pairTranslates_eq_smul_chain; distinguish Fourier index from gauge and retain ramification constraints.
E: convert the exact served-prime depth-weighted index cost to an elementary theta majorant while retaining its finite support; the derivation is recorded in [the dependency ledger](dependencies/linear-contract.md#L172-L214) and is not yet a Lean theorem.

## Acceptance
Separate PRs with exact evidence. No automatic merge. Consolidate only after adversarial review, targeted checks and regression/axiom audit. Related work: JoseBrox/GRH_distillation, notes/lsernau-marked-chain-charges.md, lsernau-marked-hecke-index.md, lsernau-one-lift-comparison.md; pin versions before novelty judgment. No claim of a GRH proof.
