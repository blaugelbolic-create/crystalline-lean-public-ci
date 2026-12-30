# V035 proof-candidate reproduction inventory

**Preliminary technical supplement, not a publication or formal zeta submission.**
The complete analytic proof reconstruction is V034.md plus the V035_PUBLICATION_AUDIT.md refinement. The V035 third-neighbor source certificate is a new local inequality, with the original analytic transfer unchanged. All new analytic conclusions use RH and the pinned original analytic certificate. Only the finite algebra, incidence and gluing lemmas are Lean-checked; the complete new analytic theorem is not a Lean theorem yet.

## Attribution and pinned input

Kristian Muri Knausgård, "Distinct zeros of the Riemann zeta function beyond 6/7" (November 2026), and December 28/29 public submission, source commit 6c5798669c947e9f76fda4c888e5a3658e4a00c4:
https://github.com/josusanmartin/riemann/blob/6c5798669c947e9f76fda4c888e5a3658e4a00c4/submissions/knausgard-rh-two-level-hats-distinct/proof/Solution.lean

Source file SPDX Apache-2.0, original author and notice preserved in the unmodified included file. SHA256: 0da025d6566551886ec217c4c19f2c8335ae256cb6a81e5a0130c8b0d25c5784. The containing repository has a top-level MIT license, but the specific source retains its explicit Apache-2.0 notice. The new research repository uses Apache-2.0. Other principal references: Xu arXiv:2611.34546v1, §§7.1–7.3; Knausgård arXiv:2609.33043v1 and 2610.08965v1; Baluyot–Goldston–Suriajaya–Turnage-Butterbaugh arXiv:2501.14545v3. This supplement does not reassign the authorship of the original source.

## Reproduction

The successful V035 rational replay jobs used CPython 3.12.16, NumPy 2.6.0 and SciPy 1.18.1. Use a single BLAS thread for efficiency and numerical witness selection; the final bounds are exact rational. Older initial jobs were run using the workflow environments saved on GitHub. Witness selection may differ between platforms; no solver result is itself a proof.

- Validate all file digests with SHA256SUMS.
- The package contains source code in research/ subdirectories and saved accepted region records in evidence/.
- From package root the original 24-region rational *tiling* check (using the records of original exact and outward-rounded jobs):
  python research/v029_mixed_packing/coverage.py --original evidence/original --taylor evidence/taylor --ulp evidence/ulp --out coverage-recheck.json
  (the curvature artifacts are nested under evidence/ulp/curvature). This checks tiling and declared margins; independent rational witness recomputation is separately required.
- To rerun an entire previously IEEE-certified region using rational arithmetic, choose any one of the nine original region result.json files in evidence/ulp (for those used in final common cover, see evidence/rational-final). Run the offline wrapper with the following script and sharding arguments 0,1,2,3:
  python research/v029_mixed_packing/v035_offline.py --source upstream/Solution.lean research/v029_mixed_packing/v035_rational_replay.py --artifact evidence/ulp/curvature/curvature-212-0/result.json --parts 4 --shard 0 --out rational-recheck.json
- Original stronger rational regional proofs can be regenerated with combined_cert.py --l L --c C --r R --box B --out result.json (depending on script version, see --help) via the same offline wrapper. V035's exact rational replay covers all formerly IEEE-dependent leaves. The accepted 15 original stronger regions are already rational.
- Recheck rank-three localizer with v035_rank3_cert.py --l 1 --r 1 --out result.json via offline wrapper; repeat for 1,2 and 2,2.
- Recompute the exact moment trace and projection via detector_projection.py via offline wrapper. Its output exact rational fractions, not only printed decimals, support the tighter ceilings. No external model or API is used.
- Lean 4.19.0/Mathlib v4.19.0: from research/v029_mixed_packing/lean, use lake update; lake exe cache get; lake env lean V034.lean; lake env lean V035.lean; lake env lean V035Rank3.lean. These check precisely the finite/algebra statements; not end-to-end strengthened zeta theorem.

## Provenance of saved evidence

- V032 original 52634637069, joint Taylor 52635327850, outward 52635916299, curvature 52638704594, tail 52639168383, combined cover 52643473720.
- V034 source and endpoint audit 52644772133 and 52645288218, incidence/glue 52645173826, exact concrete frontier 52646010147.
- V035 independent rational replay/moment check 52647829181, aggregate 52649109361, symbolic Lean 52648474035, rank-three exact interval proof 52648974205 and final 52649227857.
All these workflow runs are in the public experimental branch of blaugelbolic-create/crystalline-lean-public-ci. GitHub artifacts themselves are retained for a limited time; this bundle freezes their actual contents.

The numerical gluing and asymmetric search artifacts, if included, are diagnostics only, not accepted global inequalities. No external publication, leaderboard submission or main-branch change is implied by this archive.
