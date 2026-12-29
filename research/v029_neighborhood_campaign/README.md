# V029 joint-neighborhood campaign

This campaign extends the initial independent reproduction. It runs eight independent standard CPU jobs:
- Odlyzko's first 100,000 ordinates, and three 10,000-ordinate blocks near index 10^12, 10^21, 10^22. All source data come from [the author's table page](https://www-users.cse.umn.edu/~odlyzko/zeta_tables/); raw data are hashed, not republished.
- Four shards of periodic adversarial models. Each model has 169 counted zeros per period, of which 24 sites are double, giving s=121/169≈0.715976, d=145/169≈0.857988, B=1+48/169≈1.284024. This is compatible with the current scalar inequalities but below the V029 0.71604 target. Five multiplicity distributions and two seeds per shard are optimized against ten consecutive Fourier-power bins on (0,1]. L-BFGS-B changes positions within disjoint counted cells to fit the short-law bin mass. The full Fourier short law is *not* proved by this finite fit, and the synthetic models are not claimed to be possible zeta zeros.

Each data block tests baseline geometry and six adjacent-pair coalescence schemes (smallest, largest, random, periodic, clustered, phase-aligned). Coalescing two real ordinates at their midpoint creates **counterfactual** double sites, not detected multiple zeros. Every available interior center in each scheme receives a cheap phase-coverage check; 160 prespecified stratified sites per scheme receive full original-dual least-squares tests at radii 10 and 25, with separate minima at radius 10. For periodic models all 24 double sites are tested before and after the spectral optimization. We also evaluate the corresponding pair statistic; on finite data the positive pair statistic is truncated at radius 50 and cannot be equated to an asymptotic full pair law.

The intended falsification: can failure-profile multiplicities and approximately short-law-compatible spectral masses coexist with very small localizer slack when all neighbor values are coupled? Model optimization here only fits ten bins, not the full short law, nor the complete detector/moment certificate. Thus even a strong numerical result is a research diagnostic, not a proof of an improved asymptotic percentage.

Run with Python 3.12, NumPy 2.2.6, SciPy 1.15.3:
`python research/v029_neighborhood_campaign/campaign.py --case zeros3 --out result.json`.
Raw source hash, packet checks, seed, counts, per-center measurements and per-model data are retained in the CI artifacts.
