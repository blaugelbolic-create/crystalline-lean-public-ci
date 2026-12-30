# V035 — Preprint readiness, provenance and stronger reusable frontier

30 December 2026. **Recommendation:** scientifically preprint-worthy; do not describe the whole new analytic theorem as kernel-verified. The independent rational replay is now complete. Prepare the manuscript and supplement, and complete a fresh adversarial source-transfer review before releasing the definitive version. No publication or submission is authorized by this audit.

## 1. Substantive result and appropriate novelty

V034 is not merely a re-rounding or tuning of the December 29 original bound. It restores selected positive rank-one neighbor atoms in the actual 104-dimensional localizer before the source's PSD nonnegativity inequality discards them, binds the shared 68 real coordinates across incidences, and charges their aggregate cost to the actual normalized moments and short pair law. The local-to-global transfer retains the original error majorant. It yields two quantities at once (simple and distinct zeros), and quantitative stability for higher multiplicity under the exact relationship \(2d=1+s-e,\ q=d-s,\ B=2-s+3e+U\).

This is **not the first use of nearby zeros** in this subject. Compare explicitly:
- [Xu, arXiv:2611.34546v1, §§7.1–7.3](https://arxiv.org/html/2611.34546v1): retains a scalar residual contribution at multiple zeros and uses a three-double-site packing lemma. The idea of positive neighbor information and overlapping triples is prior art.
- [Knausgård, arXiv:2609.33043v1](https://arxiv.org/html/2609.33043v1): retained matrix overlap corrections with clipping; [arXiv:2610.08965v1](https://arxiv.org/html/2610.08965v1) uses seven/eight-site geometry and telescoping storage potentials. Generic pair-packing and telescoping potentials are not novel here.
- [Knausgård November 28 paper](https://www.alphaxiv.org/abs/2611.riemann-zeta-distinct-zeros) combines zero-specific window matrices, moments and detectors.
- [Pinned December 29 source](https://github.com/josusanmartin/riemann/blob/6c5798669c947e9f76fda4c888e5a3658e4a00c4/submissions/knausgard-rh-two-level-hats-distinct/proof/Solution.lean) gives 85.763152378920% distinct; its structural data and complete proof explicitly credited. The augmentation of the actual high-dimensional certificate, all-multiple common factor, exact joint moment/pair budget, conservative interval certificate, and coupled simple/distinct frontier are the specific contributions. Do not claim priority for general positive-neighbor methods. Independent novelty search and referee review still desirable.

Current public comparison [challenge index](https://www.riemannzeta.fun/challenges), retrieved Dec 30: distinct 85.7631523789%, simple 71.5248243417% (some cached leaderboard responses give older simple scores). These are a comparison with an independently kernel-ranked track, **not** evidence that V034 is an accepted new record.

## 2. Conservative and projected bounds

The V034 ordinary-mathematics proof uses RH and the pinned original analytic certificate, including its endpoint limit/moments. The independently certified geometry is 24/24 rectangles, 68,646 leaves plus 352 tail intervals; the exact counting/aggregation has independent Lean proofs. The entire strengthened analytic zeta theorem has not been kernel-checked.

For clarity, use the simpler all-zero allowance \(C=41\) as main theorem (no extra detector projection required). State projected \(C=31\) as a separate refinement. Both have a strictly positive margin below their actual exact moment traces, so the fixed-parameter endpoint procedure is valid. V035's independent moment job rechecks the exact rational values and tighter rational ceilings \(C=40.26042\) and \(C=30.4247\); their exact consequences are:
| allowance | simple | distinct, \(B\le4/3\) |
| --- | ---: | ---: |
| 41 | 71.6118855710% | 85.7966388049% |
| 31 | 71.6178124635% | 85.7995911003% |
| 40.26042 | 71.6123239121% | 85.7968571508% |
| 30.4247 | 71.6181534376% | 85.7997609458% |

All values are ordinary analytic consequences of V034 with exact certified local and arithmetic premises. Tight ceilings are a small, rigorously justified improvement if the exact trace check passes; do not make a larger claim from rounded decimal arithmetic. Preserve exact fractions in theorem or supplement. The optional second-moment cap \(1.285\) is not needed for the main distinct result and should remain a separate conditional corollary.

## 3. Reusable theorem rather than a single tuned number

For abstract certificate coefficients \(b,a_1,a,G\), where \(b=d_0-\beta-K-rC\), assume
\[
 b+a_1d+a q+G(B-2)\le d,\qquad
 2d=1+s-e,\quad q=d-s,\quad B=2-s+3e+U .
\]
Then the exact general simple frontier is
\[
 (1-a_1-a+2(a+G))s\ge
 2b-(1-a_1-a)+(1-a_1-a+6G)e+2GU.
\]
If \(B\le M,\ U,G\ge0,\ 2G-a\le0\), the same premise gives
\[
 (1-a_1+2a)d\ge b+(a+G)+(2G-a)(M-3)/2.
\]
The proof is direct substitution, using \(e\le d+(M-3)/2\) and the sign of \(2G-a\). This allows any improved localizer, moment cap or conserved pair bound to be plugged into the abstract frontier without redoing the counting proof. The general symbolic implication is being kernel-checked in V035.lean.

## 4. Publication gate checklist

**Required before definitive release**
1. State the actual theorem, dyadic and cumulative, RH hypothesis, and exact dependence on the pinned original analytic proof (not merely the published distinct percentage). Show the full retained atom identity, source lower-bound sign, trace error control, common phase, block diagonal, factor-map binding, height majorant and correct fixed-\(\psi,\theta\) order of limits. Explain the common center norm penalty and all-multiple labeling. V034 now supplies the full ordinary-math derivation; a fresh independent review must try to falsify it.
2. Independent exact verifier. V032/V033 original certificates use rational/fixed-point arithmetic and, on nine necessary regions, outward IEEE-754 enclosures. Coverage verifies the retained leaf tilings, not by itself the analytic margin. To avoid a trusted floating-point interval dependency in the preprint, V035 has independently rechecked **every leaf in these nine regions** in rational arithmetic with independent witness selection and explicit overflow checks. All passed (see §7). All original 15 rational regions remain valid for the weaker common constants. Do not call the new full audit complete until actual artifacts of every shard pass.
3. Full reproduction manifest, stable versions and digests. Source bytes from commit above have SHA256 \`0da025d6566551886ec217c4c19f2c8335ae256cb6a81e5a0130c8b0d25c5784\`; unpacked text packet 8,179,588 bytes FNV32 2447489381. Keep source commit, full source proof URL, Python/NumPy/SciPy versions, exact coefficients, program versions, run IDs and aggregate proof output. For proof archive include code and actual retained rectangle/interval records, not only logs or dashboard screenshots. Solver only proposes a witness; all final inequalities are certified, no floating optimum trusted. Optionally add compact solver-free witness replay for independent reviewers. 
4. Attribution: original Solution.lean declares Kristian Muri Knausgård and SPDX Apache-2.0; the containing repository has an MIT top-level license; our repository Apache-2.0. Preserve original notices for any reused source or derived code, credit Xu and all antecedents, document changes, retain the pinned source rather than misrepresent its authorship. AI-assisted research disclosure should be explicit.
5. Present a table of ablations: pinned \(d_0\), elementary \(s\ge2d-1\); V032 conservative local geometry; V033 pair tails; V034 all-multiple stability and distinct frontier; detector budget refinement; open V035 gluing search **not included** in the established main theorem unless a new uniform certificate passes. Separate mathematical statements, interval proof, and numerical falsification.
6. No conclusion that RH, GRH or original V029 signed-prime H has been proved. A formal scalar lemma with standard Lean axioms does not mean the complete analytic theorem is formalized. State computer assistance and the exact remaining formal integration. Do not claim an externally accepted leaderboard record. Independent expert review and full end-to-end Lean would materially improve the paper; they are not prerequisites for a responsibly marked preliminary preprint, but the definitive result requires rigorous reproducibility and adversarial audit.

**Proposed paper architecture (English)**
Title: *Retaining Positive Localizer Atoms: Coupled Certificates for Simple and Distinct Zeta Zeros*.
1. Results and relation to Xu/Knausgård, exact hypotheses and comparison.
2. Abstract retained-atom lemma and multi-budget finite incidence theorem.
3. Source-specific coordinate/window/Gram identification with provenance.
4. Certified mixed-neighbor local inequalities, tails and verification details.
5. Analytic gluing to dyadic and cumulative density, exact joint frontier, moment projection.
6. Limitations, exact zero-discrepancy counterexample, compatibility defect as a future extension.
Appendices: exact arithmetic, coefficient tables or decoder, clean reproduction instructions, proof artifact checksums, Lean scope. Author Oliver Tuma, no publication yet.

## 5. Next innovation: exploit existing central slack and common coefficients

The V034 square-completion identity proves an actual additional compatibility cost when separately optimized local pieces are forced to share the same center coordinate. It cannot have a positive universal raw minimum (all gap lengths 40 is an exact zero counterexample). The sharp new idea is to combine the **already certified, nonnegative central-double triple slack** with only **one** of the two shared-vector discrepancies:
\[
  \mathrm{slack}_{l,2,r}(g,h)+2D_{0,R}(g,h,k)+\xi(g+h+k)\ge c ,
\]
where the discrepancy is from jointly minimizing the symmetric half-neighbor piece and right-side piece with next-neighbor label \(R\). All selected pieces share the same actual \(p\); the full three-piece discrepancy dominates this two-piece discrepancy. Central-double triple slack is used at most once per labeled multiple center. Sliding three-gap lengths on this subset cost at most \(3\) times the total length, not \(4\). Thus a certified inequality of this form would add \(cq-3\xi\) to the existing global inequality, with no second moment or pair budget reuse. Outside \(g+h+k\ge c/\xi\), nonnegativity alone proves it. Inside the compact region, the already certified triple slack and length term can prune, and a rational dual interval proof can bound the remaining common-center difference. Numerical grids alone are not proof.

A second direction is a new purely two-dimensional localizer rearrangement: combine the central symmetric and right adjacent pieces at the same coefficient vector, explicitly discard the right second-neighbor term, retain the left-side second neighbor without duplication, and fit potentials and pair/length budgets anew. Although one positive atom is dropped, less artificial independence may still yield a stronger bound; test adversarially before investing in continuous verification.

The two candidates are independent of the exact rational replay. V035 runs a bounded numerical adversary campaign and a 2D rearrangement search; no new global percentage from these searches is claimed until continuous certification.


## 6. Verified V035 updates (01:47 CET)

**Exact general theorem:** [Lean run 52648474035](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/actions/runs/52648474035) passes simple_frontier, distinct_frontier and budget_monotone with only the standard axioms. The first attempt failed to normalize polynomial products in linarith; the explicit ring-normalized proof was then accepted. These reusable symbolic implications are strictly more general than the two previously fixed rational numbers.

**Exact tighter endpoint budgets:** the moment job in [52647829181](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/actions/runs/52647829181) recomputed all 36 diagonals and exact real projection. It verified the strict rational ceilings \(C=2013021/50000\) and \(C=304247/10000\). For the latter, exact fractions are \(s\ge89720674023077/125276441400000,\ d\ge30826533864011/35928461250000\), i.e. 71.6181534376% simple and 85.7997609458% distinct. For the former \(s\ge89713371000977/125276441400000,\ d\ge215778434025977/251499228750000\), i.e. 71.6123239121% and 85.7968571508%. These are exact scalar corollaries of V034, not additional analytical assumptions. The whole analytic theorem still depends on the audited original source certificate.

**One-direction 3D glue:** 85,184 grid configurations across eight labels followed by 112 continuous local adversarial starts. The best grid candidate with \(\xi=10^{-7}\) initially gave \(c\approx0.00039684\), but continuous falsification reduced it to \(c\approx0.00025332\); the latter numerical candidate would give 71.624853486% simple. Its tiny length coefficient makes the compact interval proof domain very large, and the continuous local search did not exhaust it. It is not a certified improvement. A larger \(\xi\), tail-specific analytic bound, and continuous proof on active slack regions are needed.

**Asymmetric 2D rearrangement:** [run 52648237644](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/actions/runs/52648237644) tested 52,488 grid cases and three continuous cutting passes. Last candidate only 71.6121144% before certification, with a negative continuous margin; it does not outperform established V034. Dropping the right remote neighbor to lower the dimension is not a productive replacement with those coefficients.

**Independent rational replay:** completed [run 52647829181](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/actions/runs/52647829181). All 36 shards passed; see the aggregate and exact counts in §7.

**New, more economical one-dimensional route:** retain the *actual* positive third-neighbor source atom, omitted from the geometric localizer in V034, inside the already used rank-three pair payment. For rank-three labels \(l,r\), use
\[
 2l r\sum_\alpha\gamma_\alpha K_\alpha(t)
 +2\,1_{l=2}J_\mu((t),(r))
 +2\,1_{r=2}J_\mu((-t),(l))
 +b_3't \ge c_3'+y_3'(1_{l=2}+1_{r=2}).
\]
There are only three unordered label patterns, and the sign reversal is the existing conjugate-coordinate symmetry. This *replaces* the rank-three pair-only inequality (no reuse), uses additional source geometry disjoint from ranks one and two, and pays an additional moment fee at most \(2\mu C\), since a multiple center has at most two rank-three incidences. Ranks 4–10 remain unchanged. Exact scalar update is \(a_1\mapsto a_1+c_3'-c_3,\ a_2\mapsto a_2+c_3'-c_3+2(y_3'-y_3),\ \beta\mapsto\beta+3(b_3'-b_3),\ r\mapsto r+2\mu\). This allows rigorous 1D continuous certificates, not a 3D/4D global reproof, if numerical falsification leaves a positive net gain. Search and exact certificate are separate stages.


## 7. Full rational replacement of the IEEE interval layer — PASS

[Complete replay aggregation run 52649109361](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/actions/runs/52649109361) verifies all **36 shards across the 9 regions previously relying on IEEE outward enclosures**. Every one of their 47,946 original leaves was independently certified with exact rational interval inequalities, with zero refinement required. The remaining 15 regions of the original complete 68,646-leaf cover were already rational. Thus the original conservative V032/V033 continuous inequalities now have a complete exact-rational replay; no binary64 interval comparison needs to be trusted. Numerical solves still propose witnesses, but no solver optimum is accepted as an inequality. The aggregate confirms shard indices, identical input artifact SHA256 per region, exact partition of input leaves, nonnegative exact margins, and counts. This closes the major computational publication gate. Preserve both original and replay workflows and artifacts, and the proved global cover. The independent analytic review/full theorem Lean integration remains separate.

## 8. Positive new global refinement — third-neighbor source atom

[Continuous rank-three exact certificate run 52648974205](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/actions/runs/52648974205) passed all three label cases using exact rational interval duals: 57 leaves for 11, 190 for 12, 353 for 22 (**600 total**). Minimum accepted margins respectively \(8.2398431\cdot10^{-10},1.4632553\cdot10^{-7},3.0698544\cdot10^{-7}\). These are not just numerical samples. The new constants are
\[
 b_3'=2.054\cdot10^{-5},\quad c_3'=6.61\cdot10^{-5},\quad y_3'=1.013\cdot10^{-4},\quad \mu=10^{-7}.
\]
The initial 7-setting search and continuous minimization are separately recorded in [run 52648710206](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/actions/runs/52648710206); rounded constants leave a positive interval margin. The exact proof covers \([0,(c_3'+y_3'(1_{l=2}+1_{r=2}))/b_3']\), with length alone proving the rest. The two orientations for 12 and 21 follow by conjugation and reversal of the shared coordinates. This proof retains third-neighbor matrix atoms, not merely third-neighbor pair energy: the original positive source decomposition in V034 §2 allows any finite neighbor selection. The two-sided additional norm fee is at most \(2\mu C\), by the same incidence ledger. The old rank-three pair-only inequality is replaced, and ranks 4–10 remain unchanged. No pair or localizer atom is counted twice.

The exact revised coefficients are \(a_1=240847/50000000,\ a_2=774533/50000000,\ \beta'=420011/100000000,\ r'=1/312500\), with the old two \(\gamma_\alpha\). Using the V035 tight projected ceiling \(C=304247/10000\) gives the fractions
\[
 s\ge\frac{89739252625427}{125297466525000}=0.7162096338757317\ldots,\qquad
 d\ge\frac{215867023900427}{251591298750000}=0.8580067155459485\ldots
\]
with classical \(M=4/3\), i.e. **71.6209633876% simple and 85.8006715546% distinct**. Without detector projection \(C=2013021/50000\), the fractions are \(12818780390741/17899638075000\) and \(215859234010187/251591298750000\), i.e. 71.6147462705% and 85.7975753067%. These improve on the V035 tight-budget-only conclusions without adding any analytic hypothesis. They are conditional on RH and the same pinned source identities and ordinary-math transfer. The independent final aggregate and concrete coefficient Lean check both passed in [run 52649227857](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/actions/runs/52649227857), standard axioms only. The analytic source-transfer proof is still not kernel-formalized.

This additional proof has demonstrable value: it crosses 71.62% in the projected version while strengthening the distinct bound, with only 600 new one-dimensional intervals, rather than a new 3D/4D global reproof. It is an incremental quantitative improvement, not a proof of RH. No claim is made that the numerical three-dimensional gluing candidate has been certified.

## 9. Reproduction bundle preparation

The complete source-pinned offline wrapper and reproduction manifest are in [V035_REPRODUCE.md](V035_REPRODUCE.md). The supplement workflow assembles actual saved local proof artifacts, exact rational replay reports, source audit excerpts, final arithmetic certificates and unchanged Apache-2.0 upstream source with SHA256 manifest. It also reruns the original exact cover and one local rank-three certificate offline. This is a preparatory reproducibility archive, not a publication.

## 10. Verified preliminary supplement

[Package workflow 52649621308](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/actions/runs/52649621308) succeeded. [Download the archived ZIP artifact](https://github.com/blaugelbolic-create/crystalline-lean-public-ci/actions/runs/52649621308/artifacts/18199521045): `Tuma_Localizer_Transfer_V035_Supplement.zip`, 139 files, approximately 2.7 MB, SHA256 `e132067d7bc0085e992ab3b3a7a2f363cd629ada7135740eb14cc692b6ee8d66`. Internal SHA256 manifest verified; upstream source pin verified; complete 24/24 coverage independently checked offline from the archive and one rank-three case reproduced offline. The archive is a preliminary technical supplement, not a released manuscript. Its GitHub artifact retention is limited; save the ZIP when preparing the Zenodo supplement.
