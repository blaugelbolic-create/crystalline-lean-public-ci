# V036 — coupling to the separately certified second-moment bound; sharpness audit

30 December 2026. **Status:** exact scalar corollary of V035 plus a separately kernel-verified RH-conditional theorem. The new source-localizer-to-zeta transfer in V034/V035 remains an ordinary-mathematics proof awaiting independent expert review and complete formal integration. This is not a new verification of RH or of the original V029 signed-prime criterion.

## 1. Pin the independent theorem, not the leaderboard rounded percentage

[Murray T Batchelor, batchelor-ig-227-second-moment-v1](https://www.riemannzeta.fun/submissions/batchelor-ig-227-second-moment-v1), verified 29 December 17:17 UTC, gives the reciprocal second-moment lower bound on both dyadic and cumulative intervals
```
10000000000000000000001 / 12847927443521709385041
```
under RH. [Attestation at commit 08539776b707d1a1ac7a9020cd259c7d8f857197](https://github.com/josusanmartin/riemann/blob/08539776b707d1a1ac7a9020cd259c7d8f857197/submissions/batchelor-ig-227-second-moment-v1/verification/attestation.json) records Lean and nanoda checks for candidate_critical_line_bound and its cumulative counterpart, standard axioms and RH foundation revision 72fead102f663d5c7a407964a13dc0cf9d977207. The submission notes explicitly identify RH as the assumption. We invoke this separately certified statement, not the proof by the compact RH foundation; we have not independently reviewed every line of its 227-coordinate analytic certificate.

Consequently B <= M = 12847927443521709385041/10000000000000000000001 = 1.284792744352171 in limiting normalized counted-multiplicity coordinates. The denominator is N with multiplicity, and the numerator sums squared multiplicity once per site, precisely the B in V035. No new joint distribution independence assumption is needed: the two inequalities hold for the same zeros in the same height windows.

## 2. Exact retained-information frontier

Use the original V035 endpoint inequality
```
d >= b + a1*d + a*q + G*(B-2)
q = d-s, 2d=1+s-e, B=3-2d+2e+U
e,U >= 0
```
with exact coefficients a1=240847/50000000, a=266843/25000000, G=831/250000, b=211572283450427/247500000000000 for C=304247/10000. The latter is reconstructed from d0, beta, the two short pair terms, and the moment penalty, rather than taken from a rounded percentage.

Unlike using only B <= M and dropping the remaining relations, substitute e=(B-3+2d-U)/2 exactly. This gives
```
(1-a1+2a) d >= b+(a+G)+(2G-a)(M-3)/2
                     + (a-2G)(M-B)/2 + a*U/2.
```
Equivalently, d >= D_M + (a-2G)/(2(1-a1+2a))*(M-B) + a/(2(1-a1+2a))*U. Every displayed correction is nonnegative. This retains both *defects*: distance to saturation of the independently certified second moment and the fourth-and-higher multiplicity contribution. Using M gives the exact projected lower bound
```
D_M = 2158912059893863140781905058520850427/2515912987500000000000251591298750000
    = 0.858102832101169...
```
or **85.8102832101169% distinct zeros**. V035's simple-zero bound remains **71.6209633875732%**; it does not follow from the moment cap alone. The extra source theorem is needed only for this sharper distinct refinement (V035's classical cap 4/3 remains a self-contained alternative for the paper).

## 3. Adversarial sharpness: the counting closure alone cannot do better

Construct abstract rational multiplicity histograms r_m = n_m/N, with r_m=0 for m>=4. These are formal count distributions, NOT assertions about actual zeta-zero locations, distances, or realizability under every microscopic localizer inequality. They attain the two aggregate optima exactly, so no additional algebraic rearrangement of the same endpoint inequality, the cap, and the nonnegative count identities can improve either optimum.

* Simple minimizer: r1=89739252625427/125297466525000, r2=35558213899573/250594933050000, r3=0. It has B=160855680424573/125297466525000 < M and e=U=0, and achieves d=215036719150427/250594933050000. The entire V035 endpoint inequality is an equality.
* Distinct minimizer: r1=601055695604095497115450234438350427/838637662500000000000083863766250000, r2=118163006185672146550920725877899573/838637662500000000000083863766250000, r3=1255954524560209782792177572100427/2515912987500000000000251591298750000. All are positive; r1+2r2+3r3=1, B=M, U=0, e=r3. This attains D_M and again saturates the V035 endpoint inequality. The counted mass at triple sites is about 0.1497613%. This is a counterexample to any improvement by merely optimizing the same reduced aggregate constraints. It does NOT rule out improved geometric or arithmetic constraints.

The optima arise at different abstract histograms. So the distinct refinement is not a new simple-zero improvement. Conversely the exact defect formula shows what shared information is required to exclude the distinct extremizer: a uniform quantitative cost when the second-moment cap is nearly saturated and U nearly vanishes. The simple extremizer requires a cost even with only simple and double sites. A shared-center discrepancy bound or a new joint weighted localizer certificate can in principle address these; proving a positive new bound requires actual uniform control, not the previous numerical grid.

## 4. Fresh checks of critical analytical interfaces

- Rechecked [Baluyot–Goldston–Suriajaya–Turnage-Butterbaugh, arXiv:2501.14545v3, §3, MT (3.2)](https://arxiv.org/html/2501.14545v3): the theorem expressly concerns T < gamma,gamma' <= 2T, with corrected O(T sqrt(log T)) error uniformly for 1<=x<=T. Integrate with u=log x/log T and triangle j_A, A=alpha*psi<1. The narrow exponential term has total mass 1 in normalized units; its limit is j_A(0)=1/A. The |u| term integrates to A/3. Under RH no horizontal exponents remain. Removing Lorentz weight is o(N): (1-w)*sinc^2(pi*A*Delta*log T/(2pi)) <= const_A/(log T)^2/(1+Delta^2). Unit-interval zero counts O(log T) bound the double sum by O(T log^2 T). This independently confirms the scale, the two-sided ordered pair factor and the distinction between coincident-site diagonal B and individual diagonal 1.
- Re-read V034 §§2–8 and V035 §8: the source atom is weighted by the true neighbor multiplicity, and the original counted-height average weights the center. For the new rank-three contribution, each ordered third-neighbor atom is distinct from ranks one and two. The ridge fee is 2*mu C rather than 4*mu C because the center weight 2 is already included in the counted norm budget C. Under actual center multiplicity >=2 its use is dominated. Old rank-three pair payment is replaced, not added. The large-gap proof is length-only because both kernels and retained ridge infima are nonnegative.
- Pair normalization, multiplicity identities and algebra are independently checked in the exact rational script. Source-insertion proof still requires fresh review against the original complete Lean source, not only the V034 transcription. The interval certificates have not been repeated.

## 5. Manuscript consequence

Include this as an optional theorem/corollary with pinned provenance and the sharpness countermodels section. Keep the classical 4/3 version as a separate base theorem, so a change in the second-moment record is not a hidden dependency. The count histogram witnesses are a useful limitation theorem for the method. No claim of priority for generic linear programming, no claimed new accepted record, and no publication or leaderboard submission.
