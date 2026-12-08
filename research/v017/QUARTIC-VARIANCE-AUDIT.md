# Positive quartic variance witnesses and literature gate — 2026-12-08

The following improves the sufficient test of manuscript v0.17, Cor. 8.2,
not the actual prime variance. Keep the original quadratic test and all
previous proofs. For A in (1,3/2), choose the probability density
g(u) = [1-b P_2(2u/A-1)-d P_4(2u/A-1)]/A on [0,A], zero elsewhere.
P_j denotes the ordinary Legendre polynomial. The inequality |P_j|<=1
on [-1,1] and b+d<1 prove positivity; orthogonality proves unit mass.
Thus the hypotheses on g of Theorem 8.1 and the weight calculation of
Theorem 10.1 hold for each new witness, with the same smooth compact f.

For c=7/6, use pi<355/113 and the alternating sine lower polynomial through
degree seven. With J,C,C0 defined in v0.17, the interval criterion yields
a certified conditional lower proportion 2-J-(B F_upper-1)C from
limsup V_T/(s c_f log(T) C) <= B under RH.

| A | b | d | B | rigorous conditional lower proportion |
|---|---|---|---|---|
| 61/50 | 679/1000 | 299/1000 | 143/100 | >0.715129 |
| 31/25 | 695/1000 | 277/1000 | 5/4 | >0.720973 |

The exact arithmetic is in check_quartic_variance_gate.py. Under Dirichlet
GRH, the joint projection of Theorem 10.1 gives the equivalent residual
threshold B-D(1/2)/C, where D(1/2)=3 C0/2-C. The first is approximately
0.9995911961; the second 0.8261911752. These concern DIFFERENT weighted
norms from the original witness, so the numerical increase of B alone
is not an increase of a common absolute energy allowance.

Literature status checked 2026-12-08:
* Xu, arXiv:2611.34546, 25 Nov 2026, claims 71.274066% under RH using
  local multiplicity tests and mixed moments. https://arxiv.org/abs/2611.34546
* Knausgard, Distinct zeros beyond 6/7, claims >71.46% under RH with
  zero-dependent tests, mollified derivatives, and SDP.
  https://www.alphaxiv.org/abs/2611.riemann-zeta-distinct-zeros
* Riemannzeta.fun reports 71.49180384% on 6 Dec, with kernel certificate.
  https://www.riemannzeta.fun/challenges/simple-zeros
  This is a reported leaderboard result, not an independently replayed proof.
  The previous alternate 71.28% gate no longer beats the benchmark.
* Carneiro–Chandee–Chirre–Milinovich, arXiv:2108.09258v2, Cor.4, give
  upper 1.4283 beta log^2(T)/T for J(beta,T) at large beta under RH.
  This is NOT B=1.4283 for our narrow weight supported at 1<=v<=A<1.5.
  No such substitution or subtraction of two upper bounds is valid.
  https://arxiv.org/abs/2108.09258

The new test functions improve the conditional conversion of real prime
variance to simplicity, not a proved simplicity record. The original
analytic transfer and countermodel in sections 9–10 are unaffected.
No claim of novelty of Legendre polynomials, SDP, or a full literature audit.
