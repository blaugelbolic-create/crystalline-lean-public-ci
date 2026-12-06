# Explicit leading coefficient of the geometric/depth global bound

Status: conventional asymptotic evaluation, based on the verified finite
theorems. Not a new asymptotic Lean theorem; independent source and
novelty review remain open. No lower bound on the actual remainder.

Finite theorem: SharpCrystalline.geometric_depth_divlog_star and
geometric_depth_divlog_window, run 47677468785, revision
5d67922b20d4c4b4664fbc3f62cf21678a3e0340.
The concrete envelope is independently verified in run 47686177229
at 9e95a21c599a9388fb63a139154d38ab9df80409:
depthGaugeEnvelope_star and the two cap monotonicity lemmas.

Fix P and write L=log b, u=log x1, y=log x. For original admissible
Data D, B0=fa L^3/(mk), k=r+1-m, m=Theta(sqrt(x)),
k=Theta(x^5), a>=xb, u^6<=L<=x^(1/100). Use the same
parameters, analytic window and thick places as v0.4.

Take the empty certified saving set for the leading bound, so R=RF.
All earlier exact finite savings can still be retained by choosing
a different finite set E of primes, with RF-Delta_E<=RF.
Expanding the verified endpoint, with K_A the concrete gauge
envelope cap and K_I the depth cap, yields

  m rem <= 2(r/k)fa L^2
       + mk J_* + m(r+k)RF + 2mk A_V
       + (10m^2+2mk+m^2 t)x^999 + b
       + 200fa L + L_s + L_l + 2K_A
       + 5x^99 + 10 log(1+b^2)K_I.

Each term other than the displayed first term is at most O_P(fa L),
uniformly over the original admissible data. Specifically, as in
v0.4 Section 7, mk J_*=o_P(fa L);
m(r+k)RF=O_P(fa L), using the ordinary factorial cap and m^2 b1=O(a);
2mk A_V=O_P(fa); all fixed polynomial terms are negligible because
a>=xb and L>=u^6 with u>=10^6 log x.
The direct short-column and level estimates give L_s=O_P(fa y)
and L_l=O_P(fa L).

For the upper side, the verified concrete envelope cap does not
exceed the geometric cap. The previously documented geometric
summation (research/geometric-gauge-budget.md, now using the
unconditional verified finite supplier) gives
K_A<=480fa L+O_P(fa(1+u)^2)=O_P(fa L).
Clipping at zero is harmless on the nonsplit support, since each
geometric error, transfer, reserve and collision contribution is
nonnegative there. The exceptional e=0 term is retained.
The depth summation gives K_I=O_P(fa), even using only the elementary
Chebyshev estimate in that note, so the subsequent translate
amplification remains O_P(fa L). The sharper fixed-conductor
density estimate in research/served-prime-density.md is not needed
for the quadratic-order conclusion.

Since r/k=1+(m-1)/k=1+O(x^(-9/2)), its excess times L^2 is O(L),
indeed o(L), by L<=x^(1/100).

Consequently the uniform conventional bound is

  m rem <= 2fa L^2 + O_P(fa L).

This is sharper than a bare O_P(fa L^2) upper bound. The coefficient
2 refers to the displayed verified upper-budget construction, not
to an asymptotic equality, a sharp lower bound, or an intrinsic
obstruction for the actual remainder.

At the unchanged original analytic window with fixed epsilon,
L=x^epsilon, m>=sqrt(x), f/|T|<=phi(N0)L, the verified normalization
and the original window-selection argument give the conventional bound

  primeError(P.d,N0,x)
    <= 2 phi(N0) x^(3 epsilon-1/2)
       + O_(P,epsilon)(phi(N0) x^(2 epsilon-1/2))
       + eta_window,

where eta_window is the original one-sided window error. No new
data-existence statement is invoked; no improvement to GRH itself
is asserted. In comparison with v0.4 this removes the polylogarithmic
factor at the same fixed epsilon and makes the leading upper
coefficient explicit. All prime sums and uniform evaluations need
independent review before promoting a manuscript version.

The quadratic comparison budget remains the unique quadratic
contribution in this explicit upper bound. To achieve linear order,
a sufficient route is a replacement comparison supplier with
A_G=O_P(r B0/L^2). This is not a necessary condition for every
possible different global proof.
