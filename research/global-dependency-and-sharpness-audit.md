# Global dependency audit: separate theorem strength, finite budgets, and attainable scale

Source pin: lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207.
Verified full exact endpoint: 17dbfbd2354746c945cf9cee2e4a19bfeb0d4b17
(run 47724705725). Verified suppliers and assembly:
f700480fac9077ccb5cdfbe22ea5711ae97a1ec4 (run 47761884312),
including dynamic_thick_supply, auxiliary_prime_supply, data_from_suppliers
and all 65 baseline declaration/axiom profiles. The analytic prime-window
existence and full uniform asymptotic evaluation are conventional proofs,
not new kernel certificates. No new GRH theorem is claimed.

## 1. Exact dependency and independent baseline

Write y=log x, u=log x1, L=log b, T=towerDeg(s), H=thick,
Delta=T/|H|, phi=phi(N0), f=phi*T. The exact remainder identity
in New/Endgame/ShortAndEnough.lean gives
 R(x)=m*rem/(m*a*|H|)+R(x1)-Delta*R_1(x1).
Original New/Main.lean star_inequality gives m*rem<=fa L^5.
New full_exact_star and the separately audited uniform bound give
m*rem<=C_P fa L. Neither changes the definition of R.
The polar selection needs only 0<|H|, Delta<=exp(t), t=10^6 y,
and initial u>=t^2. The selected u' in [t,t^2] preserves L,
m,s,|H| and all Data.scale constraints. The estimate uses the
same datum AFTER selection, including its new level and weights.
Thus original and new budget bounds are valid on the same D'.
Their global minimum is safe; no independent local witness minima.

At L=t^12, both give the leading exp((2sqrt(22)+o(1))*sqrt(y log y))
density loss. The old displayed multiplier is phi*L^5 Delta/m,
the new one C_P phi*L Delta/m. The improvement in the first
budget term is a factor L^4/C_P, not a bound on the actual error's
improvement. Leading density exponent comes from the scale-density
decoupling, NOT from the crystalline loss bound. This is a regression
against the false implication that a locally sharper estimate must
improve the leading exponent. Keep both finite budget routes.

## 2. Classical auxiliary-prime existence without a new contour lemma

Fix M=N0*d, 4|M, q=M^k. For k>=2 every real character of q
factors through M^2: CRT, odd prime power kernel of odd order,
and 2-adic kernel contained in the squares (1 mod 8).
All prime supports agree, so the real inducing L-functions are
a fixed finite family; real zeros stay a fixed positive distance
from 1 by Dirichlet nonvanishing and isolation of zeros. The standard
effective PNT in progressions with the exceptional term displayed,
for q<=exp(c sqrt(log X)), has error O(X exp(-c' sqrt(log X))).
For example Montgomery--Vaughan MNT I, the classical zero-free-region
and explicit-formula treatment; see also
https://openmaths.org/courses/NT-DIRL/NT-DIRL-09.html theorem 2.1.
Absorb the exceptional term for this fixed-base family. Remove prime
powers at cost O(sqrt(X) log^2 X). Uniformly for log q=O_P(y) and
U>=100 L with L=t^12 (or L=(K*t)^6 below),
 q*exp(-c' sqrt(U)) -> 0.
Then theta(e^(U+1);q,1)-theta(e^U;q,1)
 = (e-1)e^U/phi(q)+O_P(e^(U+1)exp(-c' sqrt U))>0.
So a prime occurs in (U,U+1] on the log scale, uniformly in ALL U
in the required range, including the class-group auxiliary windows.
There is no need to prove a new small-disk Gaussian-window theorem
for this application. This is an ordinary classical analytic input,
not use of GRH. A Lean formalization of this uniform PNT is not
provided here. The earlier self-contained Gaussian argument remains
an alternate source replay with weaker analytic library prerequisites.

The verified auxiliary_prime_supply obtains two distinct g_i
and piG of norm g0*g1 from classNumber(K)+1 disjoint windows
[10L+2iW,10L+2iW+W], W=sqrt(L), all inside [10L,11L].
Using the fixed-base PNT gives primes there, hence log G=20L+O_P(W).
This also supplies every level-prime window required by Data.

## 3. Behrend density with the actual source modulus 2^(s+1)

Choose dyadic m in [sqrt x,2sqrt x] and triadic r in [x^5,3x^5],
s=22 log_2 m, so log(2^s)=11y+O(1) and s<=32y eventually.
Use the *verified* coarse source order bound, not an assumption
about order mod 2^s. With A=N0*3^(floor(log_3 s)+5),
Q=floor(2^s/(A+2)), B=324s. The verified dynamic_thick_supply
requires (A+2)*(B*M_digit)^n<=2^s.
Take n nearest sqrt(2 log Q/log B), and
M_digit=floor(Q^(1/n)/B). Then Q->infty, n->infty, M_digit->infty,
log Q=11y+O_P(log y), log B=log y+O(1). The integer floor correction
n*O(B/Q^(1/n)) tends to zero. The actual source congruence and
three-term condition, including the 2^(s+1) map, are preserved by
the verified supplier. Its size >=M_digit^(n-2)/n implies
 log Delta <= n log B + 2 log Q/n + O_P(log y+log n)+o(1)
           = (2sqrt(22)+o_P(1))*sqrt(y log y).
In particular Delta<=exp(t) eventually without requiring Delta<=L.
The original scale L=t^12,u=t^2 satisfies all Data fields, and
data_from_suppliers now supplies the original Data record.
This closes the conventional existence argument from the standard
classical PNT; the asymptotic parameter selection is not kernel-checked.

## 4. A linear polar window and further reduction of L

Credit halasz_resonator rStation 301 for prior linear window compression.
The following independent direct derivation uses the source theorem
IsPolar.eventually_moment_le. Fix R>3 permitted simultaneously for
E and E'. Then for some fixed A and every nonnegative integer k,
 |E(v)|,|E'(v)|<=A exp(v) (v>=0),
 |integral v^k exp(-3v) E(v) dv|<=A k!/R^k, likewise E'.
Choose a>max(5/log(4/3),3/log(R/3)) and K>3+a log 3.
For large t and X in [0,exp(t)], let H(v)=E(v)-X E'(v),
k=ceil(a*t), J=k!/3^(k+1).
Then |integral v^k exp(-3v)H(v)|/(exp(-t)J)
 <= 6A exp(2t)*(3/R)^k ->0 uniformly.
Suppose H>exp(-t) throughout [t,Kt]. Outside this interval
|H|+exp(-t)<=C exp(t+v). On v<t, multiply the integrand
by exp(2(t-v))>=1; the normalized tail is at most
 C exp(4t)*(3/4)^(k+1). On v>Kt multiply by exp(v-Kt)>=1;
the normalized tail is at most C exp((2-K)t)*3^(k+1).
Both tend to zero uniformly. Hence the moment is at least
(1-o(1))*exp(-t)J, contradiction. Thus u in [t,Kt] exists.
For the original five scale constraints one may choose u=Kt,
L=(Kt)^6 initially and lower u with the same argument.
The first two constraints hold eventually for fixed P; the last
is equality, and 10^6 u<=L eventually. Auxiliary windows remain
available as above. The old/new logarithmic multipliers now have
powers 30 and 6 instead of 60 and 12; their ratio L^4 is
Theta_P((log x)^24). The absolute upper bound is tighter in
both routes, with the same leading density exponent. This does
not establish novelty over 301; its full text was inaccessible.

## 5. Classical GRH consequence and a non-circular sharpness benchmark

This section is deliberately a separate, *GRH-dependent* route.
It must not be used in the direct construction above.

Let A_P(s)=sum lambdaClass(d,N0,n)*n^(-s).
Character orthogonality gives a finite difference of Dirichlet
log derivatives. At s=1, A_P(s)=1/(phi(s-1))+a0+O(s-1).
The source definition logDerivMean(1) is a0-1/phi.
Mellin inversion of (1/n-1/x)_+ gives
  R(x)+log x/phi+logDerivMean(1)
  = (1/(2pi i)) integral_(c>1) A_P(s)*x^(s-1)/(s(s-1)) ds.
Shift to Re s=1/4 under Dirichlet GRH. Nonprimitive Euler
factors have zeros on Re s=0; trivial zeros are not crossed.
Use a sequence of horizontal heights away from the finite family's
zero ordinates, standard O_P(log^2(|t|+2)) log-derivative bounds,
and absolute zero counting N(T)=O_P(T log(T+2)).
The pole at 1 gives exactly the two removed main terms;
the residues on Re rho=1/2 give
  R(x)=sum_rho c_rho*x^(rho-1)/(rho*(rho-1))+O_P(x^(-3/4)),
where c_rho=(sum_xi ord_rho L(xi*chi_d)-ord_rho L(xi))/phi.
The sum is absolutely convergent. Hence |R(x)|=O_P(x^-1/2),
with no subexponential or logarithmic loss. The upstream GRH
theorem already claims this consequence via classical analysis.
The direct weak-density bound is therefore not a new improvement
in the mathematical strength of GRH. It is an improved independent
direct route and a finite-budget structural refinement.

There is an absolute-order obstruction to o(x^-1/2) for each fixed
admissible P under GRH. Since d is prime to N0, each primitive
conductor q_xi becomes d*q_xi on twisting by chi_d.
The symmetric Riemann--von Mangoldt counts up to |Im rho|<=T
therefore differ by phi*T*log d/pi+O_P(log(T+2)).
At least one nonzero-ordinate residue coefficient c_rho is nonzero.
The absolutely convergent Fourier series for x^(1/2)R(x) in log x
then has strictly positive long-interval mean square (orthogonality,
uniform absolute convergence). In particular limsup x^(1/2)|R(x)|>0.
This is NOT a one-sided lower bound; a nonzero constant-frequency
term can change signs. The pointwise exponent 1/2 is sharp in
absolute order conditional on GRH, and the density loss in the direct
method is not a property forced by the actual error.

## 6. Exact level-height feedback and the filling constraint

New/Endgame/ShortAndEnough.lean gives the exact equality
 h0-hmain+m*rem=T*(m*(jetSize(a)-mainAsk)-a log N).
Put Glog=log(gProd*rootDisc/(2pi)), wbar=mean log nominalWeight,
S(a)=log(a!)-a log a+a, delta=log N-logLevelTarget in [0,sqrt L].
The definition of bigOmega gives jetSize(a)-mainAsk=S(a)+a*(wbar+Glog).
Substitute logLevelTarget=m*(wbar+Glog)-Glog-7.5L:
 h0-hmain+m*rem=T*(m*S(a)+a*(Glog+7.5L-delta)).
This removes the apparently circular remainder from the exact level
residual. Classical Stirling gives S(a)=O(log a), positive for a>=1.
As Glog/L=gamma+o(1), gamma=log(gProd)/L in [20,22],
the residual is positive eventually and
 (h0-hmain+m*rem)/(faL)=(gamma+7.5)/phi+o_P(1).
Thus exact clipping cannot improve the leading level-height coefficient;
the potential difference from the old Stirling cap is only
O_P(T*a*sqrt L + T*m*log a). It cannot be counted as a second
leading saving. The genuine gauge improvement 4mfb ->3mfb+1
is independent (pending exact-level Lean verification).

Can one change the target by lambda*L to pay the whole height excess?
Not without checking Filling.IsAdmissible. In New/Filling/Setup.lean
the two energy constraints imply, for
 Q=log(mainEnergy/besselEnergy)/(f*k*L),
 11<=Q<=gamma-6-log(2)/(f*k*L).
From card_classes_filling and card_reducedImage_besselS
 (FillingAdmissible.lean, GlobalToLocal.lean),
 mainEnergy/besselEnergy =
   (N^k-1)^f*mass(E,k)*card BesselCoord /
   (besselDegree*mass(E,r)*gProd^(f*rho*(2k+2rho+1))).
Use DegreeBounds.log_filling_besselDegree_mem_Icc and
 Lib/SiegelWeil/Mass/MassRatio.abs_log_mass_ratio_sub_le.
Factorial sums cancel except f*log((k-1)!), which is o(fkL).
Since m=2(rho+1), r=k+m-1, the differences from replacing r by k
and each mass rank j by k are O_P(f*m^2*(L+log rootDisc)),
and the degree's x^-1 error is O(f*m*r/x); all o(fkL).
The retained main terms give, for a proposed shift log N =
 logLevelTarget+lambda*L+o(L),
 Q=gamma-7.5+lambda+theta+o_P(1),
 theta=log(card BesselCoord)/(fkL) >=0.
The source cardinal upper estimate even gives theta<=1.25.
Consequently the upper energy constraint requires
 lambda<=1.5-theta+o_P(1)<=1.5+o_P(1).
Eliminating the height term would need lambda≈gamma+7.5>=27.5.
This is impossible within the unchanged filling energy interface.
A larger N may improve height while violating spanning; the upper
constraint is a genuine feedback. This is a conventional asymptotic
necessary-condition analysis, not a proof of sufficiency for any
positive shift. It uses the original f,k,m and all mass normalizations.
Do not modify the source level choice or claim stronger spanning without
reconstructing all other IsAdmissible fields.

## 7. Research priorities and literature scope

The real remaining direct-method loss is Delta. To eliminate it,
one would need either a different combinatorial support condition
or a complete cost bound that scales with |H| instead of f.
Averaging many translated thick sets with positive weights cannot
remove Delta if each cost retains a common faL term: sum the
numerators and denominators, and the same ratio remains. This is a
scalar obstruction to that argument, not a theorem about all possible
geometric constructions. The terms that have a chance of reflecting
actual thick mass include the weight product in
TwistedHeckeType.norm_detCharAt_diagN_le, which presently replaces
each w_i(sigma) by 2b. However the kernel datum, Fourier witness,
row volume, and level-height term also involve all places/tops.
One local refinement cannot be assumed to remove the global loss.

Literature: rStation halasz_resonator 301/v1 and 312/v1 discuss
linear polar windows, dynamic Behrend and fixed-base prime windows.
Indexed descriptions report a bound with 6C in the exponent and
L exponential in sqrt(y log y). Full versions were inaccessible.
Dehaye--Fröhlich, arXiv:2612.04205, 2 Dec 2026 (updated text
dated 6 Dec), studies place normalization, exact determinant ratios,
hook/Giambelli identities and smaller size-condition exponents.
Relevant complementary structural work, not an established priority
comparison for our exact crystalline provider or finite bound.
The independent verification of upstream is documented at
https://math.mit.edu/~drew/shortgrh/ . The exact smoothed character
sums are described at https://andrewodesky.com/rh/s/def-smoothed-character-sums.html .
No new GRH proof or novelty claim. A full-source and literature audit,
uniform asymptotic Lean certificates, and comparison of the level
feedback with earlier proposed exact thresholds remain required.
