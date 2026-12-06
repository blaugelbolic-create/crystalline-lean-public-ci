# v0.5 follow-up: weak-density polynomial-log window composition

Date: 6 December 2026. Source-level mathematical reconstruction and
candidate Lean interface. No new RH proof, no independent priority
claim for Behrend or prime-window results. The end-to-end asymptotic
statement requires the upstream compact construction and the uniform
v0.5 asymptotic evaluation, which is conventional mathematics.

Sources: lsernau/grh-lean at 72fead102f663d5c7a407964a13dc0cf9d977207,
grh-compact/src/New/Data/{Different,DataExist,AdmissibleData}.lean,
New/Endgame/OneSidedCriterion.lean, New/Main.lean,
Lib/Analytic/Primes/AuxiliaryPrimes.lean.
Credit halasz_resonator, rStation papers 301/v1 and 312/v1 (December
2026) for the dynamic Behrend and quantitative prime-window advances.
312's indexed theorem 2, threshold and reviewer report were accessible;
the direct full-text page and the full text of 301 were inaccessible.
The arguments below are independently reconstructed from the visible
theorem and the pinned source, not a purported complete reading.

## 1. Fixed-base zero-free disk (classical analytic input)

Let M=N0*d be fixed, 4|M, q=M^k, k>=2. Real characters mod q factor
through M^2: the kernel of reduction on units consists of squares.
At odd primes the kernel has odd order; at 2 the congruence is 1 mod
2^(2v2(M)), hence 1 mod 8, and such units are squares modulo 2^(kv2(M)).
Apply CRT. The induced characters have the same Dirichlet series,
since the prime supports of M^k and M^2 coincide. Thus the pole-removed
L-functions for real characters belong to a fixed finite family.
Dirichlet nonvanishing at 1 and analyticity give a fixed disk and a
uniform bound for their logarithmic derivatives. This does not rule
out exceptional real zeros away from that disk.

For complex characters use the classical de la Vallee Poussin
zero-free region (e.g. Montgomery--Vaughan, Multiplicative Number
Theory I, ch. 11), with no exceptional zero for a nonreal character.
Take delta=c/(10 log q) sufficiently small; the disk centered at
s0=1+delta with radius 4delta is zero-free. Abel summation, periodic
partial sums bounded by q, and summing n<=q first give
|L(s,chi)|=O(log q) on this disk. Euler products at s0 give
|L(s0,chi)| >= 1/zeta(1+delta) >> delta. An analytic branch of
log L(s,chi)-log L(s0,chi) therefore has real part O(log log q).
Borel--Caratheodory on the disk of radius 4delta bounds it by
O(log log q) on the radius 3delta; Cauchy's derivative estimate at
|s-1|<=delta (within 2delta of s0) then gives
|L'/L(s,chi)|=O(log q log log q). Nonprimitive characters are
handled by their Euler factors or by the zero-free region for
the character modulo q. The classical zero-free-region theorem is
the substantive external analytic input, not GRH.

Consequently, for some c_M>0 and all sufficiently large k,
eta=c_M/(log q log log q)<=1/4 is a disk radius such that each
pole-removed L is nonzero and |z logDeriv Ltilde(1+z)|<=1/2 for
|z|<=eta. All constants are existence constants, not numerical ones.

## 2. General-radius Gaussian prime-window lemma

This is a direct replay in conventional mathematics of the
maximum-modulus argument in AuxiliaryPrimes.lean, with eta no
longer tied to W^(-1/2). Define A(1+z)=sum_{n=1 mod q}
Lambda(n)n^(-1-z), F(z)=z A(1+z), continued analytically by
(1-z sum_chi Ltilde'/Ltilde)/phi(q). Then F(0)=1/phi(q) and
|F(z)|<=2 on |z|<=eta. Suppose U>=max(W,eta^-1,4,C_pp/2),
where C_pp=sum_{p,j>=2} log(p)p^(-3j/4)<infty. Put D0=1/U.
A(1+D0)<=2U by positivity.

Assume no prime 1 mod q in the closed log window [U,U+W].
Let H(z)=F(z)-z sum_{log n<U} a_n n^(-1-z), a_n=Lambda(n)
if n=1 mod q, zero otherwise. Divide H by exp(K(z)), where
K(z)=2-Uz-(eta W/4)(1+z/eta)^2. On |z|=eta,
Re K=2-(U+tau)r, r=Re z, tau=W(1+r/eta)/2 in [0,W].

If r<=D0, Re K>=0 and each early term is bounded by the
corresponding positive term at D0 times exp(U(D0-r))<=exp(Re K):
1-tau*r>=0. Hence |H exp(-K)|<=2+2eta U<=U.
If r>D0, H is z times the positive-coefficient tail series
evaluated at 1+z. For log n>U+W compare to D0:
exp(-(U+W)(r-D0))<=exp(Re K), because (U+W)D0<=2
and tau<=W. In the gap the only nonzero terms are higher prime
powers; compare at 3/4, using exp(-U(1/4+r))<=exp(Re K)
since tau*r<=W eta<=U/4. The boundary bound is
eta(2U+C_pp)<=U. Thus the analytic function H exp(-K)
has boundary norm <=U. But its value at 0 is
exp(eta W/4-2)/phi(q)>U whenever
W>(4/eta)(log(phi(q)*U)+2), a contradiction.
This proves the quantitative window lemma subject to the classical
zero-free disk above. No estimate of primes by counting prime powers
is substituted; the gap prime powers are explicitly accounted for.

## 3. Reconstruct the datum at polynomial logarithmic scale

Let y=log x, t=10^6 y, L=log b=t^12, W=sqrt(L)=t^6.
Choose dyadic m in [sqrt x,2sqrt x], s=22 log_2 m, triadic r
in [x^5,3x^5] as in DataExist. Set log x1=t^2 initially.
All five Data.scale constraints hold eventually for fixed P:
log L=12log t grows unboundedly, 100log L<=y, t<=t^2,
10^6 t^2<=L, 6log(t^2)=log L.
For q=M^(2(s+6)), log q=Theta_P(y). Uniformly for
U in [100L,2^s], log U=O_P(y) and U>=eta^-1, W, 4, C_pp/2.
Required width is O_P(y^2 log y), while W=t^6.
The interval is nonempty eventually since 2^s=m^22.
The same general-radius result also covers auxiliary disjoint
windows starting at 10L+2iW for i=0,...,classNumber(K),
all contained in [10L,11L] eventually. The congruence
N1*d|Momega(s)|q implies splitting in K and the required
congruences. The original class-group pigeonhole gives distinct
g0,g1 and an integral piG of norm g0*g1; positivity of the
quadratic norm fixes the equality piG*star(piG)=g0*g1.

The thick-set construction can use the existing Lean theorem
exists_three_term_free with a variable dimension n. In its notation
let B=324s, M0=N0*3^(floor(log_3 s)+5), g=placeOfInt(1+M0),
c=placeOfInt(-1), and phi be the class map modulo 2^s.
Because v2(M0)=v2(N0)>=2 is fixed, the order Q of phi(g) is
2^(s-v2(N0)) for s large (the elementary 2-adic LTE formula).
The coset condition gives precisely the original odd/N0 conditions.
Choose n nearest sqrt(2 log Q/log B), and digit bound
D0=floor(Q^(1/n)/B). Then (B D0)^n<=Q, D0->infty,
and |H|>=D0^(n-2)/n. The floor contributes o(1) to
n log D0; log Q=11y+O_P(1), log B=log y+O(1).
Since towerDeg=3^c 2^s, log(towerDeg/Q)=O_P(log y), we get

 log(towerDeg/|H|)
 <= n log B + 2 log Q/n + O_P(log y+log n)+o(1)
 = (2 sqrt(22)+o_P(1))*sqrt(y log y).

The old |H|>=towerDeg/L condition need not hold. It is not a
Data field. The weaker multiplier <=exp(t) is enough for the
existing polar lemma, which supplies u in [t,t^2] and
R_N0(exp u) - (towerDeg/|H|) R_1(exp u) <=exp(-t).
Replacing only logX1 by u preserves all five scales (monotonicity
in u, with u>=t). Neither the selected primes nor the thick set
changes. This candidate Lean interface is weak_density_window;
the full prime-window and data-existence proof is not formalized.

## 4. Composition with v0.5

The kernel-checked synthesis_window (run 47694572648) is an
exact finite upper bound. Its conventional uniform evaluation
is m*rem <= O_P(faL) for ALL original admissible data, with no
thick-density hypothesis. Hence it applies to the datum above
and, f=phi(N0)*towerDeg and m>=sqrt x, gives

 R_{d,N0}(x) <= O_P(phi(N0)*L*towerDeg/|H|)/sqrt x + x^(-10^6)
 <= x^(-1/2)*exp((2sqrt(22)+o_P(1))*sqrt(log x log log x))
       + x^(-10^6).

The polynomial L is absorbed in the o(1) exponent because
log L=O(log y)=o(sqrt(y log y)). Compare 312/v1, which uses
an exponential L chosen to dominate the Behrend loss and an old
higher-power budget, rather than uncoupling L from that loss.
This is a conventional compositional theorem candidate; verify
the original uniform v0.5 budget, the conventional analytic
inputs and all source adapters independently before publication.
The old exact finite theorem does not depend on these new inputs.

## 5. Quantitative full-support budget

For the fixed P, d is prime to N0 (source coprime_N1_d), and
chi_K(p)=(p/d). CRT gives delta_P=1/(2 phi(N0)) exactly.
Define q0=m^2/x, gamma=log(gProd)/L, phi0=phi(N0).
The old loss has finite prime support contained in the union of
factorization supports of G and the factorial product in lambdaLoss.
Using that complete support in the verified signed subtraction
replaces the full old weighted loss sum by the certified sum.
The remaining nonlocal cap is h2^27(log O+2+log X_sha);
relative to the exact sum of the unchanged nonlocal terms, the
only overcount is h2^27(2-C_geo), C_geo=sum_p 2^-p log p.
Keep the unchanged terms; their log bounds from the original
FitTwistsExist make their global contribution polynomial in x,
hence negligible compared to faL. The v0.4 weighted upper
evaluation yields m(r+k)*fullCertifiedRowCap=O_P(fa log x)=o(faL).

For the verified synthesis budget with full support (not a lower
bound on the remainder), the leading terms are
471 q0 gamma (comparison), 200 (old norm cap),
(gamma+7.5)/phi0 (level height),
8 q0(1+gamma) (gauge at N), and 10/phi0^2 (exact index).
Indeed log N/(mL)=1+gamma+o(1), using logLevelTarget,
log nominalWeight=L+O(u+y) and log rootDisc=O_P(y).
At N both providers have identical gauge 4mfb and index;
outside N the geometric gauge sum is o(faL).
The old-vs-exact weighted minimum cannot increase the old index
and exact mass gives the smaller index, so the exact leading
index cap is obtained up to o(faL) (the non-N gauge charges of
the geometric option are lower order). Thus the explicit coefficient

 471 q0 gamma + 200 + (gamma+7.5)/phi0
              + 8 q0(1+gamma) + 10/phi0^2

is a conventional evaluation of the explicit finite upper bound,
not a universal sharp constant. For q0<=4 and gamma<=22 it is
<=42384+29.5/phi0+10/phi0^2. The auxiliary construction above
selects g_i at 10L+O_P(W) in log scale, hence gamma=20+o(1),
and gives <=38552+27.5/phi0+10/phi0^2. These constants retain
the OLD verified norm and level gauge; the unverified norm-level
candidate is not used. All prior finite inequalities are preserved.
