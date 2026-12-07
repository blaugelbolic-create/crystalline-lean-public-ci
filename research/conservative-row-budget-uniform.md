# Uniform conservative row-budget estimate (conventional audit)

Pinned upstream: lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207.
Verified finite synthesis: 7acb9c2130ecbce34e119581aa4fd8f133e307ae,
run 47715749271. Normalization candidate: a5716d5066d27e3b883008f75f81754d0366adbe.
This note is a conventional calculation, not a Lean certificate.

Fix P. Put y=log x, u=log x1, L=log b. The original Data.scale
gives 10^6 y <= u, u^6 <= L, L <= x^(1/100) (for large x).
Thus b dominates every fixed power of x, uniformly in D; so does b/x1.
This includes the proposed polylogarithmic regime L=(10^6 y)^12.
From AdmissibleData.lean, m~sqrt(x) within factor 2, r~x^5 within
factor 3, k=r+1-m, h2=r^8, a=xb+O(N1), b1=a/x+O(N1).
The conductor N1*d divides (N0*d)^(s+6) by
Parameters.N₁_mul_d_dvd_M_omega (Different.lean), so it and f are
bounded by fixed powers of x (s<=32 y, f<=conductor).
In particular b1=(1+o_P(1))a/x, log(2b1)=(1+o_P(1))L.

## Old factorial term

Write F=(2b1)!*(prod_{b1-30h2^3<j<=b1+30h2^3} j)^(h2^3).
For large x the endpoints are positive, b1>30h2^3. There are exactly
60h2^3 factors. Hence
 log F <= 2b1 log(2b1)+60h2^6 log(b1+30h2^3)
        <= (2+o_P(1)) b1 L.
Since log(gProd)<=22L, the old arithmetic term in factRowCap is
 <= (24+o_P(1))*4*10^6*f*(m/k)*b1*L.

## Nonlocal terms, separately retained

ChosenPlaceLevels.lean defines chosenGroupOrder=prod GL_(rt)(F_q)
and proves prod_q_chosenPlace, prod q=G^f, G=gProd. Since
|GL_n(F_q)|<=q^(n^2), log O <= (rt)^2*f*log G, polynomial in x.
The same file even supplies the source HasLogUpper instance
for log O with exponent 32 logX.

OddShaBound.lean, exists_length_shaOdd_le, bounds its chosen X by
2^(4*(N+t+3)^27)*classNumber E, N=cycloConductor. The conductor and
t=5r are polynomial. The usual class-number bound (used explicitly
by upstream FitTwistsExist.lean) and cyclotomic discriminant bound
give log classNumber E polynomial: E lies in Q(zeta_N), degree <= N
and log |disc E| <= N log N; alternatively Minkowski's bound and
counting ideals up to the Minkowski bound suffice. Thus log X
is polynomial uniformly. The nonlocal part h2^27*(log O+2+log X)
is polynomial, not zero, and m(r+k) times it is o_P(faL).

## Consequence for the displayed upper budget

Put q0=m^2/x, gamma=log G/L. Then uniformly
 m(r+k)*factRowCap/(faL)
 <= 4*10^6*(r+k)/k*q0*(gamma+2+o_P(1))+o_P(1)
 <= 768000000+o_P(1).
This crude constant is NOT a lower bound, and is not the sharper
certified coefficient. The conclusion is O_P(faL) without any
crystalline asymptotic estimate. The full-support subtraction
remains valuable for removing the large leading old loss.
The remaining comparison, short-form, rank-one, archimedean,
gauge and index terms must still be checked in the same regime.
No assertion of the final asymptotic theorem or novelty is made.
