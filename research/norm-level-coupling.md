# Joint norm/level/gauge refinement, 6 December 2026

The actual goal after cancellation in successful norm diagnostic
47694572648 / job 146224515556 gives the signed residual R_norm,
recorded verbatim algebraically in Data.normResidualRaw. The norm
cap is max(0,R_norm), or the minimum with the earlier certified
200faL. This is a new Lean candidate, not an already checked
replacement. It retains all algebraic witnesses.

With fixed P and L=log b, the conventional estimates yield
R_norm/(fa) = m^2/x + o_P(1), so max(0,R_norm)<= (4+o_P(1))fa.
Indeed b1~a/x and b2~a/x1; m^2/x is bounded between 1 and 4.
The source log_N_mem_Icc gives log N<=30mL; thus
2fb log N/(fa)<=60mL/x=o(1), since L<=x^(1/100).
The two signed jet terms together are O_P(mfb L)=o(fa):
w0<=O(b), log(w0!)<=w0 log(w0), log(Omega/G)=O_P(L)
by the original bigOmega bound and 20L<=log G<=22L.
All remaining terms have polynomial factors times sqrt(b) or
only polynomial factors in x and are o(fa); 2bm/(fa)=o(1).
This removes the linear order of the norm allowance itself.
It does not remove the linear global comparison allowance.

The exact height residual is
H_N=T[m(jetSize(a)-mainAsk)-a log N], T=#tops.
This follows from the source identity used in heightPerRow_split_le.
Keep max(0,H_N) instead of replacing log N by its lower endpoint.
The original Fourier witness gives gauge N^(3mfb), but allowedLoss
is 4mfb. Replace that allowance by 3mfb+1 to retain the strict
integer threshold beta<gain-loss+1. The index is unchanged.
The new allowance never exceeds 4mfb since mfb>=1.
The difference in the global scalar contribution is exactly
2(mfb-1)log N, since both competing providers agree at N.
This difference has leading order faL, unlike the norm improvement.

The signed dependence on log N in the three displayed costs
(before clipping and floor rebates) is
(2fb+6mfb+2-aT) log N.
At fixed original data apart from N, this coefficient is negative
for large x, because T/f=1/phi(N0) and m/x -> 0.
This is a cost-accounting identity, not a claim that the actual
admissible N can be changed independently. Choosing the upper
end of the old sqrt(L)-wide window can save at most a lower-order
O_P(fa sqrt(L)) in these terms. Changing the window itself would
require rechecking the filling, existence and all level consumers.

The new finite global endpoint preserves the previous synthesis
and proves its explicit cap never increases. No sublinear
global order or independent scientific priority is asserted.
The asymptotic evaluation is conventional and still needs
independent review, including the actual admissible parameter
quantifiers.
