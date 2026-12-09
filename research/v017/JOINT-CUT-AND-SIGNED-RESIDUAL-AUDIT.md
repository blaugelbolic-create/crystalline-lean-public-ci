# Joint cut costs and signed Ramanujan residual: closure audit (2026-12-09)

## Evidence and scope

The eleven-module workflow at 5bf6fac5048a97559ee4092ba1893392c963ec59,
run 48272525764, job 148193764106, succeeded, with 67 distinct audited declarations.
The new all-label height theorem, local repair and conjugate contraction have
only propext, Classical.choice and Quot.sound. All older source results are
retained. This is not a proof of the prime-variance target in v0.17.

The new V017JointCuts.lean chooses the comparison triple before the cut.
Its proof is obtained by passing the actual original comparison witnesses
explicitly into the already verified cut consumer. This stronger quantified
statement is submitted to a new kernel audit, not asserted kernel-verified.

## 1. A joint optimization theorem (ordinary proof)

Fix the original datum, common fit family, and a lift j. The source existence
theorem for comparison forms selects gamma, A and gl without a cut.
Each subsequent repair depends on S, while those comparison witnesses do not.
Consequently the existing proof gives a common A for all subsets S of good
labels, on that same family. This does not choose a common HeightLe witness H
for all cuts.

Write H=direct sum of orthogonal good label sectors H_i, B=A A*, and
S_I=direct sum of H_i for labels i in I. Set q(I)=rank(P_{I^c} B | S_I).
Then q(I)=dim(S_I+B S_I)-dim S_I. Indeed the quotient by S_I
is the image of B S_I in H/S_I, identified by orthogonal projection.

Put F(I)=S_I+B S_I. We have F(I union J)=F(I)+F(J), and
F(I intersect J) is contained in F(I) intersect F(J).
The dimension identity for two subspaces and modularity of dim S_I give
q(I)+q(J)>=q(I union J)+q(I intersect J).
Self-adjointness of B gives q(I)=q(I^c) by adjoint rank equality.
Also q(empty)=q(all)=0 and 0<=q(I)<=min(dim S_I, dim S_{I^c}).

Thus the exact height allowance
C(I)=dim(S_I) k(B0 log b-U)+q(I) log n_G
is submodular. Since n_G is a positive integer the rank coefficient is
nonnegative, and the dimension term is modular regardless of its sign.
The same is true after adding any fixed modular label costs.
This allows ordinary constrained submodular minimization (fix required
included and excluded labels and minimize over the remaining ground set),
provided actual rank values of B are available. It is not a polynomial
bit-complexity claim about evaluating an automorphic comparison matrix.

For disjoint complementary cuts the rank penalty is the same. In a partition
of the full source, the sum of the cut rank penalties is nonnegative, so
adding the independent cut-height bounds cannot improve the original full
determinant bound: the dimension term sums to the original dimension term,
and q(full)=0. The lift Gram preserves each central label sector by
intertwining and self-adjointness, so its determinant is the product of the
sector determinants. No extra scalar prime-error gain follows by multiplying
the cut ratios. A genuinely different consumer or a selection criterion is
required.

Adversarial sharpness: B_ij=1/(x_i+x_j) with distinct positive x_i is
positive definite (Gram of e^{-x_i t} on [0,infinity)) and every square
cross minor is nonzero by the Cauchy determinant identity. Hence every
coordinate cut has q(I)=min(dim S_I,dim S_{I^c}). Conversely I+vv* can have
q(I)=1 on every nontrivial cut. A rank improvement for the actual A cannot
be claimed just from positivity, surjectivity, or label centrality.
These are finite linear-algebra models, not actual automorphic examples.

The cut-rank submodularity itself is classical (Oum and Seymour,
Approximating clique-width and branch-width, J. Combin. Theory B 96 (2006),
514--528). The application to this actual rank-dependent height allowance
is the point; no novelty claim for the matrix inequality.

## 2. Transfer the existing arithmetic projection to the signed filter

Retain v0.17 sections 8.1--8.3, 10.2, the positive quartic witness from
QUARTIC-VARIANCE-AUDIT.md and the eight-bin filter from
EIGHT-BIN-COVARIANCE-AUDIT.md. Write s=h/T, h=163/100, and a=(1,1.15,1.43,
-6.37,6.37,-1.43,-1.15,-1), E=sum a_j^2. The following ordinary deduction
uses the same Dirichlet GRH assumptions as Theorem 10.1.

Define the actual centered additive signal
U_a(x)=sum_j a_j [psi(e^{(j+1)s}x)-psi(e^{js}x)
                         -(e^{(j+1)s}-e^{js})x].
Use the same rho_T(x)=W_T(log x)/x^2 as section 8.2, where the symbol W_T
in that section denotes the weight, not the eight-bin energy.

First freeze the factor e^{-u/2} f(u-t) in all eight bins at u=log x.
Their union has log-length 8s. The same derivative and trivial integer
count bound as section 8.2 bounds the squared error by
O_{a,f}(log(T)^2 T^{A-3})=o(s log T). Under RH the Selberg bound for each
of these finitely many shifted intervals gives total squared norm O(s log T);
thus the eight-bin energy equals ||U_a||^2_{rho_T}+o(s log T).

On the block partitions of Theorem 10.1, put H=floor((e^s-1) X_B).
All endpoints e^{js} x are replaced by x+jH. Their differences are
O_a(s L_X+1+s^2 X); the last term is o(1) since A<2. The dyadic maximal
Selberg estimate and bounded-endpoint rounding argument of that theorem,
applied to the finitely many shifts, give squared error o(s log T).
For bounded shifts the PNT for Lambda^2 gives squared weighted error
O(1/T). Averaging the same partitions controls the finite collection of
coefficient errors simultaneously, so no independence of partitions is used.

The explicit block comparison is
G_a(x)=sum_j a_j sum_{i=1}^H (lambda_Q(floor(x)+jH+i)-1).
At a reduced nonzero frequency a'/q its coefficient is
mu(q)/phi(q) times S_H(a'/q) times sum_j a_j e(jH a'/q).
The constant mode vanishes (lambda_Q has mean one).
All coefficient-error estimates in Theorem 10.1 remain valid with fixed
multiplicative constants depending on a: there are at most 8H shifts,
and Cauchy--Schwarz bounds the weighted sum of their errors by a fixed
multiple of the original H^2 bound. The Gram and weight-oscillation
estimates are identical. In particular with Q=floor(T^beta/log(T)^6),
0<beta<=1/2, there is one block choice for which
||G_a-Pi_T U_a||^2=o(s log T).

Here is the leading norm calculation, which is not an independence
assumption about the eight bins. Let w_i=a_j on the jth length-H bin.
Then sum_i w_i^2=H E, and the finite Ramanujan squared coefficient norm
is exactly
sum_{2<=q<=Q} mu(q)^2/phi(q)^2
 [H E phi(q)+2 sum_{k=1}^{8H-1} c_q(k) sum_i w_i w_{i+k}].
For q<=H, the bound |sum_j a_j e(jH alpha)|<=sum_j |a_j| and the
geometric sum bound in Theorem 10.1 give O_a(H) in total. For
H<q<=8H log(T)^B, summing over all residues by Parseval modulo q,
with at most eight overlaps per residue, gives O_a(H log log T).
For q>8H log(T)^B (B>=4), use
|sum_i w_i w_{i+k}|<=H E and sum_{k<=8H}|c_q(k)|<=8H tau(q)
on squarefree q. Summation using the divisor estimate and
q/phi(q)=O(log log(3q)) gives an O_a(H) off-diagonal error.
The diagonal on this last range is H E log(Q/H)_+ with
O_a(H log log T) error, including the missing middle range.
Thus the norm is H E log(Q/H)_+ + O_a(H log log(3T)).
No prime-pair asymptotic was used.

As in Theorem 10.1, integrate over the frozen blocks. Away from the
lower endpoint H~sx and log(Q/H)/log T=(1+beta-v)+o(1).
The rounding and boundary estimates are identical, multiplied by E.
With C and D(beta) defined using the quartic g, we obtain
||Pi_T U_a||^2/(s E c_f log T)=D(beta)+o(1)
and the eight-bin energy has the decomposition
W_a(T)=||U_a-G_a||^2_{rho_T}+s E c_f log(T) D(beta)+o(s log T).
Orthogonality eliminates the cross term: ||G_a-Pi_T U_a||^2=o(s log T)
and G_a belongs to the block span. The equality is an ordinary proof
using the hypotheses and estimates of the earlier projection theorem;
it has not been formalized in Lean.

At beta=1/2, D/C=0.4304088038646829 for the quartic witness.
Thus the condition B<=3 on the eight-bin variance is equivalent,
under Dirichlet GRH, to the actual residual bound
limsup ||U_a-G_a||^2/(s E c_f log T C) <= 2.5695911961353173...
The exact sufficient rational threshold is 3-D/C. Combined with the
already certified multiplier K=5201403839/2562880680 and quartic J,C
this would yield a simple-zero lower bound >0.7158748 under RH.
To match the original target 0.7155987519 the admissible residual
threshold is (2-J+C-0.7155987519)/(K C)-D/C
=2.5899398373374196...; using the exact rational expression gives a
non-strict inequality at that target. These are different weighted
norms from the original one-interval threshold 0.8281536093.
The new bound is not established by the projection.

The exact finite covariance identity is independently checked in the
companion check_joint_cut_covariance.py: 800 rational comparisons,
plus 218400 cut-rank submodularity checks and full-rank Cauchy examples.
The numerical tests verify finite algebra, not the prime asymptotic.

## 3. Overall research disposition

The original direct multiscale remainder in v0.17 (1) is retained:
C_P (log x)^6 x^{-1/2} exp(C'_P sqrt(log x)) + x^{-10^6}.
Its ordinary supplier proof is not a new fully formalized existence
theorem. The earlier finite global common-witness theorem and bounded
consumer replays are preserved. The new label height theorem neither
improves that scalar upper bound by itself nor implies the signed
covariance bound. General Hecke cuts still require effective integral
coefficient realization and a global coupling budget; the label result
does not settle those.

Literature checks: CCCM arXiv:2108.09258, Corollary 4, estimates a
cumulative large-beta Selberg integral, not our localized signed residual.
Xu arXiv:2611.34546 evaluates additional zero-dependent mixed moments
of a mollified derivative and prime polynomials; these are genuinely
different inputs, and not consequences of the common height witness.
The public simple-zero challenge reports 0.7149535436 on December 7
(https://www.riemannzeta.fun/challenges/simple-zeros). A December 9
distinct-zero entry reports 0.857506646 under RH
(https://riemann-fail.vercel.app/submissions/knausgard-rh-titan20-distinct);
if its stated bound is valid, Ns>=2Nd-N gives 0.715013292 simple.
Neither entry has been independently replayed in this audit.
No priority, new zero-density record, or fully verified publication is claimed.

The actual numerical upper residual bound and the transfer from a common
crystalline datum into the nonperiodic pair covariance remain unproved.
There is no new axiom replacing them. Do not mark the original full
research assignment complete or publish v0.17 as a completed solution.
