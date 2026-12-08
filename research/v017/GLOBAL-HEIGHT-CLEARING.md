# Global height clearing and exact rank transport — 8 December 2026

Status: ordinary mathematical proof; Lean candidate V017GlobalHeight.lean
has not yet been checked. The earlier global and eight-declaration pivot
certificates are unchanged. No additional heavy CI run is triggered by
this note or source; the existing consumer and rank workflows must finish.

## Rank
Let u:H->V, X:T->V, A:T->H with u* X = gamma A and gamma nonzero.
Let S be the common cut. For every x in V,
P_(u(S^perp)) x=0 iff x is orthogonal to u(S^perp)
iff u* x is orthogonal to S^perp iff P_(S^perp) u* x=0.
For x=XX*u(s), u*x=|gamma|^2 AA*s.
Thus the two leakage maps on S have identical kernels, and rank-nullity
gives equal ranks. No isometry, inverse Gram matrix, or invariant cut
for AA* is needed. If Q u=u P with Q and P the orthogonal label projections,
u(S) is orthogonal to u(S^perp); their sum is range u. Therefore
u(S^perp)=range u intersect u(S)^perp. This proves the required geometric
identification and rank formula. Injection of u is needed elsewhere,
for the volume and determinant, not for this rank identity.

## Global clearing, avoiding prime valuations
Use the original compact HeightLe definition (New/Heights/Heights.lean).
Write c0 and c_i for the compressed determinants at the base twist
and at embedding i. Let n=n_G>=1 and q be the common leakage rank.
At each i, the family repair and DenominatorLe imply
  |i(c_i)| |i(n)|^t_i <= exp(d r beta_l),
with t_i <= q. Since 0<|i(n)|<=1, this gives
  |i(n^q c_i)| <= exp(d r beta_l).
Take H = n^q c0 as the single nonzero height witness for c_i/c0.
At all complex conjugates:
  |sigma H| <= exp(2 d r B0 + q log n).
At every p-adic embedding:
  |i(H c_i/c0)| <= exp(d r beta_l).
The original bound sum beta_l<=B0 gives
  HeightLe(3 d r B0 + q log n, c_i/c0).
This argument does not require the separate global prime valuation
sum, a common local correction matrix, or algebraicity of c_i.
It uses only a rational integer clearing multiplier and the actual
rank bound. Combine with the original Hecke-value height (raised to d)
using the common-compression ratio (V016.common_compression_ratio).
The original scalar inequality yields
  HeightLe(d k(log b B0-U)+q log n, det M0,S / det Mi,S).
No extra loss is introduced.

Outstanding: prove the actual cut DenominatorLe via the original
admissible generating families; instantiate the clearing map from
the source label action, prove preservation of the actual integral
forms and Hecke tests, the conjugate norm contraction, and the common
determinant identity. V017RankTransport.lean and V017CutBridge.lean
are verification candidates for parts of these obligations. The
global lemma above is not a proof of the prime residual variance.

## Regression
The two quartic witnesses in check_quartic_variance_gate.py were
independently recomputed with SymPy; all six J,C,C0 rational constants
matched, and the conservative conditional lower bounds were
0.7151297571522344 and 0.7209730653498551. This is arithmetic only.
