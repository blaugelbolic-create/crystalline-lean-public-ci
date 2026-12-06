# Adaptive choice of marked lattice versus collision payment

The verified geometric empty-mark exponent and its gauge theorem hold
at ALL small nonsplit primes, including served primes. There is no
requirement that the full marked lattice be used merely because it
is available. A second admissible provider uses the full integral
lattice there and pays the exact collision cost in the scalar:
A_empty=max(0,1+JetSum+m Collision), I_empty=0. At N it retains the
existing Fourier preimage and outside the support the old zero branch.

The first provider is the certified depthGaugeEnvelope and depth
index. Both providers retain the all-twists quantifier. Apply the
verified envelope theorem with weight w=10 log(1+b^2). This chooses
between two genuinely different lattice/scalar pairs, not just two
gauge estimates at fixed index. At every prime the new cost is no
greater than the old concrete envelope. Strict improvement requires
a real strict crossover, which is not yet demonstrated.

For a served prime with old pair (A,I), the criterion for not marking
is 2(A_empty-A) <= w I. This can be evaluated directly on the exact
finite source values, without relying on a hypothetical independent
minimum. A universal improvement in asymptotic order does not follow
from the criterion alone. In particular large served primes may
favor marking: their collision cost can be of order m a #tops/p,
whereas the depth index is of order m a f/p^2. The relative weight
w is only O(log b), and m is much larger than log b. This makes the
true crossover a structural question, not a generic assertion.

Independent next structural route: the per-mark proof in
CrystallineSplitLinear.lean obtains the denominator (p^o0)^(2s)
and s^2/(k*p^o0) before replacing p^o0 by p. Keep this dependence
and the actual mark mass sum_l markExponent(l) (not af) in the same
common witness. At a full mark, the source balance pairs tops,
suggesting sum_l markExponent(l)=a*#tops/2; verify exact definition
and fiber identity before use. This would sharpen the leading
depth constant with the actual top density; it does not by itself
eliminate the comparison or level costs. Do not equate any explicit
upper cap with the true minimum index.

This branch is independent of the pending direct-comparison replay.
No verified statements are edited. New Lean candidate and explicit
global dominance comparison are subject to targeted verification.
