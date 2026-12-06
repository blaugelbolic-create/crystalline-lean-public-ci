# Joint linear synthesis and adversarial evaluation of unmarked choice

The linear factor endpoint and exact marked mass were independently
kernel-checked, respectively at runs 47691353310 and 47692857133.
This candidate combines them using the verified binary whole-provider
envelope. Its exact global budget is bounded above by each of the
two prior alternatives, and its window consumer retains the same
one-sided analytic error. The separate norm diagnostic only traces
the successful norm proof, not a replacement of any verified theorem.

## Which adaptive choices can affect the leading index cost?

Conventional fixed-P asymptotic argument (not kernel-checked):
write L=log b, T=#tops, w=10 log(1+b^2). At a served prime p>=m,
s_p=1 and o0=1. The source collision identity
Data.placeOfInt_mul_mem_tops_iff implies every odd exponent is a
collision on every top for the empty mark, and no even exponent is.
The prime p=d is excluded by IsServed. Thus the exact empty collision
sum is C_p=a*T*p/(p^2-1). The corresponding full-mark collision sum
is zero. This uses the actual top set, not a random model.

For the geometric marked and empty gauge budgets their difference
A_empty-A_mark=m*(C_p-P_p) where P_p=f*deltaP(p)+f*x^60.
Here the clipping at zero is inactive on this support because the
geometric jet sum and all other terms are nonnegative. Uniformly
p in [m,x1), P_p/C_p=o_P(1), since deltaP is polynomial in x and
a/x1 dominates all fixed powers of x. The exact marked index cost
I_p divided by m*C_p is bounded above by

 O_P(1/p+1/k + m*f/x^14 + x^40*x1/a + x1/(a*x^14)).

Use T/f=1/phi(N0), and jetCeil<=2mfa/p+1. Multiplying by w=O(L)
still tends to zero uniformly since L<=x^(1/100), m~sqrt(x),
f=O_P(x^11(1+log x)) and k~x^5. Hence for all sufficiently large
admissible x and served primes p>=m, the full mark wins strictly:
2(A_empty-A_mark)>w I_p. This remains true if one selects the
previous envelope instead whenever it is cheaper.

For p<m the weighted depth index contribution is o_P(fa) from
the depth-tail calculation. The possible additional gain in gauge
from switching to empty is bounded by the positive mark transfer
and reserve, whose weighted sum over p<m is o_P(fa); indeed
s_p=O(log m), deltaP is polynomial, and the a/x1 term is bounded
by O_P(m^2 fa(1+log x)^2/x1). At unserved primes and N the empty
provider gives the same geometric gauge and index as before.
Thus adding the empty-mark option to the synthesis can save at
most o_P(fa L) globally. This is a result about these explicit
upper budgets, not the actual optimal lattice or all conceivable
partial marking constructions.

Consequences: the exact-mass refinement changes the leading index
coefficient to delta_P/phi(N0) (conventional density evaluation),
but the adaptive empty/full choice cannot improve that leading
coefficient or the leading total linear cost. Do not spend further
effort on empty/full choice as a path to sublinear order; retain it
as a finite optional optimization once verified.

## Next substantive route

The linear comparison budget's W-dependent leading part is
471*m*f*W*log G. The norm, level, factorial and exceptional N
costs each arise from different uses of related data. Capture
the actual norm goals before/after the height/gain cancellation
to examine the dominant residual instead of replacing its
constant by another unmotivated one. Any sublinear claim needs
a joint redesign or cancellation of the dominant allowances,
not just a vanishing lattice index. The earlier finite and
asymptotic results are retained. The conventional estimates
and novelty comparison still need independent audit.
