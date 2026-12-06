# Direct comparison budgets: remove the artificial final majorant

6 December 2026. Conventional derivation from actual elaborated goals
in successful run 47687500566, job 146202254264, trace lines 63 and 210
in the instrumented CrystallineSplitComparison.lean. New exact-budget
Lean replay is a candidate until checked. No priority claim.

Write L=log b, G=gProd, O=chosenGroupOrder, W=b1+b2+h+mh,
Z=f(6r)^2 h, F=faL/m. The line and gluing goals *after* the original
class and denominator majorants, but before final HasLogBound, are
respectively bounded by the following explicit expressions (expanding
casts and distributing products in those trace goals):

 Qline = 4 log O + 4x^30 + 6x1 + 72 f m^2 log G
         + 465 m f W log G

 Qglue = 3Z^2 + 2(3mfW+Z)log G + 7b
         +24mf(r+9m+1)log G +4 f h2 m(6m+1)+2log O.

These are not heuristic estimates of hidden factors: they are the
actual post-majorization expressions. The coefficient 465 = 31*(6+9)
includes the denominator estimate and the coordinate contribution.
Qglue includes all four class majorants, totaling 7b, and the hook
number squared after log_le_self. The previous proof used
exp(Qline) <= exp(r B0/L) and the analogous gluing estimate. Instead
retain exp(Qline) and exp(Qglue). The norm factor of the line
multiplier enters the gluing proof once; the total comparison
allowance is Qline+Qglue. Preserve the same chosen scalar throughout
integrality, adjoint, testedness, surjectivity and all twists.

## Uniform evaluation

All estimates fixed P on original admissible data, with L=log b,
u=log x1, y=log x. By original rounding, b1=a/x+O(N1),
b2=a/x1+O(N1), h and mh polynomial in x. Since N1 polynomial up to
log factors, a>=xb, and x1/x -> infinity, W=(1+o_P(1))a/x
uniformly. Also m^2<=4x and log G<=22L. Consequently
mfW log G <= (88+o_P(1))*F.

Every term not containing W in Qline and Qglue is o_P(F).
Indeed F >= faL/(2 sqrt x) >= f sqrt x b L/2. All rank, field degree,
gap and logarithmic factors are polynomial in x (and log x), whereas
b=exp(L) dominates every fixed power of x because L>=u^6 and
u>=10^6 log x. log O is at most (rt)^2 f log G by the residue-field
product formula for chosenGroupOrder and |GL_n(F_q)|<=q^(n^2).
Also x1/b=exp(u-L) -> 0. Finally even 7b/F <=14/(f sqrt x L) ->0.
Thus the earlier suspected need to sharpen the exp(b) class
majorants is not required for this asymptotic objective.

It follows conventionally that
 Qline <= (40920+o_P(1))*F,
 Qglue <= (528+o_P(1))*F,
 Qline+Qglue <= (41448+o_P(1))*F.

Since rB0/L^2=(r/k)*F and r/k ->1, this is a sufficient
linear-log comparison supplier. Inserting in the previously
verified common geometric/depth endpoint, all other terms have
O_P(faL) by research/quadratic-global-leading-term.md. Subject to
checking the exact-budget replay and the uniform analytic
estimates, m rem <= O_P(faL) on unchanged original data.
This is not a bound for GRH stronger than GRH itself, nor a
lower bound or optimality result. In particular no need to delay
the exact-budget replay pending new class estimates or a new scale.

## Falsification points

Check the equivalence of the trace expressions to the declared
budgets (particularly casts, multiplicities and the four class
factors); the norm product order exp(Qglue)*exp(Qline); and the
reuse of the actual line scalar throughout the comparison chain.
Any failed check blocks promotion of the result, not the previously
verified quadratic endpoint. The conventional prime-sum evaluations
are distinct from the finite kernel proof.
