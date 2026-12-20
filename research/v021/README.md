# V021 · Recovering weighted prime intervals inside a fixed datum

20 December 2026. Finite deduction, with exact arithmetic controls. No change to V017–V020. No new nullity, zero-density or pair-correlation estimate is claimed.

## Sources and scope

[C](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New) denotes the pinned compact tree. See C/Data/AdmissibleData.lean 22–39 and 127–151, C/Data/Different.lean 135–139 and 199–220, C/Endgame/ShortAndEnough.lean 86–104, C/Columns/SizeEstimates.lean 18–31 and C/Rows/HeckeValueHeight.lean 148–191. Compare [V018](../symmetry/V018ZeroCost.lean), [V019](../symmetry/V019Transport.lean) and [V020](../v020/README.md).

Let N=N₀, T=tops, H=thick, t=|T|, h=|H|>0, f=|Φ|. Put R=x₁/x>1. Keep all data fixed. For clarity write λ(n)=lambdaClass d 1 n. For M=1,N define

    F_M(u) = Σ_{1≤n≤a, n≡1 mod M} λ(n) (u/n−1)₊.

Use the actual primeSum at y=au/x₁ and normalize by x₁/a. Call its sum over all places A(u), and over T alone B(u). No admissible datum at a different x is required.

## Exact transfer

For each n multiplication by placeOfInt(−n) permutes Φ. Among all places exactly h land in H. Among T the number is h for n≡1 mod N and zero otherwise, by the counting identity in remainder_eq. The normalized summand is (u/n−1)₊ off H and R(u/(Rn)−1)₊ on H. Hence

    A(u) = (f−h)F_1(u) + hR F_1(u/R),
    B(u) = t F_1(u) − h F_N(u) + hR F_N(u/R).

This triangular system is invertible. For 0≤u≤R it gives

    F_N(u) = [t A(u)/(f−h) − B(u)] / h.

For u>R compute F_1(u)=[A(u)−hR F_1(u/R)]/(f−h), then F_N(u)=[t F_1(u)−B(u)]/h + R F_N(u/R). Recursion stops once u≤1. For u≤x₁ the required y never exceeds a. The useful range u≈x lies well below R on the compact scales. This removes the need to change the thick cutoff artificially in V020.

Let P(k)=kF_N(k+1)−(k+1)F_N(k). A term with n≤k contributes exactly λ(n) and a term with n≥k+1 contributes zero, including the boundary. Thus for 0≤k<k+b≤a, the centered interval sum is exactly

    E(k,b) = P(k+b) − P(k) − b/φ(N).

No collision-free restriction b≤NQ is needed. This statement concerns the total interval sum, not orthogonality for longer intervals. All u below are assumed within the simple range.

## Which quadratic statistic would suffice?

Write C(u)=t A(u)/(f−h)−B(u) and L_k C=k C(k+1)−(k+1)C(k). For any finite family of starts I, the desired sum of squares is exactly

    h⁻² Σ_{k∈I} |(L_{k+b}−L_k) C − h b/φ(N)|².

There is also a mixed covariance test. Set U=(L_{k+b}−L_k)tA/(f−h), V=(L_{k+b}−L_k)B + h b/φ(N), regarded as real vectors on I. A variance bound Σ E²≤K is equivalent to

    2 ⟨U,V⟩ ≥ ||U||² + ||V||² − h² K.

This also exhibits why mere orthogonality of two unrelated parts is insufficient. Individual upper bounds do not control the cancellation. Even two-sided pointwise errors ε in C can propagate by up to (4k+2b+2) ε/h into a single interval by the triangle inequality. These identities alone do not furnish K.

## Where the present height bound loses information

For σ outside H its nominal weight is minimal. The term primeSum(nominalWeight σ,σ) vanishes. For σ in H and n≡1 mod N, the class of (−n)σ modulo N is +1, so it is outside H. The contribution for that σ is λ(n)(a/x)(1/n−1/R)₊. There is no label dependence. More generally the count is h−|H∩placeOfInt(−n)⁻¹H| for arbitrary n. This is a genuine intersection count in dirCost, but for the target class the intersection is empty.

The V018 bound per dimension is k_lift(logB B₀−dirCost) for every nonzero label cut, identical to the full-lift rate in C/Rows/LiftVolumeHeight.lean 103–105. Adding these caps over a partition with additive ranks gives the original cap. In C/Main.lean 121–145 mainHeight cancels. Improving a cut repair term does not by itself estimate the covariance above. This observation concerns the displayed bounds only. Actual cut volumes, local prime-specific witnesses and arbitrary y values need not be determined by these summaries.

## A stronger control than reordering

Freeze the weights outside three prime slots p,q,r=1+18480·(43,46,47), componentwise. Use d=9239. All three are nonresidues, with weights z_i=2 log p_i. Reflect z across the hyperplane perpendicular to v=(p,−4q,3r), i.e. z'=z−2v(v·z)/(v·v). Since v·1=v·(1/p,1/q,1/r)=0, the mass and reciprocal moment are unchanged. The norm and the centered diagonal also agree. For r≤min(x,R,a) the changes therefore vanish in each individual nominal-weight ask, the sum of top asks at y=a, and the explicit prime terms of dirCost, mainHeight, heightPerRow and remainder. In fact F_1 and F_N coincide between the two inputs at every cutoff u≥r. Only the prime weights in these formulas are varied, holding jet terms, constants and all structural inputs fixed.

Yet the sum of squared centered two-slot windows over consecutive progression indices 42 through 48 (starts 42 through 47) changes. The flanking weights at 42,44,45,48 vanish by their quadratic character. All altered slots are interior. The diagonal and linear parts cancel, so the change is 2(z'_2 z'_3−z_2 z_3), between 0.022519 and 0.022520 by rational logarithm enclosures. The same change holds in longer runs containing these windows. The reflected weights remain positive but are synthetic. This disproves recovery for arbitrary weights from the listed summaries, not a prime-specific estimate or the possibility of further automorphic identities.

## Verification and relevance

Run python3 check_fixed_datum.py with Python 3.11+. Three reduced residue models exercise all-place and top-place summation directly. They satisfy the counting assumptions only. Exact tests cover 273 half-integer grid points and 138 prefixes. The uncorrected rule fails 238 times above R. The separate three-prime test uses exact arithmetic, including bounds on logs. The V020 test also ran unchanged. The transfer and control are mathematical and computational, without a new Lean replay.

[Goldston and Yıldırım](https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/abs/primes-in-short-segments-of-arithmetic-progressions/2A642B29431D84EB19FB1FD635998E51) consider variance summed over reduced classes. [Montgomery and Soundararajan](https://arxiv.org/abs/math/0409258) study ordinary prime intervals. Neither scope immediately supplies a bound for this fixed twisted progression. The next test for any proposed use of labels is an identity or inequality relating actual projected data to the two moving quantities U and V before global summation. A rank-only cap fails this test.
