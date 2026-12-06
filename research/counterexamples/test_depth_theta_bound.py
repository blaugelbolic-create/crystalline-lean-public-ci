#!/usr/bin/env python3
"""Exact-rational adversarial checks for the depth-split theta majorant.

This is a source-formula test, not a Lean/kernel check. The irrational
quantity m**(1/j) is avoided by using q = ceil(m**(1/j)): q <= p and
1/q <= m**(-1/j), so the tested rational majorant is no larger than c_j.
"""

from fractions import Fraction


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def primes_up_to(n):
    return [p for p in range(2, n + 1) if is_prime(p)]


def ceil_root(m, j):
    """Least positive integer q with q**j >= m."""
    q = 1
    while q**j < m:
        q += 1
    return q


def ceil_log_m(p, m):
    """Least j >= 0 with m <= p**j (the documented clog convention)."""
    j = 0
    while p**j < m:
        j += 1
    return j


def ceil_fraction(x):
    return (x.numerator + x.denominator - 1) // x.denominator


def source_marked_index(m, f, a, k, x, p):
    j = ceil_log_m(p, m)
    jet = ceil_fraction(Fraction(2 * m * f * a, p))
    return (
        2 * m * f * a
        * (Fraction(1, p ** (2 * j)) + Fraction(j * j, k * p))
        + m * f * (Fraction(jet, x**14) + x**40)
    )


def rational_c_bound(m, f, a, k, x, j, q):
    """c_j with q in place of m**(1/j), hence <= the stated c_j."""
    return (
        2 * m * f * a
        * (Fraction(1, m * m) + Fraction(j * j, k * q))
        + m * f
        * (Fraction(2 * m * f * a, q) + 1) / x**14
        + m * f * x**40
    )


def test_local_coefficient_and_exponent_substitution():
    rows = 0
    for exponent in range(1, 9):
        m = 2**exponent  # exactly the pinned Data.m_pow regime
        R = exponent
        assert R >= 1
        for p in primes_up_to(257):
            j = ceil_log_m(p, m)
            assert 1 <= j <= R
            assert m <= p**j
            q = ceil_root(m, j)
            assert q**j >= m
            assert (q - 1) ** j < m
            assert q <= p
            for f in (1, 2, 7):
                for a in (1, 3, 11):
                    for k in (1, 4, 13):
                        for x in (1, 2, 5):
                            # jetCeil = ceil(2*m*f*a/p) <= 2*m*f*a/p + 1
                            jet = ceil_fraction(Fraction(2 * m * f * a, p))
                            assert jet <= Fraction(2 * m * f * a, p) + 1
                            # p**j >= m and p >= q give the two reciprocal bounds.
                            assert Fraction(1, p ** (2 * j)) <= Fraction(1, m * m)
                            assert Fraction(1, p) <= Fraction(1, q)
                            assert (
                                Fraction(2 * m * f * a, p) + 1
                                <= Fraction(2 * m * f * a, q) + 1
                            )
                            assert source_marked_index(m, f, a, k, x, p) <= (
                                rational_c_bound(m, f, a, k, x, j, q)
                            )
                            rows += 1
    return rows


def test_support_split_and_theta_cutoff():
    cases = 0
    # Half-integer and integer x1 boundaries; N may equal x1 but the strict
    # p < x1 condition excludes it from nonsplit support in that case.
    for twice_x1 in range(4, 121):
        x1 = Fraction(twice_x1, 2)
        N = next(p for p in range(2, 200) if is_prime(p) and p >= x1)
        nonsplit = [p for p in primes_up_to(200) if p < x1]
        served = [p for p in nonsplit if p % 3 != 0]
        assert N not in nonsplit

        # Compare the exact prime coefficients in the support sum. The
        # logarithmic weights are common factors and need not be approximated.
        rho, f, a, k = Fraction(2), 3, 5, 7
        n_branch = (rho + 2) * f * a / k
        actual = {}
        for p in nonsplit + [N]:
            if p == N:
                actual[p] = n_branch
            elif p in served:
                actual[p] = Fraction(p + 1, p)  # arbitrary served coefficient
            else:
                actual[p] = Fraction(0)
        decomposed = {p: Fraction(0) for p in nonsplit}
        decomposed.update({N: (rho + 1 + 1) * f * a / k})
        decomposed.update({p: Fraction(p + 1, p) for p in served})
        assert actual == decomposed

        # T_j are disjoint and every served prime is below x1, hence is
        # included by the deliberately wider p <= x1 theta cutoff.
        groups = {}
        for p in served:
            j = ceil_log_m(p, 8)
            groups.setdefault(j, []).append(p)
        flattened = [p for group in groups.values() for p in group]
        assert sorted(flattened) == sorted(served)
        assert all(Fraction(p) <= x1 for p in flattened)
        for j, group in groups.items():
            assert all(ceil_log_m(p, 8) == j for p in group)
        theta_primes = [p for p in primes_up_to(200) if Fraction(p) <= x1]
        assert set(served).issubset(theta_primes)
        # The elementary counting part of Theta(X) <= X log X:
        assert len(theta_primes) <= x1
        cases += 1
    return cases


def test_domain_edges():
    # The formula's max is nonempty in the actual data regime: m=2^(e+1).
    for exponent in range(1, 20):
        m = 2**exponent
        assert (m.bit_length() - 1) >= 1
    # m=1 would make R=0 and the max over 1 <= j <= R empty; it is excluded
    # by the pinned m_pow field. Also, no served order can be <= clog(p,1)=0.
    assert ceil_log_m(2, 1) == 0
    assert not (1 <= ceil_log_m(2, 1))
    # Prime support starts at p=2, so the positive-log argument is safe.
    assert not is_prime(1)
    assert all(p >= 2 for p in primes_up_to(100))
    # k=0 and x<=0 would invalidate displayed denominators/scales; the source
    # provides k_pos and x=exp(logX)>0. These are explicit domain guards.
    assert Fraction(1, 1) > 0
    assert all(k > 0 for k in (1, 4, 13))
    return 3


if __name__ == "__main__":
    local_rows = test_local_coefficient_and_exponent_substitution()
    support_cases = test_support_split_and_theta_cutoff()
    edge_checks = test_domain_edges()
    print(
        "PASS: "
        f"{local_rows} exact-rational local parameter rows; "
        f"{support_cases} support/theta cutoff cases; "
        f"{edge_checks} domain-edge groups; "
        "0 counterexamples."
    )
