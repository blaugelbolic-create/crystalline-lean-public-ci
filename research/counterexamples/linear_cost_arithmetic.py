#!/usr/bin/env python3
"""Exact arithmetic checks for source formulas; these are not Lean Data instances."""

from fractions import Fraction
import unittest


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    divisor = 2
    while divisor * divisor <= n:
        if n % divisor == 0:
            return False
        divisor += 1
    return True


def primes_between(lower, upper):
    return [n for n in range(lower, upper) if is_prime(n)]


def coupling_count(p, n_prime, kappa, ev, sigma, sigma_prime, exponent):
    def t(place):
        return sum(
            kappa.get((place, h), 0)
            for h in range(n_prime)
            if h == 1 and place not in ev
        )

    def r(place):
        return sum(kappa.get((place, h), 0) for h in range(n_prime) if h != 1)

    def boxes(place):
        return sum(
            h * kappa.get((place, h), 0)
            for h in range(n_prime)
            if h != 1
        )

    scale = p**exponent
    return (
        min(Fraction(t(sigma), scale), r(sigma_prime) + t(sigma_prime))
        + Fraction(r(sigma), scale)
        + min(Fraction(boxes(sigma), scale), boxes(sigma_prime))
    )


def local_support(p, d, exponent, chi):
    return exponent > 0 and (exponent % 2 == 1 or p == d)


def finite_jet_support(p, d, exponent, cutoff):
    return exponent <= cutoff and (exponent % 2 == 1 or p == d)


def positive_part(value):
    return max(value, Fraction(0))


def ceil_log_base(p, m):
    exponent, power = 0, 1
    while power < m:
        exponent += 1
        power *= p
    return exponent


def is_short_prime(p, m):
    return (p - 1) % m == 0 or (p + 1) % m == 0


def normalized_index_cost_lower(d, log_b):
    """Strict lower bound on the d-term/global linear-unit ratio.

    From the source definitions the ratio is > 2560*log_b*log(d)/d.
    Since log(d) > 1/2 for d >= 2, this returns the rational lower bound
    1280*log_b/d.
    """
    return Fraction(1280) * log_b / d


def log_b_beating_constant(d, constant):
    return Fraction(d) * (constant + 1) / 1280


def ceil_fraction(value):
    value = Fraction(value)
    return -((-value.numerator) // value.denominator)


def support_sensitive_index_cost(m, f, a, k, x, p, served):
    """Exact-rational arithmetic for the proposed support-sensitive I(p)."""
    m, f, a, k, x, p = map(Fraction, (m, f, a, k, x, p))
    if not served:
        return Fraction(0)
    s = ceil_log_base(int(p), int(m))
    jet_ceil = ceil_fraction(2 * m * f * a / p)
    return (
        2 * m * f * a
        * (Fraction(1, int(p) ** (2 * s)) + Fraction(s**2, 1) / (k * p))
        + m * f * (Fraction(jet_ceil, 1) / x**14 + x**40)
    )


def support_sensitive_level_index(m, f, a, k):
    """The proposed level-prime coefficient (the finrank factor is external)."""
    m, f, a, k = map(Fraction, (m, f, a, k))
    varrho = int(m) // 2 - 1
    return Fraction(varrho + 2) * f * a / k


class LinearCostArithmeticTests(unittest.TestCase):
    def test_ramified_prime_cost_is_not_uniformly_linear(self):
        d = 13
        self.assertTrue(is_prime(d))
        proposed_constant = Fraction(10**12)
        log_b = log_b_beating_constant(d, proposed_constant)
        self.assertGreater(normalized_index_cost_lower(d, log_b), proposed_constant)
        self.assertEqual(normalized_index_cost_lower(d, log_b), proposed_constant + 1)

    def test_ramified_zero_exponent_is_not_a_local_ask(self):
        d = 13
        tau = "top"
        kappa = {(tau, 1): 3}
        count = coupling_count(d, 2, kappa, set(), tau, tau, 0)
        self.assertEqual(count, 3)
        self.assertEqual(Fraction(0 - 1, 2) * count, Fraction(-3, 2))
        self.assertTrue(finite_jet_support(d, d, 0, 1))
        self.assertFalse(local_support(d, d, 0, 0))
        self.assertTrue(local_support(d, d, 1, 0))

    def test_first_local_ask_term_can_cancel_exactly(self):
        p = 13
        y = Fraction(p)
        nominal_weight_at_neg_p_sigma = Fraction(1)
        self.assertEqual(
            positive_part(y / p - nominal_weight_at_neg_p_sigma), Fraction(0)
        )

    def test_large_prime_short_branch_and_ceil_log_are_distinct(self):
        m = 10
        p = m + 1
        self.assertTrue(is_short_prime(p, m))
        self.assertEqual(ceil_log_base(p, m), 1)
        self.assertEqual(ceil_log_base(m, m), 1)
        self.assertEqual(ceil_log_base(m - 1, m), 2)

    def test_integral_floor_does_not_give_strict_rounding_premise(self):
        gain, loss = Fraction(10), Fraction(3)
        exponent = gain - loss
        self.assertEqual(exponent, 7)
        self.assertFalse(exponent < gain - (loss + 1) + 1)
        self.assertLessEqual(loss - gain, -exponent)

    def test_prime_power_support_and_geometric_sums(self):
        p = 13
        inert_odd_sum = sum(
            (Fraction(1, p**e) for e in range(1, 12) if e % 2 == 1),
            Fraction(0),
        )
        ramified_sum = sum(
            (Fraction(1, p**e) for e in range(1, 12)), Fraction(0)
        )
        self.assertEqual(local_support(p, p, 2, 0), True)
        self.assertFalse(local_support(p, p + 2, 2, -1))
        self.assertTrue(local_support(p, p + 2, 3, -1))
        self.assertLess(inert_odd_sum, Fraction(p, p**2 - 1))
        self.assertLess(ramified_sum, Fraction(1, p - 1))

    def test_support_sensitive_ramified_prime_has_zero_index_cost(self):
        # A ramified prime cannot be served; the replacement does not charge it.
        d, m, f, a, k, x = 13, 64, 3, 5, 10**8, 2
        self.assertEqual(support_sensitive_index_cost(m, f, a, k, x, d, False), 0)
        # The old all-nonsplit cap charged this same prime.
        self.assertGreater(
            Fraction(128 * f * a, d),
            support_sensitive_index_cost(m, f, a, k, x, d, False),
        )

    def test_support_sensitive_candidate_ceil_log_prime_ranges(self):
        m, f, a, k, x = 64, 3, 5, 10**8, 2
        cases = ((5, 3), (11, 2), (67, 1))
        for p, expected_s in cases:
            cost = support_sensitive_index_cost(m, f, a, k, x, p, True)
            self.assertGreater(cost, 0)
            self.assertEqual(ceil_log_base(p, m), expected_s)
        # A nearby prime has s_p=1; shortness remains a separate condition.
        self.assertEqual(ceil_log_base(67, m), 1)
        self.assertTrue(is_prime(127))
        self.assertTrue(is_short_prime(127, m))

    def test_support_sensitive_candidate_formula_is_exact(self):
        m, f, a, k, x, p = 64, 3, 5, 10**8, 2, 11
        jet = ceil_fraction(Fraction(2 * m * f * a, p))
        expected = (
            2 * m * f * a * (Fraction(1, p**4) + Fraction(4, k * p))
            + m * f * (Fraction(jet, x**14) + x**40)
        )
        self.assertEqual(
            support_sensitive_index_cost(m, f, a, k, x, p, True), expected
        )

    def test_support_sensitive_level_index_uses_fourier_denominator(self):
        m, f, a, k = 64, 3, 5, 10**8
        self.assertEqual(
            support_sensitive_level_index(m, f, a, k),
            Fraction((m // 2 - 1) + 2) * f * a / k,
        )

    def test_finite_weighted_prime_tail_is_bounded_by_two_over_m(self):
        # ceil(log_2 p) is an exact rational upper weight for log p.
        # This checks only the displayed finite ranges, not the infinite tail.
        cutoff = 8192
        for m in (64, 256, 1024):
            tail = sum(
                (
                    Fraction(ceil_log_base(2, p), p**2)
                    for p in primes_between(m + 1, cutoff)
                ),
                Fraction(0),
            )
            self.assertLessEqual(m * tail, 2)


if __name__ == "__main__":
    unittest.main(verbosity=2)
