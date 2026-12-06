#!/usr/bin/env python3
"""Exact-rational tests of a proposed finite pointwise jet replacement.

These are arithmetic tests of implications suggested by the pinned definitions,
not Lean tests and not instances of admissible Data.  They distinguish the
geometrically summable Delta error from the separate a/x term, exercise the
ramified e=0 boundary, and record the precise hypotheses under which the
localAsk tail past floor(log_p N) vanishes.
"""

from fractions import Fraction as F
import unittest


def geometric_sum(p, first, last):
    p = int(p)
    return sum((F(1, p**e) for e in range(first, last + 1)), F(0))


def active_exponents(p, d, first, last):
    return [
        e for e in range(first, last + 1)
        if e > 0 and (e % 2 == 1 or p == d)
    ]


def positive_ask_tail(p, d, y, nominal_floor, first, last):
    """Zero-nominal lower-bound model of the tail, including its omega factor."""
    omega = F(1, 2) if p == d else F(1)
    return omega * sum(
        (max(F(y) / p**e - F(nominal_floor), F(0))
         for e in active_exponents(p, d, first, last)),
        F(0),
    )


def finite_jet_cutoff(p, N):
    """floor(log_p N), using integer arithmetic only."""
    e, power = 0, 1
    while power * p <= N:
        power *= p
        e += 1
    return e


def beta_rounding_countermodel(gain, loss, beta):
    gain, loss, beta = F(gain), F(loss), int(beta)
    premise = F(beta) < gain - loss + 1
    required_gauge_exponent = loss - gain <= -beta
    return premise, required_gauge_exponent


def collision_geometric_bound(p, first_e, m):
    """m * sum_{e>=first_e} p^-e <= 2/p when p^r>=m, first_e=r+1."""
    p, m, first_e = int(p), int(m), int(first_e)
    return F(m) * F(p, p - 1) / p**first_e


class JetPointwiseReplacementTests(unittest.TestCase):
    def test_one_delta_geometric_error_costs_at_most_delta(self):
        delta = F(7, 3)
        for p in (2, 3, 5, 17):
            for cutoff in (1, 2, 5, 20):
                self.assertLessEqual(delta * geometric_sum(p, 1, cutoff), delta)

    def test_two_delta_geometric_errors_cost_at_most_two_delta(self):
        delta = F(11, 5)
        for p in (2, 3, 7):
            for cutoff in (1, 3, 12):
                self.assertLessEqual(2 * delta * geometric_sum(p, 1, cutoff), 2 * delta)

    def test_target_side_minimum_perturbation_is_not_divided_by_p_to_e(self):
        # Source is divided by p^e but target is not in couplingCount.
        # Moving only the target by Delta changes min by Delta, not Delta/p^e.
        p, e, delta = 2, 3, F(1)
        source = F(80)
        target_before, target_after = F(5), F(6)
        before = min(source / p**e, target_before)
        after = min(source / p**e, target_after)
        self.assertEqual(after - before, delta)
        self.assertGreater(after - before, delta / p**e)

    def test_a_over_x_plus_delta_is_not_a_two_delta_error(self):
        delta, a_over_x = F(1), F(100)
        # p=2, e=1,2: exact finite geometric mass is 3/4.
        actual = (a_over_x + delta) * geometric_sum(2, 1, 2)
        self.assertEqual(actual, F(303, 4))
        self.assertGreater(actual, 2 * delta)

    def test_removing_e_one_does_not_make_ramified_a_over_x_tail_small(self):
        delta, a_over_x = F(1), F(100)
        # At p=d=2 every positive exponent is active; through e=3, e>=2
        # alone costs (a/x+Delta)(1/4+1/8), still far above 2 Delta.
        tail = (a_over_x + delta) * geometric_sum(2, 2, 3)
        self.assertEqual(tail, F(303, 8))
        self.assertGreater(tail, 2 * delta)

    def test_inert_odd_tail_after_e_one_is_positive(self):
        p = 3
        remaining = sum((F(1, p**e) for e in range(3, 20, 2)), F(0))
        self.assertGreater(remaining, 0)
        self.assertEqual(remaining, F(1, 24) - F(1, 8 * 3**19))

    def test_ramified_e_zero_is_negative_and_not_an_ask_exponent(self):
        p = d = 2
        self.assertNotIn(0, active_exponents(p, d, 0, 4))
        coupling_count = F(1)
        jet_coefficient = F(0 - 1, 2)
        self.assertEqual(jet_coefficient * coupling_count, F(-1, 2))

    def test_local_ask_tail_vanishes_when_cutoff_box_count_dominates_x1(self):
        # For e>floor(log_p N), p^e>N>=x1.  Thus y<=a and
        # nominalWeight>=a/x1 force (y/p^e - nominalWeight)^+=0.
        p, N, x1, a = 2, 16, 16, 32
        cutoff = finite_jet_cutoff(p, N)
        self.assertEqual(cutoff, 4)
        first_tail_exponent = cutoff + 1
        self.assertGreater(p**first_tail_exponent, N)
        self.assertGreaterEqual(N, x1)
        self.assertLess(F(a, p**first_tail_exponent), F(a, x1))
        self.assertEqual(positive_ask_tail(p, d=3, y=a, nominal_floor=F(a, x1),
                                           first=first_tail_exponent, last=12), 0)

    def test_nominal_weight_tail_vanishes_when_x_and_x1_conditions_hold(self):
        # A forced ask has y<=a/x; if x>=1 and p^e>N>=x1, it too is
        # below the least target nominal weight a/x1.
        p, N, x1, x, a = 3, 27, 20, 2, 80
        cutoff = finite_jet_cutoff(p, N)
        first = cutoff + 1
        self.assertGreater(p**first, N)
        self.assertGreaterEqual(N, x1)
        self.assertLess(F(a, x * p**first), F(a, x1))

    def test_tail_does_not_vanish_without_box_count_hypothesis(self):
        # N=4 gives cutoff 2, but x1=32 lets e=3 contribute positively.
        tail = positive_ask_tail(2, d=2, y=32, nominal_floor=F(1),
                                 first=3, last=3)
        self.assertEqual(tail, F(3, 2))
        self.assertGreater(tail, 0)

    def test_unserved_nonshort_collision_order_gives_linear_m_over_p_bound(self):
        # r=ceil(log_p m)=3 for p=2,m=8; nonshort unserved collisions have
        # e>=r+1, and m*sum_{e>=r+1} p^-e <= 2/p.
        p, m, r = 2, 8, 3
        self.assertGreaterEqual(p**r, m)
        self.assertEqual(collision_geometric_bound(p, r + 1, m), F(1))
        self.assertLessEqual(collision_geometric_bound(p, r + 1, m), F(2, p))

    def test_unserved_short_collision_uses_short_loss_factor(self):
        # The generic e>=1 bound is 2fa/p; multiplying by m is paid by
        # loss=f*a*logB^2*m/p when logB^2>=2.
        p, m, logB_sq = 7, 6, 9
        generic_ratio = F(2 * m, logB_sq * m)
        self.assertLessEqual(generic_ratio, 1)
        self.assertTrue((p - 1) % m == 0)  # p=m+1 is short.

    def test_both_p_equals_m_plus_or_minus_one_are_short(self):
        m = 6
        self.assertEqual((m + 1 - 1) % m, 0)  # p=m+1, m | p-1.
        self.assertEqual((m - 1 + 1) % m, 0)  # p=m-1, m | p+1.

    def test_weak_plus_one_rounding_premise_fails_for_integer_beta(self):
        premise, gauge_bound = beta_rounding_countermodel(
            gain=F(5, 2), loss=1, beta=2
        )
        self.assertTrue(premise)          # integer beta < gain-loss+1
        self.assertFalse(gauge_bound)     # loss-gain <= -beta is false

    def test_pinned_three_loss_allowance_supplies_rounding_slack(self):
        # In the nonsplit branch allowedLoss=3*loss, while the gauge
        # exponent is at worst 2*loss-gain.  Source proves loss>=1.
        gains = (F(5, 2), F(17, 3), F(100, 7))
        losses = (F(1), F(3, 2), F(5))
        for gain in gains:
            for loss in losses:
                for beta in range(-5, 12):
                    if F(beta) < gain - 3 * loss + 1:
                        self.assertLessEqual(2 * loss - gain, -beta)


if __name__ == "__main__":
    unittest.main(verbosity=2)
