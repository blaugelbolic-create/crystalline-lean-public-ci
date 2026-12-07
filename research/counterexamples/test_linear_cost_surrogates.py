#!/usr/bin/env python3
"""Exact-rational adversarial tests of arithmetic surrogates for linear cost.

These are deliberately *not* Lean tests and do not instantiate an admissible
Data P.  They isolate implications used by the proposed derivation, using the
pinned source definitions where possible.  Passing tests records exact
boundary behavior; it does not verify or refute the source theorem.
"""

from fractions import Fraction as F
import unittest


def local_ask_zero_weight(p, chi, y=F(1), cutoff=None):
    """Data.localAsk with nominalWeight identically zero.

    The infinite formula is summed exactly for chi=-1 (odd e) and chi=0
    (p=d, all positive e).  A finite cutoff is useful to expose its tail.
    """
    p, y = F(p), F(y)
    omega = F(1 - chi, 2)
    if cutoff is None:
        if chi == -1:
            return omega * y * p / (p * p - 1)
        if chi == 0:
            return omega * y / (p - 1)
        return F(0)
    return omega * sum(
        (y / p**e for e in range(1, cutoff + 1)
         if chi == 0 or e % 2 == 1),
        F(0),
    )


def coupling_height_one(p, e, source_outside_ev=True, target_outside_ev=True):
    """Data.couplingCount for one height-one column, no other columns.

    The first minimum is min(t_sigma/p^e, r_sigma' + t_sigma'); r=B=0.
    """
    t = int(source_outside_ev)
    target_t = int(target_outside_ev)
    return min(F(t, p**e), F(target_t))


def jet_e_is_retained(p, d, e, N):
    """The actual displayed filter in Data.jetExponent."""
    def floor_log():
        q, n = 1, 0
        while q * p <= N:
            q *= p
            n += 1
        return n
    return e <= floor_log() and (e % 2 == 1 or p == d)


def positive_series_e_is_retained(p, d, e):
    """The localAsk and IsCollision exponent condition."""
    return e > 0 and (e % 2 == 1 or p == d)


def ceil_log_m(p, m):
    r, power = 0, 1
    while power < m:
        power *= p
        r += 1
    return r


def is_short_prime(m, p):
    return (p - 1) % m == 0 or (p + 1) % m == 0


def candidate_split_marked_index(m, a, f, log_b, x, p):
    """The candidate's exact splitMarkedIndex expression (all rationals)."""
    m, a, f, log_b, x, p = map(F, (m, a, f, log_b, x, p))
    jet_ceil = -(-F(2) * m * f * a / p // 1)
    return m * (
        128 * a * f * log_b / (m * p)
        + f * (jet_ceil / x**14 + x**40)
    )


class LinearCostSurrogateTests(unittest.TestCase):
    def test_inert_local_ask_is_all_odd_powers(self):
        # omega=1 and 1/p + 1/p^3 + ... = p/(p^2-1).
        self.assertEqual(local_ask_zero_weight(3, -1), F(3, 8))

    def test_ramified_local_ask_uses_all_positive_powers(self):
        # At p=d, chi=0, omega=1/2; e=1,2,... sum to 1/(p-1).
        self.assertEqual(local_ask_zero_weight(2, 0), F(1, 2))

    def test_e_zero_is_in_jet_at_p_d_but_not_ask_or_collision(self):
        p = d = 2
        self.assertTrue(jet_e_is_retained(p, d, 0, 4))
        self.assertFalse(positive_series_e_is_retained(p, d, 0))
        # One height-one source/target yields couplingCount(p,e=0)=1.
        self.assertEqual(coupling_height_one(p, 0), F(1))
        # Its coefficient in jetExponent is (chi-1)/2 = -1/2.
        self.assertEqual(F(0 - 1, 2) * coupling_height_one(p, 0), F(-1, 2))

    def test_e_one_cancels_only_the_first_inert_ask_term(self):
        p = 3
        first_ask_term = F(1, p)
        e1_jet_term = F(-1) * coupling_height_one(p, 1)
        full_ask = local_ask_zero_weight(p, -1)
        self.assertEqual(first_ask_term + e1_jet_term, 0)
        self.assertEqual(full_ask - first_ask_term, F(1, 24))
        self.assertGreater(full_ask - first_ask_term, 0)

    def test_e_one_cancellation_at_p_d_leaves_higher_power_tail(self):
        p = d = 2
        e1_ask = F(1, 2) * F(1, p)
        e1_jet = F(-1, 2) * coupling_height_one(p, 1)
        self.assertEqual(e1_ask + e1_jet, 0)
        self.assertEqual(local_ask_zero_weight(p, 0) - e1_ask, F(1, 4))

    def test_finite_jet_cutoff_does_not_remove_local_ask_tail(self):
        # For p=3, N=9, floor(log_3 N)=2; e=3,5,... remain in localAsk.
        full = local_ask_zero_weight(3, -1)
        through_two = local_ask_zero_weight(3, -1, cutoff=2)
        self.assertEqual(full, F(3, 8))
        self.assertEqual(through_two, F(1, 3))
        self.assertEqual(full - through_two, F(1, 24))
        # At p=d=2, N=4, e=3,4,... remain after the displayed cutoff.
        self.assertEqual(
            local_ask_zero_weight(2, 0) - local_ask_zero_weight(2, 0, cutoff=2),
            F(1, 8),
        )

    def test_p_at_least_m_can_still_be_short(self):
        # m=6,p=7 is p=m+1, so m | p-1 despite p >= m.
        self.assertGreaterEqual(7, 6)
        self.assertTrue(is_short_prime(6, 7))
        self.assertEqual((7 - 1) % 6, 0)

    def test_ceil_log_m_boundary(self):
        self.assertEqual(ceil_log_m(2, 8), 3)
        self.assertEqual(2**3, 8)
        self.assertLess(2**2, 8)
        self.assertEqual(ceil_log_m(7, 6), 1)
        self.assertGreaterEqual(7**1, 6)
        # p=m+1 is short even though ceilLogM=1.
        self.assertTrue(is_short_prime(6, 7))

    def test_plus_one_rounding_threshold_fails_without_integrality(self):
        gain, loss, beta = F(5, 2), F(1), F(2)
        self.assertLess(beta, gain - loss + 1)  # source-style strict buffer
        self.assertFalse(loss - gain <= -beta)  # required gauge implication
        self.assertEqual(loss - gain, F(-3, 2))
        self.assertEqual(-beta, F(-2))

    def test_candidate_stronger_rounding_guard_is_sufficient(self):
        gain, loss, exponent = F(5, 2), F(1), F(1)
        self.assertLess(exponent, gain - (loss + 1) + 1)
        self.assertLessEqual(loss - gain, -exponent)

    def test_mark_index_reserve_contains_x40_per_marked_prime(self):
        m, a, f, log_b, x, p = 6, 3, 2, 1, 2, 7
        reserve = candidate_split_marked_index(m, a, f, log_b, x, p)
        fixed_x_charge = F(m * f) * F(x) ** 40
        self.assertGreaterEqual(reserve, fixed_x_charge)
        self.assertEqual(fixed_x_charge, F(12 * 2**40))

    def test_mark_index_reserve_accumulates_over_primes(self):
        m, a, f, log_b, x = 6, 3, 2, 1, 2
        primes = (5, 7, 11)
        costs = [candidate_split_marked_index(m, a, f, log_b, x, p) for p in primes]
        self.assertEqual(len(costs), 3)
        self.assertGreaterEqual(sum(costs), F(3 * m * f) * F(x) ** 40)

    def test_prime_power_identity_preserves_ramified_and_inert_weights(self):
        # Lambda(p^e) coefficient here is 1-chi(p)^e.
        inert_lhs = 2 * local_ask_zero_weight(3, -1)
        inert_rhs = sum((F(1 - (-1)**e, 3**e) for e in range(1, 30)), F(0))
        self.assertEqual(inert_lhs, F(3, 4))
        self.assertEqual(inert_rhs, F(3, 4) - F(1, 4 * 3**29))
        # Exact infinite odd-power sum is approached, not terminated at e=1.
        self.assertGreater(inert_lhs, F(2, 3))
        ramified_lhs = 2 * local_ask_zero_weight(2, 0)
        ramified_rhs = sum((F(1, 2**e) for e in range(1, 30)), F(0))
        self.assertEqual(ramified_lhs, 1)
        self.assertEqual(ramified_rhs, 1 - F(1, 2**29))

    def test_thick_and_thin_nominal_weights_change_positive_part(self):
        y, p = F(1), F(2)
        thick_nominal = F(1, 2)  # a/x with a=1,x=2
        thin_nominal = F(1, 3)   # a/x1 with a=1,x1=3
        thick_e1 = max(F(0), y / p - thick_nominal)
        thin_e1 = max(F(0), y / p - thin_nominal)
        self.assertEqual(thick_e1, 0)
        self.assertEqual(thin_e1, F(1, 6))

    def test_simultaneous_witness_quantifiers_do_not_commute(self):
        witness_sets = {"twist_1": {"S1"}, "twist_2": {"S2"}}
        self.assertTrue(all(witness_sets[t] for t in witness_sets))
        common = set.intersection(*(witness_sets[t] for t in witness_sets))
        self.assertEqual(common, set())

    def test_squared_norm_bound_requires_doubled_exponent(self):
        # If ||v|| <= exp(A), then ||v||^2 <= exp(2A), not exp(A).
        norm_exponent, asserted_square_exponent = F(1), F(1)
        self.assertGreater(2 * norm_exponent, asserted_square_exponent)

    def test_global_consumer_retains_large_projection_charge(self):
        # CrystallineSplitCombined explicitly includes x^99 in combinedLengthCost.
        x, f, a = F(2), F(1), F(1)
        x_charge = x**99
        self.assertEqual(x_charge, F(2**99))
        self.assertGreater(x_charge, f * a)

    def test_linear_min_and_box_implications_have_valid_control_case(self):
        # Exact rational instance of the source candidate's three elementary lemmas.
        v, w, c, delta = map(F, (5, 3, 4, 2))
        self.assertLessEqual(c, w + delta)
        self.assertLessEqual(min(v, c), min(v, w) + delta)
        B, Bp, wp, wpp, k, q, d = map(F, (7, 9, 3, 4, 2, F(1, 2), 1))
        self.assertLessEqual(B, k * wp + d)
        self.assertLessEqual(Bp, k * wpp + d)
        self.assertLessEqual(min(B * q, Bp), k * min(wp * q, wpp) + d)


if __name__ == "__main__":
    unittest.main(verbosity=2)
