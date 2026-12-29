import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Elementary exact algebra interfaces of V031/V032, not a formalized zeta theorem. -/
open scoped BigOperators
namespace V029Packing

theorem scalar_dual (u y : ℝ) :
    4*y*u - 2*y^2 ≤ 2*u^2 := by
  nlinarith [sq_nonneg (u-y)]

theorem penalty_dual (lam p r : ℝ) (hlam : 0 < lam) :
    -(8*r^2/lam) ≤ (lam/2)*p^2 + 4*r*p := by
  rw [← neg_div]
  apply (div_le_iff₀ hlam).2
  nlinarith [sq_nonneg (lam*p + 4*r)]

theorem density_bound (s d q e : ℝ)
    (h_identity : s = 2*d - 1 + e)
    (h_population : 1 - s - 2*q ≤ 3*e) :
    3*d - 2*s - 1 ≤ q := by
  linarith

theorem adverse_density (s d q : ℝ)
    (hs : s ≤ 71604/100000) (hd : 8576315/10000000 ≤ d)
    (hq : 3*d - 2*s - 1 ≤ q) :
    1408/10000 ≤ q := by linarith

theorem geometric_net :
    (4:ℝ)*(1408/10000)*(3/100000) - 4*(9/5000000) - 41*(1/10000000)
       = 5596/1000000000 := by norm_num

theorem candidate_simple_bound (s d e : ℝ)
    (h_identity : s = 2*d-1+e) (he : 0 ≤ e)
    (hd : 85763152378920/100000000000000 + 5596/1000000000 ≤ d) :
    71527423957840/100000000000000 ≤ s := by linarith

theorem telescope (n : ℕ) (p : ℕ → ℝ) :
    (∑ i ∈ Finset.range n, (p i - p (i+1))) = p 0 - p n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- Exact rational conclusion of the overlapping-neighborhood inequality.
    The analytic packing and moment premises are assumptions here. -/
theorem mixed_target (s d q B : ℝ)
    (hs : 2*d-1 ≤ s)
    (hq : 3*d-2*s-1 ≤ q)
    (hB : 2-s ≤ B)
    (hD : 85763152378920/100000000000000 + (480/100000)*d
      + (1047/100000)*q - 4138/1000000
      - (2837/1000000)*(1/(3/4:ℝ)+(3/4:ℝ)/3-B)
      - (487/1000000)*(1/(99/100:ℝ)+(99/100:ℝ)/3-B)
      - (3/1000000)*41 ≤ d) :
    71619585/100000000 ≤ s := by
  linarith

theorem mixed_target_projected (s d q B : ℝ)
    (hs : 2*d-1 ≤ s)
    (hq : 3*d-2*s-1 ≤ q)
    (hB : 2-s ≤ B)
    (hD : 85763152378920/100000000000000 + (480/100000)*d
      + (1047/100000)*q - 4138/1000000
      - (2837/1000000)*(1/(3/4:ℝ)+(3/4:ℝ)/3-B)
      - (487/1000000)*(1/(99/100:ℝ)+(99/100:ℝ)/3-B)
      - (3/1000000)*31 ≤ d) :
    71625512/100000000 ≤ s := by
  linarith

/-- Conservative coefficients for the joint-Taylor interval certificates. -/
theorem mixed_target_conservative (s d q B : ℝ)
    (hs : 2*d-1 ≤ s)
    (hq : 3*d-2*s-1 ≤ q)
    (hB : 2-s ≤ B)
    (hD : 85763152378920/100000000000000 + (475/100000)*d
      + (1047/100000)*q - 4138/1000000
      - (2837/1000000)*(1/(3/4:ℝ)+(3/4:ℝ)/3-B)
      - (487/1000000)*(1/(99/100:ℝ)+(99/100:ℝ)/3-B)
      - (3/1000000)*41 ≤ d) :
    71611109/100000000 ≤ s := by linarith

theorem mixed_target_conservative_projected (s d q B : ℝ)
    (hs : 2*d-1 ≤ s)
    (hq : 3*d-2*s-1 ≤ q)
    (hB : 2-s ≤ B)
    (hD : 85763152378920/100000000000000 + (475/100000)*d
      + (1047/100000)*q - 4138/1000000
      - (2837/1000000)*(1/(3/4:ℝ)+(3/4:ℝ)/3-B)
      - (487/1000000)*(1/(99/100:ℝ)+(99/100:ℝ)/3-B)
      - (3/1000000)*31 ≤ d) :
    71617036/100000000 ≤ s := by linarith

#print axioms scalar_dual
#print axioms penalty_dual
#print axioms mixed_target
#print axioms mixed_target_conservative
end V029Packing
