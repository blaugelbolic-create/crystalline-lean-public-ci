import Mathlib
/-! v0.16: finite algebraic interfaces, separate from analytic existence obligations. -/
namespace V016

theorem one_sided_cost (g u bound cost : ℝ) (hg : 0 ≤ g)
    (hu : Real.exp (-cost) ≤ u) (h : g*u ≤ Real.exp bound) :
    g ≤ Real.exp (bound+cost) := by
  calc
    g = (g * Real.exp (-cost)) * Real.exp cost := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ Real.exp bound * Real.exp cost :=
      mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hu hg).trans h)
        (Real.exp_pos _).le
    _ = _ := (Real.exp_add _ _).symm

theorem common_compression_ratio {F : Type*} [Field F]
    (m₁ m₂ c₁ c₂ a₁ a₂ common : F)
    (h₁ : m₁*c₁ = a₁*common) (h₂ : m₂*c₂ = a₂*common)
    (hm : m₂ ≠ 0) (hc : c₁ ≠ 0) (ha : a₂ ≠ 0) :
    m₁/m₂ = (c₂/c₁)*(a₁/a₂) := by
  have hcross : m₁ * (c₁*a₂) = (c₂*a₁)*m₂ := by
    calc
      m₁ * (c₁*a₂) = (m₁*c₁)*a₂ := by ring
      _ = (a₁*common)*a₂ := by rw [h₁]
      _ = a₁*(a₂*common) := by ring
      _ = a₁*(m₂*c₂) := by rw [h₂]
      _ = (c₂*a₁)*m₂ := by ring
  rw [div_mul_div_comm]
  exact (div_eq_div_iff hm (mul_ne_zero hc ha)).2 hcross

/-- Arithmetic endpoint of the complementary invariant-factor argument.
The existence of a finite torsion quotient with the asserted generator
bounds is a separate mathematical obligation. -/
theorem complementary_cost (d e k cap : ℕ) (h₁ : k ≤ d*cap)
    (h₂ : k ≤ e*cap) : k ≤ min d e * cap := by
  by_cases h : d ≤ e
  · simpa [min_eq_left h] using h₁
  · simpa [min_eq_right (Nat.le_of_not_ge h)] using h₂

theorem residual_constant :
    (5/4 : ℚ) - (313799669/743871883 : ℚ) =
      2464160739/2975487532 := by norm_num

theorem projection_integral_constant :
    (3/2 : ℚ) * (3541311/407253125 : ℚ) -
      (6694846947/729797600000 : ℚ) = 2824197021/729797600000 := by norm_num

theorem projection_fraction :
    (2824197021/729797600000 : ℚ) /
      (6694846947/729797600000 : ℚ) = 313799669/743871883 := by norm_num

theorem singular_series_error_constant :
    (5/4 : ℚ) * (6694846947/729797600000 : ℚ) -
      (3541311/407253125 : ℚ) = 8090117487/2919190400000 := by norm_num

end V016
#print axioms V016.one_sided_cost
#print axioms V016.common_compression_ratio
#print axioms V016.complementary_cost
#print axioms V016.residual_constant
#print axioms V016.projection_integral_constant
#print axioms V016.projection_fraction
#print axioms V016.singular_series_error_constant
