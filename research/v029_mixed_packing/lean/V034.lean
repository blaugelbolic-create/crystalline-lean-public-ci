import Mathlib
/-! Local-to-global ledger and shared-center gluing, independent of zeta inputs. -/
open scoped BigOperators
namespace V034

theorem incidence_budget {I J : Type*} [Fintype I] [Fintype J]
    (w : I → J → ℝ) (e : J → ℝ)
    (he : ∀ j, 0 ≤ e j) (hcap : ∀ j, (∑ i, w i j) ≤ 1) :
    (∑ i, ∑ j, w i j * e j) ≤ ∑ j, e j := by
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j hj
  rw [← Finset.sum_mul]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (hcap j) (he j)

theorem glue_scalar (a b x u v : ℝ) (ha : 0 < a) (hb : 0 < b) :
    a*b*(u-v)^2/(a+b) ≤ a*(x-u)^2+b*(x-v)^2 := by
  apply (div_le_iff₀ (by linarith : 0 < a+b)).2
  have E : (a*(x-u)^2+b*(x-v)^2)*(a+b)-a*b*(u-v)^2 =
      (a*(x-u)+b*(x-v))^2 := by ring
  linarith [sq_nonneg (a*(x-u)+b*(x-v))]

theorem glue_vector {I : Type*} [Fintype I] (a b : ℝ)
    (x u v : I → ℝ) (ha : 0 < a) (hb : 0 < b) :
    (∑ i, a*b*(u i-v i)^2/(a+b)) ≤
      ∑ i, (a*(x i-u i)^2+b*(x i-v i)^2) := by
  exact Finset.sum_le_sum fun i _ => glue_scalar a b (x i) (u i) (v i) ha hb

/-- All multiple sites use the same loc2 factor in the source.  This is the exact
    scalar implication, with the independent analytic packing premise explicit. -/
theorem all_multiple_stability (s d q B e U C : ℝ)
    (hd : 2*d = 1+s-e)
    (hq : q=d-s)
    (hB : B=2-s+3*e+U)
    (h : (85763152378920/100000000000000:ℝ)
       + (475/100000+3474/100000000)*d
       + (1047/100000+162/100000000)*q
       - (4138/1000000+2611/100000000)
       - (2837/1000000)*(1/(3/4:ℝ)+(3/4:ℝ)/3-B)
       - (487/1000000)*(1/(99/100:ℝ)+(99/100:ℝ)/3-B)
       - (3/1000000)*C ≤ d) :
    (89712821862827/125276441400000:ℝ)
       + (8372397/8436124)*e + (13850/2109031)*U
       + (12500000/6327093)*(3/1000000)*(41-C) ≤ s := by
  linarith
#print axioms incidence_budget
#print axioms glue_scalar
#print axioms glue_vector
#print axioms all_multiple_stability
/-- A new distinct-zero bound from the very same local packing inequality.
    M is any available upper bound on the second multiplicity moment. -/
theorem distinct_frontier (s d q B e U C M : ℝ)
    (hd : 2*d = 1+s-e)
    (hq : q=d-s)
    (hB : B=2-s+3*e+U)
    (hM : B ≤ M) (hU : 0 ≤ U)
    (h : (85763152378920/100000000000000:ℝ)
       + (475/100000+3474/100000000)*d
       + (1047/100000+162/100000000)*q
       - (4138/1000000+2611/100000000)
       - (2837/1000000)*(1/(3/4:ℝ)+(3/4:ℝ)/3-B)
       - (487/1000000)*(1/(99/100:ℝ)+(99/100:ℝ)/3-B)
       - (3/1000000)*C ≤ d) :
    (215777884887827/251499228750000:ℝ)
       + (2/677439)*(41-C)
       + (63727/33871950)*(4/3-M) ≤ d := by
  linarith
#print axioms distinct_frontier
end V034
