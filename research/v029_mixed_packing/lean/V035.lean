import Mathlib
/-! General reusable scalar theorem for joint localizer/pair certificate budgets.
The analytic packing inequality is an explicit premise. -/
namespace V035

theorem simple_frontier
    (s d q B e U b a1 a G : ℝ)
    (hd : 2*d = 1+s-e) (hq : q=d-s)
    (hB : B=2-s+3*e+U)
    (h : b+a1*d+a*q+G*(B-2) ≤ d) :
    (1-a1-a+2*(a+G))*s ≥
      2*b-(1-a1-a)+(1-a1-a+6*G)*e+2*G*U := by
  rw [hq,hB] at h
  have E := congrArg (fun x : ℝ => (1-a1-a)*x) hd
  change (1-a1-a)*(2*d) = (1-a1-a)*(1+s-e) at E
  ring_nf at h E ⊢
  linarith only [h,E]

theorem distinct_frontier
    (s d q B e U b a1 a G M : ℝ)
    (hd : 2*d = 1+s-e) (hq : q=d-s)
    (hB : B=2-s+3*e+U)
    (hM : B ≤ M) (hU : 0 ≤ U) (hG : 0 ≤ G)
    (hc : 2*G-a ≤ 0)
    (h : b+a1*d+a*q+G*(B-2) ≤ d) :
    (1-a1+2*a)*d ≥ b+(a+G)+(2*G-a)*(M-3)/2 := by
  rw [hq,hB] at h
  have he : e ≤ d+(M-3)/2 := by linarith
  have hec := mul_le_mul_of_nonpos_left he hc
  have hGU := mul_nonneg hG hU
  have E := congrArg (fun x : ℝ => (a+G)*x) hd
  change (a+G)*(2*d) = (a+G)*(1+s-e) at E
  ring_nf at h hec hGU E ⊢
  linarith only [h,hec,hGU,E]

/-- At fixed parameters, every strict decrease in the moment budget improves
the simple bound if the total coefficient on s and fee coefficient are positive. -/
theorem budget_monotone (D r c0 C1 C2 : ℝ) (hD : 0 < D) (hr : 0 < r)
    (hC : C1 < C2) : (c0-2*r*C2)/D < (c0-2*r*C1)/D := by
  apply (div_lt_div_right hD).2
  nlinarith [mul_pos hr (sub_pos.mpr hC)]

#print axioms simple_frontier
#print axioms distinct_frontier
#print axioms budget_monotone
end V035
