import Mathlib
/-! V033 exact scalar consequence; the analytic inequalities remain premises. -/
namespace V033
theorem stability (s d q B e R U C : ℝ)
  (hd : 2*d = 1+s-e)
  (hq : q = 3*d-2*s-1+R)
  (hB : B = 2-s+3*e+U)
  (h : (85763152378920/100000000000000:ℝ)
     + (475/100000+3474/100000000)*d
     + (1047/100000+162/100000000)*q
     - (4138/1000000+2611/100000000)
     - (2837/1000000)*(1/(3/4:ℝ)+(3/4:ℝ)/3-B)
     - (487/1000000)*(1/(99/100:ℝ)+(99/100:ℝ)/3-B)
     - (3/1000000)*C ≤ d) :
  (89712821862827/125276441400000:ℝ)
   + (4098935/4218062)*e + (174527/8436124)*R
   + (13850/2109031)*U + (12500000/6327093)*(3/1000000)*(41-C) ≤ s := by
   linarith

theorem higher_multiplicity_identity (m : ℝ) :
   m^2 = 2*m+3*(m-2)+(m-2)*(m-3) := by ring

theorem excess_mass (m : ℝ) (hm : 3 ≤ m) : m ≤ 3*(m-2) := by linarith

theorem pair_tail_budget (d q L : ℝ) (hL : L ≤ 1) :
   (339/10000000:ℝ)*d + 2*(25/100000000)*q - 3*(854/100000000)*L
   + 7*((12/100000000:ℝ)*d + 2*(8/100000000)*q) - 49*(1/100000000)*L
   ≥ (3474/100000000:ℝ)*d + (162/100000000)*q - (2611/100000000) := by
   linarith
#print axioms stability
#print axioms higher_multiplicity_identity
#print axioms pair_tail_budget
end V033
