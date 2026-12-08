import New.Heights.Heights
import New.Selmer.V016Core

open Filter Finset Real

namespace V017

/-- At each place the actual rank may be smaller than the common rank cap. -/
lemma rank_cost_le_pow (x : ℝ) (hx : 0 < x) (hx' : x ≤ 1) (t q : ℕ)
    (ht : t ≤ q) :
    Real.exp (-(q : ℝ) * (-Real.log x)) ≤ x ^ t := by
  have ht' : (t : ℝ) ≤ q := by exact_mod_cast ht
  have hlog : Real.log x ≤ 0 := Real.log_nonpos hx.le hx'
  calc
    Real.exp (-(q : ℝ) * (-Real.log x)) = Real.exp ((q : ℝ) * Real.log x) := by
      congr 1 <;> ring
    _ ≤ Real.exp ((t : ℝ) * Real.log x) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right ht' hlog)
    _ = x ^ t := by rw [Real.exp_nat_mul, Real.exp_log hx]

/-- Global clearing: pay q log n at the Archimedean place by choosing
n^q c0 as the height witness. No separate prime-valuation summation or
algebraicity claim for the original comparison coefficients is needed. -/
lemma heightLe_ratio_clear (n : ℕ) (hn : n ≠ 0) (q : ℕ)
    (c0 : ℂ) (c : PrimePadicIso → ℂ) (hc0 : c0 ≠ 0)
    (α B : ℝ) (e : ℕ → ℝ)
    (harch : ∀ σ : ℂ ≃+* ℂ, ‖σ c0‖ ≤ Real.exp α)
    (hpad : ∀ ι : PrimePadicIso, ‖ι.2 ((n : ℂ)^q * c ι)‖ ≤ Real.exp (e ι.1))
    (hsum : ∀ᶠ M in atTop, ∑ l ∈ range M with l.Prime, e l ≤ B) :
    HeightLe (α + B + (q : ℝ) * Real.log n) (fun ι ↦ c ι / c0) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  refine ⟨(n : ℂ)^q * c0, α + (q : ℝ) * Real.log n, e,
    mul_ne_zero (pow_ne_zero _ hnC) hc0, ?_, ?_, ?_⟩
  · intro σ
    calc
      ‖σ ((n : ℂ)^q * c0)‖ = (n : ℝ)^q * ‖σ c0‖ := by simp
      _ ≤ (n : ℝ)^q * Real.exp α :=
        mul_le_mul_of_nonneg_left (harch σ) (pow_nonneg hnR.le _)
      _ = Real.exp (α + (q : ℝ) * Real.log n) := by
        rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hnR, mul_comm]
  · intro ι
    convert hpad ι using 2
    field_simp [hc0] <;> ring
  · filter_upwards [hsum] with M hM
    linarith

/-- Common compression factor cancellation and the height witness above
combine with the existing Hecke-ratio height, without assuming the cut is
invariant under the common comparison Gram. -/
lemma heightLe_common_cut_ratio (n : ℕ) (hn : n ≠ 0) (q : ℕ)
    (m0 c0 a0 common : ℂ) (m c a : PrimePadicIso → ℂ)
    (hm : ∀ ι, m ι ≠ 0) (hc0 : c0 ≠ 0) (ha : ∀ ι, a ι ≠ 0)
    (h0 : m0 * c0 = a0 * common)
    (h : ∀ ι, m ι * c ι = a ι * common)
    (α B H : ℝ) (e : ℕ → ℝ)
    (harch : ∀ σ : ℂ ≃+* ℂ, ‖σ c0‖ ≤ Real.exp α)
    (hpad : ∀ ι : PrimePadicIso, ‖ι.2 ((n : ℂ)^q * c ι)‖ ≤ Real.exp (e ι.1))
    (hsum : ∀ᶠ M in atTop, ∑ l ∈ range M with l.Prime, e l ≤ B)
    (hhecke : HeightLe H (fun ι ↦ a0 / a ι)) :
    HeightLe (α + B + (q : ℝ) * Real.log n + H) (fun ι ↦ m0 / m ι) := by
  have hc := heightLe_ratio_clear n hn q c0 c hc0 α B e harch hpad hsum
  convert hc.mul hhecke using 1
  funext ι
  exact V016.common_compression_ratio m0 (m ι) c0 (c ι) a0 (a ι) common
    h0 (h ι) (hm ι) hc0 (ha ι)

end V017

#print axioms V017.rank_cost_le_pow
#print axioms V017.heightLe_ratio_clear
#print axioms V017.heightLe_common_cut_ratio
