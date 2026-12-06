import New.Selmer.CrystallineSplitFullExactWindow

/-! Conservative asymptotic interface: the certified full-support budget
is no larger than the uncorrected finite synthesis budget. Thus the
linear-order estimate does not depend on sharp crystalline asymptotics.
The exact normalized result still uses the fully certified witness. -/
namespace SharpCrystalline
open Data Finset Real Filter Set Parameters

lemma fullCertifiedRowCap_le_factRowCap {P} (D : Data P) :
    fullCertifiedRowCap D ≤ factRowCap D := by
  rw [← full_row_cap_identity]
  apply sub_le_self
  apply Finset.sum_nonneg
  intro p hp
  rw [← certifiedRowBudget_weighted_gap]
  exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right
    (by exact_mod_cast certifiedRowBudget_le D p) (Real.log_natCast_nonneg p))

lemma fullExactGlobalCost_le_empty {P} (D : Data P) :
    fullExactGlobalCost D ≤ synthesisGlobalCost D ∅ := by
  have hc := fullExactGlobalCost_le_synthesis D
  have hr := fullCertifiedRowCap_le_factRowCap D
  have hi : exactEnvelopePairCap D ≤ synthesisPairCap D :=
    exactEnvelopePairCap_le_synthesis D
  have hm : 0 ≤ (D.m : ℝ) := by positivity
  have hk : 0 ≤ (D.k : ℝ) := by positivity
  have hrr : 0 ≤ (D.r : ℝ) := by positivity
  have h1 := mul_le_mul_of_nonneg_left hr hk
  have h2 := mul_le_mul_of_nonneg_left hr hrr
  have h3 := mul_le_mul_of_nonneg_left (add_le_add h2 h1) hm
  unfold fullExactGlobalCost synthesisGlobalCost linkedTheoremCCost linkedLiftCost
  simp only [Finset.sum_empty, sub_zero]
  linarith only [h3, hi]

/-- Explicit uniform budget implication. The linear estimate is an
exposed hypothesis on every admissible datum, not a hidden axiom. -/
theorem full_exact_normalized {P} (D : Data P) {C η : ℝ}
    (hT : 0 < (#D.thick:ℝ))
    (hC : synthesisGlobalCost D ∅ ≤ C * D.f * D.a * D.logB)
    (w : primeError P.d P.N₀ D.x₁ - towerDeg D.s / (#D.thick:ℝ) *
      primeError P.d 1 D.x₁ ≤ η) :
    primeError P.d P.N₀ D.x ≤
      C * D.f * D.logB / D.m / #D.thick + η := by
  have h := exactEnvelope_window D (fullLossPrimes D) (fullLossPrimes_prime D) hT w
  rw [fullExactGlobalCost_eq] at h
  have hc := (fullExactGlobalCost_le_empty D).trans hC
  have hm : 0 < (D.m : ℝ) := HasLogBound.pos D
  have ha : 0 < (D.a : ℝ) := HasLogBound.pos D
  calc
    _ ≤ fullExactGlobalCost D / D.m / D.a / #D.thick + η := h
    _ ≤ (C * D.f * D.a * D.logB) / D.m / D.a / #D.thick + η :=
      add_le_add_right
        (div_le_div_of_nonneg_right
          (div_le_div_of_nonneg_right
            (div_le_div_of_nonneg_right hc hm.le) ha.le) hT.le) _
    _ = _ := by field_simp [ne_of_gt hm, ne_of_gt ha, ne_of_gt hT] <;> ring

end SharpCrystalline
