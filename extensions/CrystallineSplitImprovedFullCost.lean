import New.Selmer.CrystallineSplitImprovedExactGauge

namespace SharpCrystalline
open Data Finset Real Parameters

noncomputable def improvedExactGaugeCap {P} (D : Data P) : ℝ :=
  ∑ p ∈ D.nonsplitPrimes ∪ {D.N}, improvedExactGauge D p * log p

lemma improvedExactGaugeCap_bound {P} (D : Data P) (U : Finset ℕ) :
    ∑ p ∈ U, improvedExactGauge D p * log p ≤ improvedExactGaugeCap D := by
  classical
  let S := D.nonsplitPrimes ∪ {D.N}
  calc
    _ ≤ (U ∪ S).sum (fun p ↦ improvedExactGauge D p * log p) :=
      sum_le_sum_of_subset_of_nonneg subset_union_left (fun p _ _ ↦
        mul_nonneg (improvedExactGauge_nonneg D p) (log_natCast_nonneg p))
    _ = improvedExactGaugeCap D := by
      unfold improvedExactGaugeCap
      exact (sum_subset subset_union_right (by
        intro p hp hps
        rw [improvedExactGauge_zero D p hps, zero_mul])).symm

lemma improvedExactGaugeCap_eq {P} (D : Data P) :
    improvedExactGaugeCap D = depthGaugeEnvelopeCap D -
      (D.m * D.f * D.b - 1) * log D.N := by
  classical
  have hN := levelPrime_not_nonsplit D
  have ha : ∑ p ∈ D.nonsplitPrimes, improvedExactGauge D p * log p =
      ∑ p ∈ D.nonsplitPrimes, depthGaugeEnvelope D p * log p := by
    apply sum_congr rfl
    intro p hp
    have hne : p ≠ D.N := by rintro rfl; exact hN hp
    simp [improvedExactGauge, hne]
  unfold improvedExactGaugeCap depthGaugeEnvelopeCap
  have hS : D.nonsplitPrimes ∪ {D.N} = insert D.N D.nonsplitPrimes := by ext p; simp [or_comm]
  rw [hS, sum_insert hN, sum_insert hN, ha, improvedExactGauge_at_N]
  simp only [improvedExactGauge, if_pos rfl]
  ring

noncomputable def improvedExactLevelHeight {P} (D : Data P) : ℝ :=
  max 0 (D.heightPerRow - D.mainHeight + D.m * D.remainder)

lemma improvedExactLevelHeight_bound {P} (D : Data P) :
    D.heightPerRow ≤ D.mainHeight - D.m * D.remainder + improvedExactLevelHeight D := by
  unfold improvedExactLevelHeight
  linarith [le_max_right (0 : ℝ) (D.heightPerRow - D.mainHeight + D.m * D.remainder)]

lemma improvedExactLevelHeight_le {P} (D : Data P) :
    improvedExactLevelHeight D ≤ splitLevelCost D := by
  unfold improvedExactLevelHeight
  apply max_le
  · unfold splitLevelCost
    exact le_max_left _ _
  · linarith [heightPerRow_split_le D]

noncomputable def improvedFullExactCost {P} (D : Data P) : ℝ :=
  linkedTheoremCCost D (fullCertifiedRowCap D)
    (D.comparisonGlueBudget + D.comparisonLineBudget) +
  200*D.f*D.a*D.logB + splitShortCost D + improvedExactLevelHeight D +
  5*D.x^99 + 2*improvedExactGaugeCap D +
  10*log (1+D.b^2)*exactMassCap D

lemma improvedFullExactCost_eq {P} (D : Data P) :
    improvedFullExactCost D = fullExactGlobalCost D -
      2*(D.m * D.f * D.b - 1)*log D.N -
      (splitLevelCost D - improvedExactLevelHeight D) := by
  unfold improvedFullExactCost fullExactGlobalCost
  rw [exactEnvelopePairCap_eq, improvedExactGaugeCap_eq]
  ring

lemma improvedFullExactCost_le {P} (D : Data P) :
    improvedFullExactCost D ≤ fullExactGlobalCost D := by
  have hm : 1 ≤ D.m * D.f * D.b := D.le_of_hasLogBound
  have hs := mul_nonneg (sub_nonneg.mpr hm) (log_natCast_nonneg D.N)
  rw [improvedFullExactCost_eq]
  linarith [improvedExactLevelHeight_le D]

set_option maxHeartbeats 6000000 in
theorem improved_full_exact_star {P} (D : Data P) :
    D.m * D.remainder ≤ improvedFullExactCost D := by
  have hlog : 0 ≤ D.logB := (HasLogBound.pos D).le
  have h := provider_explicit_star D (fullLossPrimes D) (fullLossPrimes_prime D)
    (improvedExact_provider D) (improvedExactGauge_zero D) (by positivity)
    (chainNorm_linear_candidate D) (fun j ↦ comparison_factors j)
    (improvedExactGaugeCap_bound D) (exactMassCap_bound D)
    (span_short_ramifiedColumns_split D) (improvedExactLevelHeight_bound D)
    (splitShortCost_nonneg D) (by unfold improvedExactLevelHeight; exact le_max_left _ _)
  rw [full_row_cap_identity] at h
  unfold combinedLengthCost at h
  unfold improvedFullExactCost
  linarith only [h]

end SharpCrystalline
