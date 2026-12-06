import New.Selmer.CrystallineSplitGeometricWitness
import New.Selmer.CrystallineSplitDepthProvider
import New.Selmer.CrystallineSplitComparison

/-! End-to-end finite geometric gauge + depth index + divlog comparison.
The explicit weighted caps are finite sums; their uniform analytic
evaluation is a separate task, not a hypothesis hidden in the witness. -/

namespace SharpCrystalline

open Data Finset Real Parameters

lemma geometricGauge_zero_off_support {P} (D : Data P) :
    ∀ p, p ∉ D.nonsplitPrimes ∪ {D.N} → D.splitGeometricGaugeLoss p = 0 := by
  intro p hp
  have hn : p ∉ D.nonsplitPrimes := by grind
  simp [Data.splitGeometricGaugeLoss, hn, allowedLoss_zero_off_support D p hp]

theorem geometric_depth_local_provider {P} (D : Data P) :
    JointLocalProvider D D.splitGeometricGaugeLoss D.splitDepthIndexLoss where
  witness := by
    intro p hp hpad β hc
    exact D.exists_indexDvd_Bmu_divisible_geometric hc
  index_zero_off_support := (split_depth_local_provider D).index_zero_off_support

noncomputable def geometricGaugeCap {P} (D : Data P) : ℝ :=
  ∑ p ∈ D.nonsplitPrimes ∪ {D.N}, D.splitGeometricGaugeLoss p * log p

lemma geometricGaugeCap_bound {P} (D : Data P) (U : Finset ℕ) :
    ∑ p ∈ U, D.splitGeometricGaugeLoss p * log p ≤ geometricGaugeCap D := by
  classical
  let S := D.nonsplitPrimes ∪ {D.N}
  have hnon (p : ℕ) : 0 ≤ D.splitGeometricGaugeLoss p * log p := by
    apply mul_nonneg _ (log_natCast_nonneg p)
    by_cases h : p ∈ D.nonsplitPrimes
    · simp only [Data.splitGeometricGaugeLoss, h, if_true]
      exact le_max_left _ _
    · simp only [Data.splitGeometricGaugeLoss, Data.allowedLoss, h, if_false]
      split_ifs <;> positivity
  calc
    _ ≤ (U ∪ S).sum (fun p ↦ D.splitGeometricGaugeLoss p * log p) :=
      sum_le_sum_of_subset_of_nonneg subset_union_left (fun p _ _ ↦ hnon p)
    _ = geometricGaugeCap D := by
      unfold geometricGaugeCap
      exact (sum_subset subset_union_right (by
        intro p hp hps
        rw [geometricGauge_zero_off_support D p hps, zero_mul])).symm

noncomputable def geometricDepthDivLogCost {P} (D : Data P) (E : Finset ℕ) : ℝ :=
  linkedTheoremCCost D
    (factRowCap D - E.sum (fun p ↦ 4*(D.f : ℝ)*
      ((_root_.loss D p : ℝ)-(certifiedLoss D p : ℝ))*log (p : ℝ)))
    (2*(D.r*D.B₀ / D.logB)) +
  combinedLengthCost D (200*D.f*D.a*D.logB) (geometricGaugeCap D)
    (splitShortCost D) (splitLevelCost D) + 4*D.x^99 +
  10*log (1+D.b^2)*splitDepthIndexCap D

set_option maxHeartbeats 12000000 in
theorem geometric_depth_divlog_star {P} (D : Data P) (E : Finset ℕ)
    (hE : ∀ p ∈ E, p.Prime) :
    D.m * D.remainder ≤ geometricDepthDivLogCost D E := by
  have hlog : 0 ≤ D.logB := (HasLogBound.pos D).le
  exact provider_explicit_star D E hE (geometric_depth_local_provider D)
    (geometricGauge_zero_off_support D) (by positivity)
    (chainNorm_linear_candidate D) (fun j ↦ comparison_divlog j)
    (geometricGaugeCap_bound D) (splitDepthIndexCap_bound D)
    (span_short_ramifiedColumns_split D) (heightPerRow_split_le D)
    (splitShortCost_nonneg D) (by unfold splitLevelCost; exact le_max_left _ _)

theorem geometric_depth_divlog_window {P} (D : Data P) (E : Finset ℕ)
    (hE : ∀ p ∈ E, p.Prime) (hT : 0 < (#D.thick : ℝ)) {η : ℝ}
    (w : primeError P.d P.N₀ D.x₁ - towerDeg D.s / (#D.thick : ℝ) *
      primeError P.d 1 D.x₁ ≤ η) :
    primeError P.d P.N₀ D.x ≤ geometricDepthDivLogCost D E / D.m / D.a / #D.thick + η := by
  have hglobal := geometric_depth_divlog_star D E hE
  calc
    primeError P.d P.N₀ D.x = D.m * D.remainder / D.m / D.a / #D.thick +
      (primeError P.d P.N₀ D.x₁ - towerDeg D.s / #D.thick * primeError P.d 1 D.x₁) := by
      simp [remainder_eq, tops, card_placeClass_eq, field, HasLogBound.pos D, ne_of_gt, hT]
    _ ≤ _ := by grw [hglobal, w]

end SharpCrystalline
