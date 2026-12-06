import New.Selmer.CrystallineSplitEnvelope
import New.Selmer.CrystallineSplitGeometricProvider

/-! Concrete common-witness envelope of the two certified depth providers.
Both use the same depth-index bound, so the pair envelope specializes to
the smaller of the two gauge allowances at each prime. This is not an
independent minimum of unrelated lattice index and gauge bounds. -/

namespace SharpCrystalline

open Data Finset Real Parameters

noncomputable def depthGaugeEnvelope {P} (D : Data P) (p : ℕ) : ℝ :=
  min (D.allowedLoss p) (D.splitGeometricGaugeLoss p)

theorem depthGaugeEnvelope_provider {P} (D : Data P) :
    JointLocalProvider D (depthGaugeEnvelope D) D.splitDepthIndexLoss where
  witness := by
    intro p hp hpad β hc
    by_cases h : D.allowedLoss p ≤ D.splitGeometricGaugeLoss p
    · exact (split_depth_local_provider D).witness
        (by simpa only [depthGaugeEnvelope, min_eq_left h] using hc)
    · exact (geometric_depth_local_provider D).witness
        (by simpa only [depthGaugeEnvelope, min_eq_right (le_of_lt (lt_of_not_ge h))] using hc)
  index_zero_off_support := (split_depth_local_provider D).index_zero_off_support

noncomputable def depthGaugeEnvelopeCap {P} (D : Data P) : ℝ :=
  ∑ p ∈ D.nonsplitPrimes ∪ {D.N}, depthGaugeEnvelope D p * log p

lemma depthGaugeEnvelopeCap_le_old {P} (D : Data P) :
    depthGaugeEnvelopeCap D ≤ splitGaugeCap D := by
  classical
  unfold depthGaugeEnvelopeCap
  calc
    _ ≤ ∑ p ∈ D.nonsplitPrimes ∪ {D.N}, D.allowedLoss p * log p :=
      sum_le_sum (fun p _ ↦ mul_le_mul_of_nonneg_right
        (min_le_left _ _) (log_natCast_nonneg p))
    _ ≤ splitGaugeCap D := splitGaugeCap_bound D _

lemma depthGaugeEnvelopeCap_le_geometric {P} (D : Data P) :
    depthGaugeEnvelopeCap D ≤ geometricGaugeCap D := by
  classical
  unfold depthGaugeEnvelopeCap geometricGaugeCap
  exact sum_le_sum (fun p _ ↦ mul_le_mul_of_nonneg_right
    (min_le_right _ _) (log_natCast_nonneg p))

lemma depthGaugeEnvelope_zero {P} (D : Data P) (p : ℕ)
    (hp : p ∉ D.nonsplitPrimes ∪ {D.N}) : depthGaugeEnvelope D p = 0 := by
  simp [depthGaugeEnvelope, allowedLoss_zero_off_support D p hp,
    geometricGauge_zero_off_support D p hp]

lemma depthGaugeEnvelopeCap_bound {P} (D : Data P) (U : Finset ℕ) :
    ∑ p ∈ U, depthGaugeEnvelope D p * log p ≤ depthGaugeEnvelopeCap D := by
  classical
  let S := D.nonsplitPrimes ∪ {D.N}
  have hnon (p : ℕ) : 0 ≤ depthGaugeEnvelope D p := by
    have hlog : 0 ≤ D.logB := (HasLogBound.pos D).le
    have ha : 0 ≤ D.allowedLoss p := by
      unfold Data.allowedLoss Data.loss
      split_ifs <;> positivity
    have hg : 0 ≤ D.splitGeometricGaugeLoss p := by
      by_cases h : p ∈ D.nonsplitPrimes
      · simp only [Data.splitGeometricGaugeLoss, h, if_true]
        exact le_max_left _ _
      · simpa only [Data.splitGeometricGaugeLoss, h, if_false] using ha
    exact le_min ha hg
  calc
    _ ≤ (U ∪ S).sum (fun p ↦ depthGaugeEnvelope D p * log p) :=
      sum_le_sum_of_subset_of_nonneg subset_union_left (fun p _ _ ↦
        mul_nonneg (hnon p) (log_natCast_nonneg p))
    _ = depthGaugeEnvelopeCap D := by
      unfold depthGaugeEnvelopeCap
      exact (sum_subset subset_union_right (by
        intro p hp hps
        rw [depthGaugeEnvelope_zero D p hps, zero_mul])).symm

set_option maxHeartbeats 12000000 in
theorem depthGaugeEnvelope_star {P} (D : Data P) (E : Finset ℕ)
    (hE : ∀ p ∈ E, p.Prime) :
    D.m * D.remainder ≤
      linkedTheoremCCost D
        (factRowCap D - E.sum (fun p ↦ 4*(D.f : ℝ)*
          ((_root_.loss D p : ℝ)-(certifiedLoss D p : ℝ))*log (p : ℝ)))
        (2*(D.r*D.B₀ / D.logB)) +
      combinedLengthCost D (200*D.f*D.a*D.logB) (depthGaugeEnvelopeCap D)
        (splitShortCost D) (splitLevelCost D) + 4*D.x^99 +
      10*log (1+D.b^2)*splitDepthIndexCap D := by
  have hlog : 0 ≤ D.logB := (HasLogBound.pos D).le
  exact provider_explicit_star D E hE (depthGaugeEnvelope_provider D)
    (depthGaugeEnvelope_zero D) (by positivity)
    (chainNorm_linear_candidate D) (fun j ↦ comparison_divlog j)
    (depthGaugeEnvelopeCap_bound D) (splitDepthIndexCap_bound D)
    (span_short_ramifiedColumns_split D) (heightPerRow_split_le D)
    (splitShortCost_nonneg D) (by unfold splitLevelCost; exact le_max_left _ _)

end SharpCrystalline
