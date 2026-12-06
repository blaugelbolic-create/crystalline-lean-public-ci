import New.Selmer.CrystallineSplitProvider
import New.Columns.CrystallineSplitDepthLocal

namespace SharpCrystalline

open Data Finset Real

private theorem cap_of_support {F : ℕ → ℝ} (S U : Finset ℕ)
    (hzero : ∀ p ∉ S, F p = 0) (hnonneg : ∀ p ∈ S, 0 ≤ F p) :
    U.sum F ≤ S.sum F := by
  classical
  calc
    _ ≤ (U ∪ S).sum F := sum_le_sum_of_subset_of_nonneg subset_union_left (by
      intro p hp hpu
      exact hnonneg p ((mem_union.mp hp).resolve_left hpu))
    _ = S.sum F := (sum_subset subset_union_right (by
      intro p hp hps
      exact hzero p hps)).symm

theorem split_depth_local_provider {P} (D : Data P) :
    JointLocalProvider D D.allowedLoss D.splitDepthIndexLoss where
  witness := by
    intro p hp hpad β hc
    exact D.exists_indexDvd_Bmu_divisible_depth hc
  index_zero_off_support := by
    intro p hp
    have hn : p ∉ D.nonsplitPrimes := by
      intro h
      exact hp (Finset.mem_union_left _ h)
    have hN : p ≠ D.N := by
      intro h
      subst p
      exact hp (Finset.mem_union_right _ (Finset.mem_singleton_self _))
    simp [Data.splitDepthIndexLoss, hn, hN]

noncomputable def splitDepthIndexCap {P} (D : Data P) : ℝ :=
  ∑ p ∈ D.nonsplitPrimes ∪ {D.N}, D.splitDepthIndexLoss p * log p

lemma splitDepthIndexCap_bound {P} (D : Data P) (U : Finset ℕ) :
    ∑ p ∈ U, D.splitDepthIndexLoss p * log p ≤ splitDepthIndexCap D := by
  classical
  unfold splitDepthIndexCap
  apply cap_of_support
  · intro p hp
    have hn : p ∉ D.nonsplitPrimes := by grind
    have hN : p ≠ D.N := by grind
    simp [Data.splitDepthIndexLoss, hn, hN]
  · intro p hp
    apply mul_nonneg
    · have hk : (0 : ℝ) < D.k := by exact_mod_cast D.k_pos
      unfold Data.splitDepthIndexLoss Data.splitDepthMarkedIndex
      split_ifs <;> positivity
    · exact log_natCast_nonneg p

set_option maxHeartbeats 12000000 in
theorem provider_explicit_star_depth {P} (D : Data P) (E : Finset ℕ)
    (hE : ∀ p ∈ E, p.Prime) {C AG : ℝ}
    (hC : 0 ≤ C)
    (normCap : ChainNormAt D C)
    (comparison : ∀ j : D.LiftIndex, JointComparisonAt j AG) :
    D.m * D.remainder ≤
      linkedTheoremCCost D
        (factRowCap D - E.sum (fun p ↦ 4*(D.f : ℝ)*
          ((_root_.loss D p : ℝ)-(certifiedLoss D p : ℝ))*log (p : ℝ))) AG +
      combinedLengthCost D C (splitGaugeCap D) (splitShortCost D) (splitLevelCost D) +
      4*D.x^99 + 10*log (1+D.b^2) *
        (∑ p ∈ D.nonsplitPrimes ∪ {D.N}, D.splitDepthIndexLoss p * log p) := by
  simpa [splitDepthIndexCap] using
    (provider_explicit_star D E hE (split_depth_local_provider D)
      (allowedLoss_zero_off_support D) hC normCap comparison
      (splitGaugeCap_bound D) (splitDepthIndexCap_bound D)
      (span_short_ramifiedColumns_split D) (heightPerRow_split_le D)
      (splitShortCost_nonneg D) (by unfold splitLevelCost; exact le_max_left _ _))

end SharpCrystalline
