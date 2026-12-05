import New.Selmer.CrystallineSplitForms
import New.Selmer.CrystallineSplitArch

/-! Final finite endpoint candidate. No asymptotics or external analytic
    theorem is assumed. The only parameter besides D is a finite prime set
    at which to take the already checked crystalline saving. -/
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

noncomputable def splitGaugeCap {P} (D : Data P) : ℝ :=
  ∑ p ∈ D.nonsplitPrimes ∪ {D.N}, D.allowedLoss p * log p

noncomputable def splitIndexCap {P} (D : Data P) : ℝ :=
  ∑ p ∈ D.nonsplitPrimes ∪ {D.N}, D.splitIndexLoss p * log p

lemma splitGaugeCap_bound {P} (D : Data P) (U : Finset ℕ) :
    ∑ p ∈ U, D.allowedLoss p * log p ≤ splitGaugeCap D := by
  unfold splitGaugeCap
  apply cap_of_support
  · intro p hp
    have hn : p ∉ D.nonsplitPrimes := by grind
    have hN : p ≠ D.N := by grind
    simp [Data.allowedLoss, hn, hN]
  · intro p hp
    apply mul_nonneg
    · have hlog : 0 ≤ D.logB := (HasLogBound.pos D).le
      unfold Data.allowedLoss Data.loss
      split_ifs <;> positivity
    · exact log_natCast_nonneg p

lemma splitIndexCap_bound {P} (D : Data P) (U : Finset ℕ) :
    ∑ p ∈ U, D.splitIndexLoss p * log p ≤ splitIndexCap D := by
  unfold splitIndexCap
  apply cap_of_support
  · intro p hp
    have hn : p ∉ D.nonsplitPrimes := by grind
    have hN : p ≠ D.N := by grind
    simp [Data.splitIndexLoss, hn, hN]
  · intro p hp
    apply mul_nonneg
    · have hlog : 0 ≤ D.logB := (HasLogBound.pos D).le
      unfold Data.splitIndexLoss Data.splitMarkedIndex
      split_ifs <;> positivity
    · exact log_natCast_nonneg p

set_option maxHeartbeats 12000000 in
theorem joint_split_explicit_star {P} (D : Data P) (A : Finset ℕ)
    (hA : ∀ p ∈ A, p.Prime) :
    D.m * D.remainder ≤
      jointTheoremCCost D (factRowCap D - A.sum (fun p ↦ 4*(D.f : ℝ)*
        ((_root_.loss D p : ℝ)-(certifiedLoss D p : ℝ))*log (p : ℝ)))
        (2*(D.r*D.B₀)) +
      splitLengthCost D (splitGaugeCap D) (splitShortCost D) (splitLevelCost D) +
      4*D.x^99 + 10*log (1+D.b^2)*splitIndexCap D := by
  exact joint_split_fact_star D A hA (splitGaugeCap_bound D) (splitIndexCap_bound D)
    (span_short_ramifiedColumns_split D) (heightPerRow_split_le D)
    (splitShortCost_nonneg D) (by unfold splitLevelCost; exact le_max_left _ _)

end SharpCrystalline
