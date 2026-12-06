import New.Selmer.CrystallineSplitComparisonFactors
import New.Selmer.CrystallineSplitExactMass

/-! Synthesis of the independently verified common comparison and
the sharper marked mass provider. Choose entire local witnesses,
retaining the previous concrete envelope as a competing option. -/

namespace SharpCrystalline

open Data Finset Real Parameters

noncomputable def synthesisGauge {P} (D : Data P) (i : Bool) : ℕ → ℝ :=
  if i then D.splitGeometricGaugeLoss else depthGaugeEnvelope D

noncomputable def synthesisIndex {P} (D : Data P) (i : Bool) : ℕ → ℝ :=
  if i then D.splitExactIndexLoss else D.splitDepthIndexLoss

theorem synthesis_provider {P} (D : Data P) (i : Bool) :
    JointLocalProvider D (synthesisGauge D i) (synthesisIndex D i) := by
  cases i
  · simpa [synthesisGauge, synthesisIndex] using depthGaugeEnvelope_provider D
  · simpa [synthesisGauge, synthesisIndex] using exactMass_provider D

lemma synthesisGauge_zero {P} (D : Data P) (i : Bool) (p : ℕ)
    (hp : p ∉ D.nonsplitPrimes ∪ {D.N}) : synthesisGauge D i p = 0 := by
  cases i <;> simp [synthesisGauge, geometricGauge_zero_off_support D p hp,
    depthGaugeEnvelope_zero D p hp]

lemma synthesisGauge_nonneg {P} (D : Data P) (i : Bool) (p : ℕ) :
    0 ≤ synthesisGauge D i p := by
  have ha : 0 ≤ D.allowedLoss p := by
    unfold Data.allowedLoss Data.loss
    split_ifs <;> positivity
  have hg : 0 ≤ D.splitGeometricGaugeLoss p := by
    by_cases h : p ∈ D.nonsplitPrimes
    · simp only [Data.splitGeometricGaugeLoss, h, if_true]
      exact le_max_left _ _
    · simpa only [Data.splitGeometricGaugeLoss, h, if_false] using ha
  cases i
  · simpa [synthesisGauge, depthGaugeEnvelope] using le_min ha hg
  · simpa [synthesisGauge] using hg

lemma synthesisIndex_nonneg {P} (D : Data P) (i : Bool) (p : ℕ) :
    0 ≤ synthesisIndex D i p := by
  have hk : (0 : ℝ) < D.k := by exact_mod_cast D.k_pos
  cases i
  · simp [synthesisIndex, Data.splitDepthIndexLoss, Data.splitDepthMarkedIndex]
    split_ifs <;> positivity
  · simp [synthesisIndex, Data.splitExactIndexLoss, Data.splitExactMarkedIndex]
    split_ifs <;> positivity

noncomputable def synthesisPairCap {P} (D : Data P) : ℝ :=
  ∑ p ∈ D.nonsplitPrimes ∪ {D.N},
    min (envelopeLocal D (synthesisGauge D false) (synthesisIndex D false) p)
        (envelopeLocal D (synthesisGauge D true) (synthesisIndex D true) p)

lemma synthesisPairCap_le_previous {P} (D : Data P) :
    synthesisPairCap D ≤ 2 * depthGaugeEnvelopeCap D +
      10 * log (1+D.b^2) * splitDepthIndexCap D := by
  classical
  unfold synthesisPairCap depthGaugeEnvelopeCap splitDepthIndexCap
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  refine (min_le_left _ _).trans_eq ?_
  simp [synthesisGauge, synthesisIndex, envelopeLocal, envelopeWeight] <;> ring

lemma synthesisPairCap_le_exact {P} (D : Data P) :
    synthesisPairCap D ≤ 2 * geometricGaugeCap D +
      10 * log (1+D.b^2) * exactMassCap D := by
  classical
  unfold synthesisPairCap geometricGaugeCap exactMassCap
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  refine (min_le_right _ _).trans_eq ?_
  simp [synthesisGauge, synthesisIndex, envelopeLocal, envelopeWeight] <;> ring

noncomputable def synthesisGlobalCost {P} (D : Data P) (E : Finset ℕ) : ℝ :=
  linkedTheoremCCost D
    (factRowCap D - E.sum (fun p ↦ 4*(D.f:ℝ)*
      ((_root_.loss D p:ℝ)-(certifiedLoss D p:ℝ))*log (p:ℝ)))
    (D.comparisonGlueBudget + D.comparisonLineBudget) +
  200*D.f*D.a*D.logB + splitShortCost D + splitLevelCost D +
  5*D.x^99 + synthesisPairCap D

set_option maxHeartbeats 12000000 in
theorem synthesis_star {P} (D : Data P) (E : Finset ℕ)
    (hE : ∀ p ∈ E, p.Prime) :
    D.m * D.remainder ≤ synthesisGlobalCost D E := by
  have hlog : 0 ≤ D.logB := (HasLogBound.pos D).le
  exact provider_explicit_star_envelope D E hE (synthesisGauge D) (synthesisIndex D)
    (synthesis_provider D) (synthesisGauge_zero D) (synthesisGauge_nonneg D)
    (synthesisIndex_nonneg D) (by positivity) (chainNorm_linear_candidate D)
    (fun j ↦ comparison_factors j) (span_short_ramifiedColumns_split D)
    (heightPerRow_split_le D) (splitShortCost_nonneg D)
    (by unfold splitLevelCost; exact le_max_left _ _)

theorem synthesis_window {P} (D : Data P) (E : Finset ℕ)
    (hE : ∀ p ∈ E, p.Prime) (hT : 0 < (#D.thick:ℝ)) {η:ℝ}
    (w : primeError P.d P.N₀ D.x₁ - towerDeg D.s / (#D.thick:ℝ) *
      primeError P.d 1 D.x₁ ≤ η) :
    primeError P.d P.N₀ D.x ≤ synthesisGlobalCost D E / D.m / D.a / #D.thick + η := by
  have hglobal : D.m * D.remainder ≤ synthesisGlobalCost D E := synthesis_star D E hE
  calc
    primeError P.d P.N₀ D.x = D.m * D.remainder / D.m / D.a / #D.thick +
      (primeError P.d P.N₀ D.x₁ - towerDeg D.s / #D.thick * primeError P.d 1 D.x₁) := by
        simp [remainder_eq, tops, card_placeClass_eq, field, HasLogBound.pos D, ne_of_gt, hT]
    _ ≤ _ := by grw [hglobal, w]

end SharpCrystalline
