import New.Selmer.CrystallineSplitSynthesis
import New.Columns.LocalStatement

/-! Independent level-height and Fourier gauge refinement, retaining the
verified linear norm cap. The signed norm replay is not a dependency. -/
namespace SharpCrystalline
open Classical Data Finset Real Parameters Polynomial Gf Kernel Module Submodule

noncomputable def exactLevelResidual {P} (D : Data P) : ℝ :=
  max 0 (D.heightPerRow - D.mainHeight + D.m * D.remainder)

lemma exactLevelResidual_bound {P} (D : Data P) :
    D.heightPerRow ≤ D.mainHeight - D.m * D.remainder + exactLevelResidual D := by
  unfold exactLevelResidual
  linarith [le_max_right (0 : ℝ) (D.heightPerRow - D.mainHeight + D.m * D.remainder)]

lemma exactLevelResidual_le_old {P} (D : Data P) :
    exactLevelResidual D ≤ splitLevelCost D := by
  unfold exactLevelResidual
  apply max_le
  · unfold splitLevelCost
    exact le_max_left _ _
  · linarith [heightPerRow_split_le D]

lemma level_not_nonsplit {P} (D : Data P) : D.N ∉ D.nonsplitPrimes := by
  intro hn
  have h : D.IsSmallNonsplit D.N := by
    simpa [Data.nonsplitPrimes, Nat.lt_ceil, D.N_prime] using hn
  exact (not_lt_of_ge (D.le_of_hasLogBound : D.x₁ ≤ D.N)) h.1

noncomputable def tightLevelGauge {P} (D : Data P) (i : Bool) (p : ℕ) : ℝ :=
  if p = D.N then 3 * D.m * D.f * D.b + 1 else synthesisGauge D i p

lemma tightLevelGauge_le {P} (D : Data P) (i : Bool) (p : ℕ) :
    tightLevelGauge D i p ≤ synthesisGauge D i p := by
  by_cases hp : p = D.N
  · subst p
    have hn := level_not_nonsplit D
    have h : 1 ≤ D.m * D.f * D.b := D.le_of_hasLogBound
    cases i <;>
      simp [tightLevelGauge, synthesisGauge, depthGaugeEnvelope,
        Data.splitGeometricGaugeLoss, Data.allowedLoss, hn] <;> linarith
  · simp [tightLevelGauge, hp]

lemma tightLevelGauge_zero {P} (D : Data P) (i : Bool) (p : ℕ)
    (hp : p ∉ D.nonsplitPrimes ∪ {D.N}) : tightLevelGauge D i p = 0 := by
  have hn : p ≠ D.N := by grind
  simp [tightLevelGauge, hn, synthesisGauge_zero D i p hp]

lemma tightLevelGauge_nonneg {P} (D : Data P) (i : Bool) (p : ℕ) :
    0 ≤ tightLevelGauge D i p := by
  by_cases hp : p = D.N
  · simp only [tightLevelGauge, hp, if_true]
    positivity
  · simpa [tightLevelGauge, hp] using synthesisGauge_nonneg D i p

set_option maxHeartbeats 12000000 in
theorem tightLevel_provider {P} (D : Data P) (i : Bool) :
    JointLocalProvider D (tightLevelGauge D i) (synthesisIndex D i) where
  index_zero_off_support := (synthesis_provider D i).index_zero_off_support
  witness := by
    intro p hp hpad β hc
    by_cases hN : p = D.N
    · subst p
      have hn := level_not_nonsplit D
      simp only [tightLevelGauge, if_pos rfl, hn, if_false] at hc
      obtain ⟨e, he, heI⟩ := D.exists_indexDvd_fourierOp_pow_depth
      have hk : (0 : ℝ) < D.k := by exact_mod_cast D.k_pos
      have heR : (D.k : ℝ) * e ≤
          ((D.ϱ : ℝ) + 1 + 1) * D.f * D.a * finrank ℂ D.Column := by exact_mod_cast he
      have heB : (e : ℝ) ≤
          (((D.ϱ : ℝ) + 1 + 1) * D.f * D.a / D.k) * finrank ℂ D.Column := by
        rw [div_mul_eq_mul_div]
        apply (le_div_iff₀ hk).2
        nlinarith [heR]
      have k {ϑ Ψ φ} {c : ℝ} (h : GaugeLe 1 (D.N ^ c) (D.Bμ ϑ Ψ φ))
          (e : c ≤ -β) :
          (D.N : ℂ) ^ (-β) • Bμ ϑ Ψ φ ∈ integralFormsAt ⊤ 1 := ⟨⟨⟩, fun g ↦ by
        erw [weylGauge_smul]; grw [h g, e] <;> simp [norm_p_eq_inv, rpow_neg, NeZero.one_le, NeZero.ne]⟩
      refine ⟨e, ?_, _, heI.comap _ le_rfl (fun _ _ ↦ mem_comap.2), fun _ _ G _ _ c r ↦
        k (D.gaugeLe_Bmu_at_N _ G r c) (by linarith)⟩
      cases i <;> simpa [synthesisIndex, Data.splitExactIndexLoss, Data.splitDepthIndexLoss] using heB
    · exact (synthesis_provider D i).witness (by simpa [tightLevelGauge, hN] using hc)

noncomputable def refinedPairCap {P} (D : Data P) : ℝ :=
  ∑ p ∈ D.nonsplitPrimes ∪ {D.N},
    min (envelopeLocal D (tightLevelGauge D false) (synthesisIndex D false) p)
        (envelopeLocal D (tightLevelGauge D true) (synthesisIndex D true) p)

lemma refinedPairCap_le_old {P} (D : Data P) :
    refinedPairCap D ≤ synthesisPairCap D := by
  classical
  unfold refinedPairCap synthesisPairCap
  apply sum_le_sum
  intro p hp
  apply min_le_min
  all_goals
    unfold envelopeLocal
    gcongr
    exact tightLevelGauge_le D _ p


noncomputable def levelOnlyGlobalCost {P} (D : Data P) (E : Finset ℕ) : ℝ :=
  linkedTheoremCCost D
    (factRowCap D - E.sum (fun p ↦ 4*(D.f:ℝ)*
      ((_root_.loss D p:ℝ)-(certifiedLoss D p:ℝ))*log (p:ℝ)))
    (D.comparisonGlueBudget + D.comparisonLineBudget) +
  200*D.f*D.a*D.logB + splitShortCost D + exactLevelResidual D +
  5*D.x^99 + refinedPairCap D

lemma levelOnlyGlobalCost_le_old {P} (D : Data P) (E : Finset ℕ) :
    levelOnlyGlobalCost D E ≤ synthesisGlobalCost D E := by
  unfold levelOnlyGlobalCost synthesisGlobalCost
  linarith only [exactLevelResidual_le_old D, refinedPairCap_le_old D]

set_option maxHeartbeats 12000000 in
theorem levelOnly_global_star {P} (D : Data P) (E : Finset ℕ)
    (hE : ∀ p ∈ E, p.Prime) :
    D.m * D.remainder ≤ levelOnlyGlobalCost D E := by
  have hlog : 0 ≤ D.logB := (HasLogBound.pos D).le
  exact provider_explicit_star_envelope D E hE (tightLevelGauge D) (synthesisIndex D)
    (tightLevel_provider D) (tightLevelGauge_zero D) (tightLevelGauge_nonneg D)
    (synthesisIndex_nonneg D) (by positivity) (chainNorm_linear_candidate D)
    (fun j ↦ comparison_factors j) (span_short_ramifiedColumns_split D)
    (exactLevelResidual_bound D) (splitShortCost_nonneg D)
    (by unfold exactLevelResidual; exact le_max_left _ _)
end SharpCrystalline
