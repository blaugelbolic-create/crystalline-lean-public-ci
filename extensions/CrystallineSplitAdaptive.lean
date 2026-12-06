import New.Selmer.CrystallineSplitEnvelopeConcrete

/-! A genuinely different joint provider: never mark at small primes.
Its exact collision charge is paid in the scalar budget instead of
the lattice index. The original Fourier witness remains at N.
The global weighted envelope chooses the entire pair, not independent
minima of incompatible witnesses. -/

noncomputable section

open Classical Polynomial Finset Gf Kernel Module Parameters Real Submodule

namespace Data
noncomputable def emptyChoiceGaugeLoss {P} (D : Data P) (p : ℕ) : ℝ := by
  classical
  exact if p ∈ D.nonsplitPrimes then max 0 (1 + D.splitGeometricEmptyCost p)
    else D.allowedLoss p

noncomputable def emptyChoiceIndexLoss {P} (D : Data P) (p : ℕ) : ℝ := by
  classical
  exact if p ∈ D.nonsplitPrimes then 0 else D.splitDepthIndexLoss p
end Data

variable {P} {D : Data P} {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]

set_option maxHeartbeats 24000000 in
lemma Data.exists_indexDvd_Bmu_divisible_emptyChoice {β : ℤ}
    (hc : β < ite (p ∈ D.nonsplitPrimes) (D.gain p) 0 - D.emptyChoiceGaugeLoss p + 1) :
    ∃ l : ℕ, l ≤ D.emptyChoiceIndexLoss p * finrank ℂ D.Column ∧ ∃ S,
      IndexDvd integralColumns S (p ^ l) ∧ ∀ ϑ Ψ, IsGoodDatum ϑ Ψ →
        p.Coprime ϑ.levelNorm → ∀ φ ∈ S, φ ∈ D.ramifiedColumns →
        (p : ℂ) ^ (-β) • Bμ ϑ Ψ φ ∈ integralFormsAt ⊤ 1 := by
  classical
  have k {ϑ Ψ φ} {c : ℝ} (h : GaugeLe 1 (p ^ c) (D.Bμ ϑ Ψ φ)) (e : c ≤ -β := by linarith) :
      (p : ℂ) ^ (-β) • Bμ ϑ Ψ φ ∈ integralFormsAt ⊤ 1 := ⟨⟨⟩, fun g ↦ by
    erw [weylGauge_smul]; grw [h g, e] <;> simp [norm_p_eq_inv, rpow_neg, NeZero.one_le, NeZero.ne]⟩
  by_cases hn : p ∈ D.nonsplitPrimes
  · have h : D.IsSmallNonsplit p := by simpa [Data.nonsplitPrimes, Nat.lt_ceil, hp.1] using hn
    have hne : p ≠ D.N := by
      intro he
      subst p
      exact (not_lt_of_ge (D.le_of_hasLogBound : D.x₁ ≤ D.N)) h.1
    have := D.hasLogUpper_of_le_of_nonneg h.1.le
    simp only [Data.emptyChoiceGaugeLoss, hn, if_true] at hc
    have hb : D.splitGeometricEmptyCost p - D.gain p ≤ -(β : ℝ) :=
      by linarith [le_max_right (0 : ℝ) (1 + D.splitGeometricEmptyCost p)]
    refine ⟨0, ?_, D.integralColumns, by simp, fun _ _ G Q φ c _ ↦ ?_⟩
    · simp [Data.emptyChoiceIndexLoss, hne, hn]
    · exact k (G.gaugeLe_geometric_empty Q c h) hb
  · by_cases hN : p = D.N
    · subst hN
      simp [Data.emptyChoiceGaugeLoss, Data.allowedLoss, hn] at hc
      have : 1 ≤ D.m * D.f * D.b := D.le_of_hasLogBound
      obtain ⟨e, he, heI⟩ := D.exists_indexDvd_fourierOp_pow_depth
      have hk : (0 : ℝ) < D.k := by exact_mod_cast D.k_pos
      have heR : (D.k : ℝ) * e ≤
          ((D.ϱ : ℝ) + 1 + 1) * D.f * D.a * finrank ℂ D.Column := by exact_mod_cast he
      have heB : (e : ℝ) ≤
          (((D.ϱ : ℝ) + 1 + 1) * D.f * D.a / D.k) * finrank ℂ D.Column := by
        rw [div_mul_eq_mul_div]
        apply (le_div_iff₀ hk).2
        nlinarith [heR]
      refine ⟨e, ?_, _, heI.comap _ le_rfl (fun _ _ ↦ mem_comap.2), fun _ _ G _ _ c r ↦
        k (D.gaugeLe_Bmu_at_N _ G r c)⟩
      simpa [Data.emptyChoiceIndexLoss, Data.splitDepthIndexLoss, hn] using heB
    · simp only [Data.emptyChoiceGaugeLoss, Data.allowedLoss, hn, hN, if_false] at hc
      have hn' : ¬D.IsSmallNonsplit p := by
        simpa [Data.nonsplitPrimes, Nat.lt_ceil, hp.1] using hn
      refine ⟨0, ?_, D.integralColumns, by simp, fun _ _ G Q φ c _ ↦ ?_⟩
      · simp [Data.emptyChoiceIndexLoss, Data.splitDepthIndexLoss, hn, hN]
      · exact k (rpow_zero _ ▸ G.gaugeLe_one Q c hN
          (by rintro rfl; apply hn'; exact ⟨D.lt_of_hasLogBound, by simp [chiK]⟩))
          (by norm_cast at *; lia)

namespace SharpCrystalline

open Data Finset Real Parameters

theorem emptyChoice_provider {P} (D : Data P) :
    JointLocalProvider D D.emptyChoiceGaugeLoss D.emptyChoiceIndexLoss where
  witness := by
    intro p hp hpad β hc
    exact D.exists_indexDvd_Bmu_divisible_emptyChoice hc
  index_zero_off_support := by
    intro p hp
    have hn : p ∉ D.nonsplitPrimes := by grind
    simp [Data.emptyChoiceIndexLoss, hn, (split_depth_local_provider D).index_zero_off_support p hp]

noncomputable def adaptiveGauge {P} (D : Data P) (i : Bool) : ℕ → ℝ :=
  if i then D.emptyChoiceGaugeLoss else depthGaugeEnvelope D

noncomputable def adaptiveIndex {P} (D : Data P) (i : Bool) : ℕ → ℝ :=
  if i then D.emptyChoiceIndexLoss else D.splitDepthIndexLoss

theorem adaptive_provider {P} (D : Data P) (i : Bool) :
    JointLocalProvider D (adaptiveGauge D i) (adaptiveIndex D i) := by
  cases i
  · simpa [adaptiveGauge, adaptiveIndex] using depthGaugeEnvelope_provider D
  · simpa [adaptiveGauge, adaptiveIndex] using emptyChoice_provider D

lemma adaptiveGauge_zero {P} (D : Data P) (i : Bool) (p : ℕ)
    (hp : p ∉ D.nonsplitPrimes ∪ {D.N}) : adaptiveGauge D i p = 0 := by
  have hn : p ∉ D.nonsplitPrimes := by grind
  cases i <;> simp [adaptiveGauge, Data.emptyChoiceGaugeLoss, hn,
    allowedLoss_zero_off_support D p hp, depthGaugeEnvelope_zero D p hp]

lemma adaptiveGauge_nonneg {P} (D : Data P) (i : Bool) (p : ℕ) :
    0 ≤ adaptiveGauge D i p := by
  have ha : 0 ≤ D.allowedLoss p := by
    unfold Data.allowedLoss Data.loss
    split_ifs <;> positivity
  have hg : 0 ≤ D.splitGeometricGaugeLoss p := by
    by_cases h : p ∈ D.nonsplitPrimes
    · simp only [Data.splitGeometricGaugeLoss, h, if_true]
      exact le_max_left _ _
    · simpa only [Data.splitGeometricGaugeLoss, h, if_false] using ha
  cases i
  · simpa [adaptiveGauge, depthGaugeEnvelope] using le_min ha hg
  · by_cases h : p ∈ D.nonsplitPrimes
    · simp [adaptiveGauge, Data.emptyChoiceGaugeLoss, h]
      exact le_max_left _ _
    · simpa [adaptiveGauge, Data.emptyChoiceGaugeLoss, h] using ha

lemma adaptiveIndex_nonneg {P} (D : Data P) (i : Bool) (p : ℕ) :
    0 ≤ adaptiveIndex D i p := by
  have hk : (0 : ℝ) < D.k := by exact_mod_cast D.k_pos
  have hi : 0 ≤ D.splitDepthIndexLoss p := by
    unfold Data.splitDepthIndexLoss Data.splitDepthMarkedIndex
    split_ifs <;> positivity
  cases i
  · simpa [adaptiveIndex] using hi
  · by_cases h : p ∈ D.nonsplitPrimes <;> simp [adaptiveIndex, Data.emptyChoiceIndexLoss, h, hi]

noncomputable def adaptivePairCap {P} (D : Data P) : ℝ :=
  ∑ p ∈ D.nonsplitPrimes ∪ {D.N},
    min (envelopeLocal D (adaptiveGauge D false) (adaptiveIndex D false) p)
        (envelopeLocal D (adaptiveGauge D true) (adaptiveIndex D true) p)

lemma adaptivePairCap_le_marked {P} (D : Data P) :
    adaptivePairCap D ≤ 2*depthGaugeEnvelopeCap D +
      10 * log (1+D.b^2) * splitDepthIndexCap D := by
  classical
  unfold adaptivePairCap depthGaugeEnvelopeCap splitDepthIndexCap
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  refine (min_le_left _ _).trans_eq ?_
  simp [adaptiveGauge, adaptiveIndex, envelopeLocal, envelopeWeight] <;> ring

set_option maxHeartbeats 12000000 in
theorem adaptive_star {P} (D : Data P) (E : Finset ℕ)
    (hE : ∀ p ∈ E, p.Prime) {AG : ℝ}
    (comparison : ∀ j : D.LiftIndex, JointComparisonAt j AG) :
    D.m * D.remainder ≤
      linkedTheoremCCost D
        (factRowCap D - E.sum (fun p ↦ 4*(D.f : ℝ)*
          ((_root_.loss D p : ℝ)-(certifiedLoss D p : ℝ))*log (p : ℝ))) AG +
      200*D.f*D.a*D.logB + splitShortCost D + splitLevelCost D +
      5*D.x^99 + adaptivePairCap D := by
  have hlog : 0 ≤ D.logB := (HasLogBound.pos D).le
  exact provider_explicit_star_envelope D E hE (adaptiveGauge D) (adaptiveIndex D)
    (adaptive_provider D) (adaptiveGauge_zero D) (adaptiveGauge_nonneg D)
    (adaptiveIndex_nonneg D) (by positivity) (chainNorm_linear_candidate D)
    comparison (span_short_ramifiedColumns_split D) (heightPerRow_split_le D)
    (splitShortCost_nonneg D) (by unfold splitLevelCost; exact le_max_left _ _)

end SharpCrystalline
