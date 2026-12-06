import New.Selmer.CrystallineSplitSynthesis

/-! Replay the original gauge proof on the exact-mass lattice.
No independent minima of witnesses are used. -/
noncomputable section
open Classical Polynomial Finset Gf Kernel Module Parameters Real Submodule
variable {P} {D : Data P} {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
set_option maxHeartbeats 12000000 in
lemma Data.exists_indexDvd_Bmu_divisible_oldExact {β : ℤ}
    (hc : β < ite (p ∈ D.nonsplitPrimes) (D.gain p) 0 - D.allowedLoss p + 1) :
    ∃ l : ℕ, l ≤ D.splitExactIndexLoss p * finrank ℂ D.Column ∧ ∃ S,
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
    simp only [Data.allowedLoss, hn, if_true] at hc
    have := D.hasLogUpper_of_le_of_nonneg h.1.le
    have := D.le_of_hasLogBound (F := 1).trans (D.le_loss p)
    by_cases hs : D.IsServed p
    · obtain ⟨Λ, hΛ⟩ := D.exists_isMarked h.1 hs
      simp only [Data.splitExactIndexLoss, hne, hn, hs, if_false, if_true]
      peel (hΛ.hasType_prod_markOperator_pow_exact hs).2
      refine ⟨_, this, fun _ _ G Q _ e _ ↦ ?_⟩
      obtain ⟨_, ⟨u, U, rfl⟩, _, ⟨v, V, rfl⟩, rfl⟩ := mem_sup.1 e
      simpa using!
        add_mem (k (G.gaugeLe_Bmu_of_isMarked Q U hΛ)) (k (G.gaugeLe_pow_jetCeil_smul Q V h))
    · have hcollision := D.mul_collisionSum_le_loss h hs
      refine ⟨0, ?_, D.integralColumns, by simp, fun _ _ G Q φ c _ ↦ ?_⟩
      · simp [Data.splitExactIndexLoss, hne, hn, hs]
      · exact k (G.gaugeLe_collisionSum Q c h)
  · by_cases hN : p = D.N
    · subst hN
      simp [Data.allowedLoss, hn] at hc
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
      simpa [Data.splitExactIndexLoss, hn] using heB
    · simp only [Data.allowedLoss, hn, hN, if_false] at hc
      have hn' : ¬D.IsSmallNonsplit p := by
        simpa [Data.nonsplitPrimes, Nat.lt_ceil, hp.1] using hn
      refine ⟨0, ?_, D.integralColumns, by simp, fun _ _ G Q φ c _ ↦ ?_⟩
      · simp [Data.splitExactIndexLoss, hn, hN]
      · exact k (rpow_zero _ ▸ G.gaugeLe_one Q c hN
          (by rintro rfl; apply hn'; exact ⟨D.lt_of_hasLogBound, by simp [chiK]⟩))
          (by norm_cast at *; lia)


namespace SharpCrystalline
open Data Finset Real Parameters

theorem oldExact_provider {P} (D : Data P) :
    JointLocalProvider D D.allowedLoss D.splitExactIndexLoss where
  witness := by
    intro p hp hpad β hc
    exact D.exists_indexDvd_Bmu_divisible_oldExact hc
  index_zero_off_support := (exactMass_provider D).index_zero_off_support

theorem exactEnvelope_provider {P} (D : Data P) :
    JointLocalProvider D (depthGaugeEnvelope D) D.splitExactIndexLoss where
  witness := by
    intro p hp hpad β hc
    by_cases h : D.allowedLoss p ≤ D.splitGeometricGaugeLoss p
    · exact (oldExact_provider D).witness
        (by simpa only [depthGaugeEnvelope, min_eq_left h] using hc)
    · exact (exactMass_provider D).witness
        (by simpa only [depthGaugeEnvelope, min_eq_right (le_of_lt (lt_of_not_ge h))] using hc)
  index_zero_off_support := (exactMass_provider D).index_zero_off_support

lemma exactIndex_le_depth {P} (D : Data P) (p : ℕ) :
    D.splitExactIndexLoss p ≤ D.splitDepthIndexLoss p := by
  classical
  have ht : (#D.tops : ℝ) ≤ D.f := by
    exact_mod_cast (card_le_univ D.tops)
  unfold Data.splitExactIndexLoss Data.splitDepthIndexLoss
  split_ifs
  · exact le_rfl
  · unfold Data.splitExactMarkedIndex Data.splitDepthMarkedIndex
    gcongr <;> first | positivity | linarith
  all_goals exact le_rfl

lemma exactEnvelope_local_le {P} (D : Data P) (p : ℕ) (i : Bool) :
    envelopeLocal D (depthGaugeEnvelope D) D.splitExactIndexLoss p ≤
      envelopeLocal D (synthesisGauge D i) (synthesisIndex D i) p := by
  have hw : 0 ≤ envelopeWeight D := by
    unfold envelopeWeight
    exact mul_nonneg (by norm_num) (Real.log_nonneg (by nlinarith [sq_nonneg D.b]))
  have hp := log_natCast_nonneg p
  cases i
  · simp [synthesisGauge, synthesisIndex]
    unfold envelopeLocal
    gcongr <;> exact exactIndex_le_depth D p
  · simp [synthesisGauge, synthesisIndex]
    unfold envelopeLocal
    gcongr <;> exact min_le_right _ _

noncomputable def exactEnvelopePairCap {P} (D : Data P) : ℝ :=
  ∑ p ∈ D.nonsplitPrimes ∪ {D.N},
    envelopeLocal D (depthGaugeEnvelope D) D.splitExactIndexLoss p

lemma exactEnvelopePairCap_le_synthesis {P} (D : Data P) :
    exactEnvelopePairCap D ≤ synthesisPairCap D := by
  classical
  unfold exactEnvelopePairCap synthesisPairCap
  exact sum_le_sum fun p _ ↦ le_min (exactEnvelope_local_le D p false)
    (exactEnvelope_local_le D p true)

lemma exactEnvelopePairCap_eq {P} (D : Data P) :
    exactEnvelopePairCap D = 2*depthGaugeEnvelopeCap D +
      10*log (1+D.b^2)*exactMassCap D := by
  classical
  unfold exactEnvelopePairCap depthGaugeEnvelopeCap exactMassCap
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  unfold envelopeLocal envelopeWeight
  ring

noncomputable def exactEnvelopeGlobalCost {P} (D : Data P) (E : Finset ℕ) : ℝ :=
  linkedTheoremCCost D
    (factRowCap D - E.sum (fun p ↦ 4*(D.f:ℝ)*
      ((_root_.loss D p:ℝ)-(certifiedLoss D p:ℝ))*log (p:ℝ)))
    (D.comparisonGlueBudget + D.comparisonLineBudget) +
  200*D.f*D.a*D.logB + splitShortCost D + splitLevelCost D +
  5*D.x^99 + exactEnvelopePairCap D

lemma exactEnvelopeGlobalCost_le_synthesis {P} (D : Data P) (E : Finset ℕ) :
    exactEnvelopeGlobalCost D E ≤ synthesisGlobalCost D E := by
  unfold exactEnvelopeGlobalCost synthesisGlobalCost
  linarith only [exactEnvelopePairCap_le_synthesis D]

set_option maxHeartbeats 12000000 in
theorem exactEnvelope_star {P} (D : Data P) (E : Finset ℕ)
    (hE : ∀ p ∈ E, p.Prime) :
    D.m * D.remainder ≤ exactEnvelopeGlobalCost D E := by
  have hlog : 0 ≤ D.logB := (HasLogBound.pos D).le
  have h := provider_explicit_star D E hE (exactEnvelope_provider D)
    (depthGaugeEnvelope_zero D) (by positivity)
    (chainNorm_linear_candidate D) (fun j ↦ comparison_factors j)
    (depthGaugeEnvelopeCap_bound D) (exactMassCap_bound D)
    (span_short_ramifiedColumns_split D) (heightPerRow_split_le D)
    (splitShortCost_nonneg D) (by unfold splitLevelCost; exact le_max_left _ _)
  unfold exactEnvelopeGlobalCost
  rw [exactEnvelopePairCap_eq]
  unfold combinedLengthCost at h
  linarith only [h]

theorem exactEnvelope_window {P} (D : Data P) (E : Finset ℕ)
    (hE : ∀ p ∈ E, p.Prime) (hT : 0 < (#D.thick:ℝ)) {η:ℝ}
    (w : primeError P.d P.N₀ D.x₁ - towerDeg D.s / (#D.thick:ℝ) *
      primeError P.d 1 D.x₁ ≤ η) :
    primeError P.d P.N₀ D.x ≤ exactEnvelopeGlobalCost D E / D.m / D.a / #D.thick + η := by
  have hglobal := exactEnvelope_star D E hE
  calc
    primeError P.d P.N₀ D.x = D.m * D.remainder / D.m / D.a / #D.thick +
      (primeError P.d P.N₀ D.x₁ - towerDeg D.s / #D.thick * primeError P.d 1 D.x₁) := by
        simp [remainder_eq, tops, card_placeClass_eq, field, HasLogBound.pos D, ne_of_gt, hT]
    _ ≤ _ := by grw [hglobal, w]

end SharpCrystalline
