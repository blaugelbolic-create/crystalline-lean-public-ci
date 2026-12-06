import New.Selmer.CrystallineSplitGeometricProvider

/-! Retain the actual top mass in the verified marked Hecke estimate.
Pair marked tops with conjugate-marked tops using the original odd
cyclotomic order. No change to operators, gauge thresholds or Fourier
witnesses. The new finite endpoint is conditional on successful replay. -/

noncomputable section

open Classical Polynomial Finset Gf Kernel Module Parameters Real Submodule

namespace Data

noncomputable def splitExactMarkedIndex {P} (D : Data P) (p : ℕ) : ℝ :=
  D.m * (#D.tops : ℝ) * D.a *
    (1 / (p : ℝ) ^ (2 * D.ceilLogM p) + (D.ceilLogM p : ℝ)^2 / (D.k * p)) +
  D.m * D.f * (1 / D.x^14 * D.jetCeil p + D.x^40)

noncomputable def splitExactIndexLoss {P} (D : Data P) (p : ℕ) : ℝ := by
  classical
  exact if p = D.N then ((D.ϱ : ℝ) + 1 + 1) * D.f * D.a / D.k
  else if p ∈ D.nonsplitPrimes then
    if D.IsServed p then D.splitExactMarkedIndex p else 0
  else 0

end Data


variable {P} {D : Data P} {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
  {Λ : Finset (FinPlace D.E)}

lemma Data.IsFullMark.markExponent_mass_le (hΛ : D.IsFullMark Λ)
    (hs : D.IsServed p) :
    2 * (∑ l ∈ Λ, D.markExponent l) ≤ D.a * #D.tops := by
  classical
  let ev := D.tops.filter (fun τ ↦ D.inducedPlace τ ∈ Λ)
  let od := D.tops.filter (fun τ ↦ star (D.inducedPlace τ) ∈ Λ)
  let e : D.Φ ≃ D.Φ := Equiv.mulLeft (D.placeOfInt (-p ^ D.o₀ p))
  have hmap : ev.map e.toEmbedding ⊆ od := by
    intro σ hσ
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_map.mp hσ
    have hτ' : τ ∈ D.tops ∧ D.inducedPlace τ ∈ Λ := by
      simpa only [ev, mem_filter] using hτ
    have ht := (D.placeOfInt_mul_mem_tops_iff hs.2.2.1 τ hτ'.1).2 (dvd_refl _)
    have hi := D.inducedPlace_neg_pow_mul_of_odd hs.1 hs.2.2.1 τ
    apply mem_filter.mpr
    change D.placeOfInt (-p ^ D.o₀ p) * τ ∈ D.tops ∧
      star (D.inducedPlace (D.placeOfInt (-p ^ D.o₀ p) * τ)) ∈ Λ
    exact ⟨ht, by simpa only [hi, star_star] using hτ'.2⟩
  have hcard : #ev ≤ #od := by simpa only [card_map] using card_le_card hmap
  have hd : Disjoint ev od := by
    apply disjoint_left.mpr
    intro τ hτ hτ'
    exact hΛ.1.star_notMem _ (mem_filter.mp hτ).2 (mem_filter.mp hτ').2
  have hu : ev ∪ od ⊆ D.tops := union_subset (filter_subset _ _) (filter_subset _ _)
  have hc := (card_union_of_disjoint hd).symm.trans_le (card_le_card hu)
  have htwo : 2 * #ev ≤ #D.tops := by omega
  have hsum : (∑ l ∈ Λ, D.markExponent l) = D.a * #ev := by
    simp only [Data.markExponent, ← Finset.mul_sum]
    rw [sum_card_fiberwise_eq_card_filter]
  rw [hsum, ← mul_left_comm]
  exact Nat.mul_le_mul_left _ htwo

set_option maxHeartbeats 12000000 in
lemma Data.IsFullMark.hasType_prod_markOperator_pow_exact (hΛ : D.IsFullMark Λ) (hs : D.IsServed p) :
    HasType ↑p integralColumns (D.jetCeil p)
      ((Λ.attach.toList.map hΛ.1.markOperator).prod ^ D.m)
      (D.splitExactMarkedIndex p * finrank ℂ D.Column) := by
  classical
  have hnat := hΛ.markExponent_mass_le hs
  have hmass : 2 * ((∑ l ∈ Λ, D.markExponent l : ℕ) : ℝ) ≤
      (D.a : ℝ) * #D.tops := by exact_mod_cast hnat
  have hcard : (#Λ : ℝ) ≤ D.f := by exact_mod_cast hΛ.1.card_le
  obtain ⟨_, _, h⟩ := hp.1.pos, D.hasLogUpper_of_le_of_nonneg hΛ.1.4.1.le, HasType.prod
    (List.replicate D.m Λ.attach.toList).flatten fun l _ ↦
      hΛ.1.hasType_markOperator_depth (D.jetCeil p) l.2
  simp [← sum_mul, ← mul_assoc, ← mul_sum, ← Nat.cast_sum, sum_attach, -List.map_subtype] at h
  refine ⟨h.1, h.2.imp fun _ ↦ .imp_left (le_trans' ?_)⟩
  simp only [← one_div]
  change (D.m : ℝ) *
    (2 * ((∑ l ∈ Λ, D.markExponent l : ℕ) : ℝ) *
      (1 / (p : ℝ) ^ (2 * D.ceilLogM p) + (D.ceilLogM p : ℝ)^2 / (D.k * p)) +
      (#Λ : ℝ) * (1 / D.x ^ 14) * D.jetCeil p +
      (#Λ : ℝ) * D.x^40) * finrank ℂ D.Column ≤
    D.splitExactMarkedIndex p * finrank ℂ D.Column
  unfold Data.splitExactMarkedIndex
  have hinner :
      2 * ((∑ l ∈ Λ, D.markExponent l : ℕ) : ℝ) *
        (1 / (p : ℝ) ^ (2 * D.ceilLogM p) + (D.ceilLogM p : ℝ)^2 / (D.k * p)) +
        (#Λ : ℝ) * (1 / D.x ^ 14) * D.jetCeil p + (#Λ : ℝ) * D.x^40 ≤
      ((D.a : ℝ) * #D.tops) *
        (1 / (p : ℝ) ^ (2 * D.ceilLogM p) + (D.ceilLogM p : ℝ)^2 / (D.k * p)) +
        (D.f : ℝ) * (1 / D.x^14 * D.jetCeil p + D.x^40) := by
    calc
      _ ≤ ((D.a : ℝ) * #D.tops) *
          (1 / (p : ℝ) ^ (2 * D.ceilLogM p) + (D.ceilLogM p : ℝ)^2 / (D.k * p)) +
          (D.f : ℝ) * (1 / D.x ^ 14) * D.jetCeil p + (D.f : ℝ) * D.x^40 := by
        gcongr <;> first | exact hmass | exact hcard | positivity
      _ = _ := by ring
  calc
    _ ≤ (D.m : ℝ) *
        (((D.a : ℝ) * #D.tops) *
          (1 / (p : ℝ) ^ (2 * D.ceilLogM p) + (D.ceilLogM p : ℝ)^2 / (D.k * p)) +
          (D.f : ℝ) * (1 / D.x^14 * D.jetCeil p + D.x^40)) *
        finrank ℂ D.Column :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    _ = _ := by ring

set_option maxHeartbeats 24000000 in
lemma Data.exists_indexDvd_Bmu_divisible_exactMass {β : ℤ}
    (hc : β < ite (p ∈ D.nonsplitPrimes) (D.gain p) 0 - D.splitGeometricGaugeLoss p + 1) :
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
    have := D.hasLogUpper_of_le_of_nonneg h.1.le
    by_cases hs : D.IsServed p
    · obtain ⟨Λ, hΛ⟩ := D.exists_isMarked h.1 hs
      simp only [Data.splitExactIndexLoss, hne, hn, hs, if_false, if_true]
      simp only [Data.splitGeometricGaugeLoss, hn, hs, if_true] at hc
      have hb : D.splitGeometricMarkedCost p - D.gain p ≤ -(β : ℝ) :=
        by linarith [le_max_right (0 : ℝ) (1 + D.splitGeometricMarkedCost p)]
      have hr := Data.splitGeometricMarkReserve_nonneg (D := D) (p := p)
      have ht : (0 : ℝ) ≤ D.m * ((D.f : ℝ) * D.deltaP p +
          D.splitGeometricMarkReserve p) :=
        mul_nonneg (Nat.cast_nonneg _) (add_nonneg (by positivity) hr)
      have hb' : D.splitGeometricJetSum p - D.gain p ≤ -(β : ℝ) := by
        unfold Data.splitGeometricMarkedCost at hb
        linarith only [hb, ht]
      peel (hΛ.hasType_prod_markOperator_pow_exact hs).2
      refine ⟨_, this, fun _ _ G Q _ e _ ↦ ?_⟩
      obtain ⟨_, ⟨u, U, rfl⟩, _, ⟨v, V, rfl⟩, rfl⟩ := mem_sup.1 e
      simpa using!
        add_mem (k (G.gaugeLe_geometric_marked Q U hΛ hs) hb)
          (k (G.gaugeLe_geometric_jetCeil Q V h) hb')
    · simp only [Data.splitGeometricGaugeLoss, hn, hs, if_true, if_false] at hc
      have hb : D.splitGeometricEmptyCost p - D.gain p ≤ -(β : ℝ) :=
        by linarith [le_max_right (0 : ℝ) (1 + D.splitGeometricEmptyCost p)]
      refine ⟨0, ?_, D.integralColumns, by simp, fun _ _ G Q φ c _ ↦ ?_⟩
      · simp [Data.splitExactIndexLoss, hne, hn, hs]
      · exact k (G.gaugeLe_geometric_empty Q c h) hb
  · by_cases hN : p = D.N
    · subst hN
      simp [Data.splitGeometricGaugeLoss, Data.allowedLoss, hn] at hc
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
    · simp only [Data.splitGeometricGaugeLoss, Data.allowedLoss, hn, hN, if_false] at hc
      have hn' : ¬D.IsSmallNonsplit p := by
        simpa [Data.nonsplitPrimes, Nat.lt_ceil, hp.1] using hn
      refine ⟨0, ?_, D.integralColumns, by simp, fun _ _ G Q φ c _ ↦ ?_⟩
      · simp [Data.splitExactIndexLoss, hn, hN]
      · exact k (rpow_zero _ ▸ G.gaugeLe_one Q c hN
          (by rintro rfl; apply hn'; exact ⟨D.lt_of_hasLogBound, by simp [chiK]⟩))
          (by norm_cast at *; lia)

namespace SharpCrystalline

open Data Finset Real Parameters

theorem exactMass_provider {P} (D : Data P) :
    JointLocalProvider D D.splitGeometricGaugeLoss D.splitExactIndexLoss where
  witness := by
    intro p hp hpad β hc
    exact D.exists_indexDvd_Bmu_divisible_exactMass hc
  index_zero_off_support := by
    intro p hp
    have hn : p ∉ D.nonsplitPrimes := by grind
    have hN : p ≠ D.N := by grind
    simp [Data.splitExactIndexLoss, hn, hN]

noncomputable def exactMassCap {P} (D : Data P) : ℝ :=
  ∑ p ∈ D.nonsplitPrimes ∪ {D.N}, D.splitExactIndexLoss p * log p

lemma exactMassCap_bound {P} (D : Data P) (U : Finset ℕ) :
    ∑ p ∈ U, D.splitExactIndexLoss p * log p ≤ exactMassCap D := by
  classical
  let S := D.nonsplitPrimes ∪ {D.N}
  have hnon (p : ℕ) : 0 ≤ D.splitExactIndexLoss p * log p := by
    apply mul_nonneg _ (log_natCast_nonneg p)
    have hk : (0 : ℝ) < D.k := by exact_mod_cast D.k_pos
    unfold Data.splitExactIndexLoss Data.splitExactMarkedIndex
    split_ifs <;> positivity
  calc
    _ ≤ (U ∪ S).sum (fun p ↦ D.splitExactIndexLoss p * log p) :=
      sum_le_sum_of_subset_of_nonneg subset_union_left (fun p _ _ ↦ hnon p)
    _ = exactMassCap D := by
      unfold exactMassCap
      exact (sum_subset subset_union_right (by
        intro p hp hps
        rw [(exactMass_provider D).index_zero_off_support p hps, zero_mul])).symm

set_option maxHeartbeats 12000000 in
theorem exactMass_star {P} (D : Data P) (E : Finset ℕ)
    (hE : ∀ p ∈ E, p.Prime) {AG : ℝ}
    (comparison : ∀ j : D.LiftIndex, JointComparisonAt j AG) :
    D.m * D.remainder ≤
      linkedTheoremCCost D
        (factRowCap D - E.sum (fun p ↦ 4*(D.f : ℝ)*
          ((_root_.loss D p : ℝ)-(certifiedLoss D p : ℝ))*log (p : ℝ))) AG +
      combinedLengthCost D (200*D.f*D.a*D.logB) (geometricGaugeCap D)
        (splitShortCost D) (splitLevelCost D) + 4*D.x^99 +
      10 * log (1+D.b^2) * exactMassCap D := by
  have hlog : 0 ≤ D.logB := (HasLogBound.pos D).le
  exact provider_explicit_star D E hE (exactMass_provider D)
    (geometricGauge_zero_off_support D) (by positivity)
    (chainNorm_linear_candidate D) comparison
    (geometricGaugeCap_bound D) (exactMassCap_bound D)
    (span_short_ramifiedColumns_split D) (heightPerRow_split_le D)
    (splitShortCost_nonneg D) (by unfold splitLevelCost; exact le_max_left _ _)

end SharpCrystalline
