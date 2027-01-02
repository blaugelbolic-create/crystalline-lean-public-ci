import New.Selmer.CrystallineSplitLinear
import New.Columns.CrystallineSplitLocal

/-! Candidate depth-sensitive replay of the split local witness. The gauge
threshold and the common integral submodules are unchanged. This module has
not yet been checked by Lean. -/

noncomputable section

open Classical Polynomial Finset Gf Kernel Module Parameters Real Submodule

namespace Data

noncomputable def splitDepthMarkedIndex {P} (D : Data P) (p : ℕ) : ℝ :=
  2 * D.m * D.f * D.a *
    (1 / (p : ℝ) ^ (2 * D.ceilLogM p) + (D.ceilLogM p : ℝ)^2 / (D.k * p)) +
  D.m * D.f * (1 / D.x^14 * D.jetCeil p + D.x^40)

noncomputable def splitDepthIndexLoss {P} (D : Data P) (p : ℕ) : ℝ := by
  classical
  exact if p = D.N then ((D.ϱ : ℝ) + 1 + 1) * D.f * D.a / D.k
  else if p ∈ D.nonsplitPrimes then
    if D.IsServed p then D.splitDepthMarkedIndex p else 0
  else 0

end Data

variable {P} {D : Data P} {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
  {Λ} (hΛ : D.IsMarked Λ)

set_option maxHeartbeats 12000000 in
lemma Data.IsMarked.hasType_prod_markOperator_pow_depth :
    HasType ↑p integralColumns (D.jetCeil p)
      ((Λ.attach.toList.map hΛ.markOperator).prod ^ D.m)
      (D.splitDepthMarkedIndex p * finrank ℂ D.Column) := by
  classical
  have hnat : ∑ l ∈ Λ, D.markExponent l ≤ D.a * D.f := by
    simp only [Data.markExponent, ← Finset.mul_sum]
    gcongr
    rw [sum_card_fiberwise_eq_card_filter]
    exact (card_filter_le _ _).trans (card_le_univ _)
  have hmass : ((∑ l ∈ Λ, D.markExponent l : ℕ) : ℝ) ≤ (D.a : ℝ) * D.f := by
    exact_mod_cast hnat
  have hcard : (#Λ : ℝ) ≤ D.f := by exact_mod_cast hΛ.card_le
  obtain ⟨_, _, h⟩ := hp.1.pos, D.hasLogUpper_of_le_of_nonneg hΛ.4.1.le, HasType.prod
    (List.replicate D.m Λ.attach.toList).flatten fun l _ ↦
      hΛ.hasType_markOperator_depth (D.jetCeil p) l.2
  simp [← sum_mul, ← mul_assoc, ← mul_sum, ← Nat.cast_sum, sum_attach, -List.map_subtype] at h
  refine ⟨h.1, h.2.imp fun _ ↦ .imp_left (le_trans' ?_)⟩
  simp only [← one_div]
  change (D.m : ℝ) *
    (2 * ((∑ l ∈ Λ, D.markExponent l : ℕ) : ℝ) *
      (1 / (p : ℝ) ^ (2 * D.ceilLogM p) + (D.ceilLogM p : ℝ)^2 / (D.k * p)) +
      (#Λ : ℝ) * (1 / D.x ^ 14) * D.jetCeil p +
      (#Λ : ℝ) * D.x^40) * finrank ℂ D.Column ≤
    D.splitDepthMarkedIndex p * finrank ℂ D.Column
  unfold Data.splitDepthMarkedIndex
  have hinner :
      2 * ((∑ l ∈ Λ, D.markExponent l : ℕ) : ℝ) *
        (1 / (p : ℝ) ^ (2 * D.ceilLogM p) + (D.ceilLogM p : ℝ)^2 / (D.k * p)) +
        (#Λ : ℝ) * (1 / D.x ^ 14) * D.jetCeil p + (#Λ : ℝ) * D.x^40 ≤
      2 * ((D.a : ℝ) * D.f) *
        (1 / (p : ℝ) ^ (2 * D.ceilLogM p) + (D.ceilLogM p : ℝ)^2 / (D.k * p)) +
        (D.f : ℝ) * (1 / D.x^14 * D.jetCeil p + D.x^40) := by
    calc
      _ ≤ 2 * ((D.a : ℝ) * D.f) *
          (1 / (p : ℝ) ^ (2 * D.ceilLogM p) + (D.ceilLogM p : ℝ)^2 / (D.k * p)) +
          (D.f : ℝ) * (1 / D.x ^ 14) * D.jetCeil p + (D.f : ℝ) * D.x^40 := by
        gcongr <;> first | exact hmass | exact hcard | positivity
      _ = _ := by ring
  calc
    _ ≤ (D.m : ℝ) *
        (2 * ((D.a : ℝ) * D.f) *
          (1 / (p : ℝ) ^ (2 * D.ceilLogM p) + (D.ceilLogM p : ℝ)^2 / (D.k * p)) +
          (D.f : ℝ) * (1 / D.x^14 * D.jetCeil p + D.x^40)) *
        finrank ℂ D.Column :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    _ = _ := by ring

set_option maxHeartbeats 12000000 in
lemma Data.exists_indexDvd_Bmu_divisible_depth {β : ℤ}
    (hc : β < ite (p ∈ D.nonsplitPrimes) (D.gain p) 0 - D.allowedLoss p + 1) :
    ∃ l : ℕ, l ≤ D.splitDepthIndexLoss p * finrank ℂ D.Column ∧ ∃ S,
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
      simp only [Data.splitDepthIndexLoss, hne, hn, hs, if_false, if_true]
      peel hΛ.hasType_prod_markOperator_pow_depth.2
      refine ⟨_, this, fun _ _ G Q _ e _ ↦ ?_⟩
      obtain ⟨_, ⟨u, U, rfl⟩, _, ⟨v, V, rfl⟩, rfl⟩ := mem_sup.1 e
      simpa using!
        add_mem (k (G.gaugeLe_Bmu_of_isMarked Q U hΛ)) (k (G.gaugeLe_pow_jetCeil_smul Q V h))
    · have hcollision := D.mul_collisionSum_le_loss h hs
      refine ⟨0, ?_, D.integralColumns, by simp, fun _ _ G Q φ c _ ↦ ?_⟩
      · simp [Data.splitDepthIndexLoss, hne, hn, hs]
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
      simpa [Data.splitDepthIndexLoss, hn] using heB
    · simp only [Data.allowedLoss, hn, hN, if_false] at hc
      have hn' : ¬D.IsSmallNonsplit p := by
        simpa [Data.nonsplitPrimes, Nat.lt_ceil, hp.1] using hn
      refine ⟨0, ?_, D.integralColumns, by simp, fun _ _ G Q φ c _ ↦ ?_⟩
      · simp [Data.splitDepthIndexLoss, hn, hN]
      · exact k (rpow_zero _ ▸ G.gaugeLe_one Q c hN
          (by rintro rfl; apply hn'; exact ⟨D.lt_of_hasLogBound, by simp [chiK]⟩))
          (by norm_cast at *; lia)
