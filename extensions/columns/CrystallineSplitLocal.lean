import New.Columns.LocalStatement

/-! Uncompiled source replay. The gauge threshold and the integral submodule
    are exactly those of LocalStatement. Only the index allowance changes.
    We majorize on all small nonsplit primes, including unserved ones. The
    actual witness at an unserved prime still has index exponent zero. -/
open Polynomial Finset Gf Kernel Module Parameters Real Submodule

namespace Data

noncomputable def splitMarkedIndex {P} (D : Data P) (p : ℕ) : ℝ :=
  (D.m : ℝ) * (128 * ((D.a : ℝ) * D.f) * (D.logB / (D.m * p)) +
    D.f * (1 / D.x^14 * D.jetCeil p + D.x^40))

noncomputable def splitIndexLoss {P} (D : Data P) (p : ℕ) : ℝ :=
  if p ∈ D.nonsplitPrimes then D.splitMarkedIndex p
  else if p = D.N then 4 * (D.m : ℝ) * D.f * D.b else 0

end Data

variable {P} {D : Data P} {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
  {Λ} (hΛ : D.IsMarked Λ)

set_option maxHeartbeats 12000000 in
lemma Data.IsMarked.hasType_prod_markOperator_pow_split :
    HasType ↑p integralColumns (D.jetCeil p)
      ((Λ.attach.toList.map hΛ.markOperator).prod ^ D.m)
      (D.splitMarkedIndex p * finrank ℂ D.Column) := by
  have hnat : ∑ l ∈ Λ, D.markExponent l ≤ D.a * D.f := by
    simp only [Data.markExponent, ← Finset.mul_sum]
    gcongr
    rw [sum_card_fiberwise_eq_card_filter]
    exact (card_filter_le _ _).trans (card_le_univ _)
  have hmass : ((∑ l ∈ Λ, D.markExponent l : ℕ) : ℝ) ≤ (D.a : ℝ) * D.f := by
    exact_mod_cast hnat
  have hcard : (#Λ : ℝ) ≤ D.f := by exact_mod_cast hΛ.card_le
  have hlog : 0 ≤ D.logB := (HasLogBound.pos D).le
  obtain ⟨_, _, h⟩ := hp.1.pos, D.hasLogUpper_of_le_of_nonneg hΛ.4.1.le, HasType.prod
    (List.replicate D.m Λ.attach.toList).flatten fun l _ ↦ hΛ.hasType_markOperator (D.jetCeil p) l.2
  simp [← sum_mul, ← mul_assoc, ← mul_sum, ← Nat.cast_sum, sum_attach, -List.map_subtype] at h
  refine ⟨h.1, h.2.imp fun _ ↦ .imp_left (le_trans' ?_)⟩
  -- The simplifier above already gives the cast of the natural mark sum.
  -- Keep that expression opaque, instead of expanding markExponent again.
  change (D.m : ℝ) *
    (128 * ((∑ l ∈ Λ, D.markExponent l : ℕ) : ℝ) * (D.logB / (D.m * p)) +
      (#Λ : ℝ) * (D.x ^ 14)⁻¹ * D.jetCeil p +
      (#Λ : ℝ) * D.x^40) * finrank ℂ D.Column ≤
    D.splitMarkedIndex p * finrank ℂ D.Column
  unfold Data.splitMarkedIndex
  have hinner :
      128 * ((∑ l ∈ Λ, D.markExponent l : ℕ) : ℝ) * (D.logB / (D.m * p)) +
      (#Λ : ℝ) * (D.x ^ 14)⁻¹ * D.jetCeil p + (#Λ : ℝ) * D.x^40 ≤
      128 * ((D.a : ℝ) * D.f) * (D.logB / (D.m * p)) +
      (D.f : ℝ) * (1 / D.x^14 * D.jetCeil p + D.x^40) := by
    calc
      _ ≤ 128 * ((D.a : ℝ) * D.f) * (D.logB / (D.m * p)) +
          (D.f : ℝ) * (D.x ^ 14)⁻¹ * D.jetCeil p + (D.f : ℝ) * D.x^40 := by
        gcongr <;> first | exact hmass | exact hcard | positivity
      _ = _ := by ring
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg _)) (Nat.cast_nonneg _)


set_option maxHeartbeats 12000000 in
lemma Data.exists_indexDvd_Bmu_divisible_split {β : ℤ}
    (hc : β < ite (p ∈ D.nonsplitPrimes) (D.gain p) 0 - D.allowedLoss p + 1) :
    ∃ l : ℕ, l ≤ D.splitIndexLoss p * finrank ℂ D.Column ∧ ∃ S,
      IndexDvd integralColumns S (p ^ l) ∧ ∀ ϑ Ψ, IsGoodDatum ϑ Ψ →
        p.Coprime ϑ.levelNorm → ∀ φ ∈ S, φ ∈ D.ramifiedColumns →
        (p : ℂ) ^ (-β) • Bμ ϑ Ψ φ ∈ integralFormsAt ⊤ 1 := by
  have hlog : 0 ≤ D.logB := (HasLogBound.pos D).le
  have k {ϑ Ψ φ} {c : ℝ} (h : GaugeLe 1 (p ^ c) (D.Bμ ϑ Ψ φ)) (e : c ≤ -β := by linarith) :
      (p : ℂ) ^ (-β) • Bμ ϑ Ψ φ ∈ integralFormsAt ⊤ 1 := ⟨⟨⟩, fun g ↦ by
    erw [weylGauge_smul]; grw [h g, e] <;> simp [norm_p_eq_inv, rpow_neg, NeZero.one_le, NeZero.ne]⟩
  unfold allowedLoss Data.splitIndexLoss at *
  split_ifs at * with h hN <;> simp [Nat.lt_ceil, hp.1] at h; swap
  · subst hN; have : 1 ≤ D.m * D.f * D.b := D.le_of_hasLogBound
    peel D.exists_indexDvd_fourierOp_pow
    exact ⟨_, this.comap _ le_rfl fun _ _ ↦ mem_comap.2, fun _ _ G _ _ c r ↦
      k (D.gaugeLe_Bmu_at_N _ G r c)⟩
  have := D.hasLogUpper_of_le_of_nonneg h.1.le; have :=
    D.le_of_hasLogBound (F := 1).trans (D.le_loss p)
  obtain ⟨Λ, hΛ⟩ | s := (em _).imp (D.exists_isMarked h.1) (mul_collisionSum_le_loss h)
  · peel hΛ.hasType_prod_markOperator_pow_split.2; refine ⟨_, this, fun _ _ G Q _ e _ ↦ ?_⟩
    obtain ⟨_, ⟨u, U, rfl⟩, _, ⟨v, V, rfl⟩, rfl⟩ := mem_sup.1 e
    simpa using!
      add_mem (k (G.gaugeLe_Bmu_of_isMarked Q U hΛ)) (k (G.gaugeLe_pow_jetCeil_smul Q V h))
  all_goals use 0, mod_cast by (simp [Data.splitMarkedIndex] <;> positivity), D.integralColumns, by simp,
    fun _ _ G Q φ c _ ↦ ?_
  exact k (G.gaugeLe_collisionSum Q c h)
  exact k (rpow_zero _ ▸ G.gaugeLe_one Q c hN
    (by rintro rfl; simpa [chiK] using h D.lt_of_hasLogBound)) (by norm_cast at *; lia)
