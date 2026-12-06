import New.Selmer.CrystallineSplitGeometricLocal

/-! Common-witness adapter: the exact same marked power, jetCeil enlargement,
Fourier preimage and full integral lattice as the verified depth witness.
Only the gauge threshold changes. max 0 is an explicit harmless clipping
of the gauge cost used for arbitrary finite-support cap monotonicity. -/

noncomputable section

open Classical Polynomial Finset Gf Kernel Module Parameters Real Submodule

namespace Data

noncomputable def splitGeometricGaugeLoss {P} (D : Data P) (p : ℕ) : ℝ := by
  classical
  exact if p ∈ D.nonsplitPrimes then
    max 0 (1 + (if D.IsServed p then D.splitGeometricMarkedCost p
      else D.splitGeometricEmptyCost p))
  else D.allowedLoss p

end Data

variable {P} {D : Data P} {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
  {Λ : Finset (FinPlace D.E)} {ϑ : D.Twist} {Ψ}
  (G : Data.IsGoodDatum ϑ Ψ) (Q : p.Coprime ϑ.levelNorm)
  {v} (V : v ∈ Data.integralColumns)

include G Q V

lemma Data.IsGoodDatum.gaugeLe_geometric_marked
    (hΛ : D.IsFullMark Λ) (hs : D.IsServed p) :
    GaugeLe 1 (p ^ (D.splitGeometricMarkedCost p - D.gain p))
      (Bμ ϑ Ψ (((Λ.attach.toList.map hΛ.markOperator).prod ^ D.m) v)) := fun g ↦ by
  grw [G.gaugeLe_markOperator_pow Q hΛ.1 V g,
    Data.splitGeometric_marked_exponent hΛ hs] <;> simp [hp.1.one_le, hp.1.one_lt]

lemma Data.IsGoodDatum.gaugeLe_geometric_empty (H : D.IsSmallNonsplit p) :
    GaugeLe 1 (p ^ (D.splitGeometricEmptyCost p - D.gain p))
      (Bμ ϑ Ψ v) := fun g ↦ by
  have he := G.gaugeLe_markOperator_pow Q (Λ := ∅) (by grind [IsMarked]) V g
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.1.one_le
  have hb : (p : ℝ) ^ (∑ j ∈ range D.m,
      ((#(∅ : Finset (FinPlace D.E)) : ℝ) * D.deltaP p +
        D.liftLoss (∅ : Finset (FinPlace D.E)) j)) ≤
      (p : ℝ) ^ (D.splitGeometricEmptyCost p - D.gain p) :=
    rpow_le_rpow_of_exponent_le hp1 (Data.splitGeometric_empty_exponent H)
  -- Fix the intermediate exponent before simplifying the empty operator.
  -- Simplification must not change the expression on which the verified
  -- exponent inequality is applied.
  refine le_trans ?_ hb
  simpa [liftLoss] using he

lemma Data.IsGoodDatum.gaugeLe_geometric_jetCeil (H : D.IsSmallNonsplit p) :
    GaugeLe 1 (p ^ (D.splitGeometricJetSum p - D.gain p))
      (Bμ ϑ Ψ ((p : ℂ) ^ D.jetCeil p • v)) := fun g ↦ by
  erw [map_smul, weylGauge_smul]
  have he := G.gaugeLe_geometric_empty Q V H g
  unfold Data.splitGeometricEmptyCost at he
  have hc : D.m * D.collisionSum p ∅ ≤ (D.jetCeil p : ℝ) := by
    unfold Data.jetCeil
    exact (mul_le_mul_of_nonneg_left
      (D.collisionSum_le (S := ∅) (o := 1) (·.1.1)) (Nat.cast_nonneg _)).trans
      (by simpa using Nat.le_ceil (D.m * (2 * D.f * D.a / p) : ℝ))
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.1.pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.1.one_le
  calc
    _ ≤ (p : ℝ) ^ (-(D.jetCeil p : ℝ)) *
          (p : ℝ) ^ (D.splitGeometricJetSum p + D.m * D.collisionSum p ∅ - D.gain p) := by
      first
      | simpa [norm_p_eq_inv, rpow_neg, NeZero.ne] using
          (mul_le_mul_of_nonneg_left he (norm_nonneg (ιₚ ((p : ℂ) ^ D.jetCeil p))))
      | grw [he]
        simp [norm_p_eq_inv, rpow_neg, NeZero.ne]
    _ = (p : ℝ) ^ (-(D.jetCeil p : ℝ) +
          (D.splitGeometricJetSum p + D.m * D.collisionSum p ∅ - D.gain p)) :=
      (rpow_add hp0 _ _).symm
    _ ≤ _ := rpow_le_rpow_of_exponent_le hp1 (by linarith only [hc])

omit G Q V

set_option maxHeartbeats 24000000 in
lemma Data.exists_indexDvd_Bmu_divisible_geometric {β : ℤ}
    (hc : β < ite (p ∈ D.nonsplitPrimes) (D.gain p) 0 - D.splitGeometricGaugeLoss p + 1) :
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
    have := D.hasLogUpper_of_le_of_nonneg h.1.le
    by_cases hs : D.IsServed p
    · obtain ⟨Λ, hΛ⟩ := D.exists_isMarked h.1 hs
      simp only [Data.splitDepthIndexLoss, hne, hn, hs, if_false, if_true]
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
      peel hΛ.hasType_prod_markOperator_pow_depth.2
      refine ⟨_, this, fun _ _ G Q _ e _ ↦ ?_⟩
      obtain ⟨_, ⟨u, U, rfl⟩, _, ⟨v, V, rfl⟩, rfl⟩ := mem_sup.1 e
      simpa using!
        add_mem (k (G.gaugeLe_geometric_marked Q U hΛ hs) hb)
          (k (G.gaugeLe_geometric_jetCeil Q V h) hb')
    · simp only [Data.splitGeometricGaugeLoss, hn, hs, if_true, if_false] at hc
      have hb : D.splitGeometricEmptyCost p - D.gain p ≤ -(β : ℝ) :=
        by linarith [le_max_right (0 : ℝ) (1 + D.splitGeometricEmptyCost p)]
      refine ⟨0, ?_, D.integralColumns, by simp, fun _ _ G Q φ c _ ↦ ?_⟩
      · simp [Data.splitDepthIndexLoss, hne, hn, hs]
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
      simpa [Data.splitDepthIndexLoss, hn] using heB
    · simp only [Data.splitGeometricGaugeLoss, Data.allowedLoss, hn, hN, if_false] at hc
      have hn' : ¬D.IsSmallNonsplit p := by
        simpa [Data.nonsplitPrimes, Nat.lt_ceil, hp.1] using hn
      refine ⟨0, ?_, D.integralColumns, by simp, fun _ _ G Q φ c _ ↦ ?_⟩
      · simp [Data.splitDepthIndexLoss, hn, hN]
      · exact k (rpow_zero _ ▸ G.gaugeLe_one Q c hN
          (by rintro rfl; apply hn'; exact ⟨D.lt_of_hasLogBound, by simp [chiK]⟩))
          (by norm_cast at *; lia)
