import New.Selmer.CrystallineSplitJetSummation

/-! Conditional finite jet assembly. The only mathematical hypothesis beyond
the original data is the explicit pointwise bound. The original polynomial
cutoff correction is retained, and the same mark and collision coefficients
are used. No new axiom or change to the original jet exponent. -/

noncomputable section

open Nat Finset Parameters Real

namespace Data

noncomputable def geometricJetError {P} (D : Data P) (p j : ℕ) : ℝ :=
  D.f * ((1 - chiK P.d p) / 2 *
    (if p = P.d then 4 * ((D.a : ℝ) / p / D.m) else 0) +
    (1 / (p - 1) - nonsplitWeight P.d p) * (3 * D.a / D.x + D.x^60) +
    (D.n (j + 1) : ℝ)^3 * (p.log (boxes D.κ (D.n (j + 1))) + 1))

set_option maxHeartbeats 12000000 in
lemma le_jetExponent_geometric_of_pointwise {P} {D : Data P} {p j : ℕ}
    [q : Fact p.Prime] (hj : j < D.m) (H : D.IsSmallNonsplit p)
    (ev : Finset D.Φ)
    (hpoint : ∀ σ, D.refinedJetPointwiseBound p j ev σ
      (D.a / p / D.m) (3 * D.a / D.x + D.x^60)) :
    D.gain p / D.m - (1 - chiK P.d p) / 2 * D.collisionSum p ev +
      (1 - chiK P.d p) / 2 * #(D.tops ∩ ev) * (D.a / D.x₁) -
      D.geometricJetError p j ≤ D.jetExponent p j ev := by
  classical
  rw [gain, mul_div_cancel_left₀ _ (mod_cast by lia), jetExponent]
  unfold geometricJetError
  have z : (boxes D.κ (D.n (j + 1)) : ℝ) =
      #D.tops * D.a + ∑ σ, (D.lowBoxes j σ : ℝ) := by
    simp [lowBoxes, sum_ite, filter_ne', (by grind [n] : 1 < D.n (j + 1))]
    simp [κ]
  have hsum := Fintype.sum_mono fun σ ↦
    refinedJet_hasSum_le_of_pointwise H ev σ (D.a / p / D.m)
      (3 * D.a / D.x + D.x^60) (hpoint σ)
  have hf : Fintype.card D.Φ = D.f := rfl
  -- Abstract the exact box count simultaneously in the identity, supplier
  -- and goal. In particular ring_nf must not reorder products under
  -- the finite box sum differently in the three expressions.
  generalize hN : boxes D.κ (D.n (j + 1)) = N at z hsum ⊢
  clear hN
  obtain ⟨hd, h⟩ | ⟨hd, h | h⟩ := chiK_cases P.d p
  all_goals try exact (H.2 h).elim
  case inl =>
    have hzero : chiK P.d 0 = 0 := by simpa [hd] using h
    simp only [h] at hsum ⊢
    simp +contextual [sum_filter, ← mul_sum, IsCollision, collisionSum, hd,
      forcedPart, κ, @sum_comm ℕ, localAsk, ← sum_mul, -mem_inter,
      refinedJetAskTerm, refinedJetCollisionTerm, hf] at hsum ⊢
    simp only [hzero, Int.cast_zero, sub_zero, mul_zero, zero_mul] at ⊢
    have hz := congrArg (fun t : ℝ => t * (1 / ((p : ℝ) - 1) - nonsplitWeight P.d p)) z
    simp only [hd] at hz
    ring_nf at hsum hz ⊢
    linarith only [hsum, hz]
  all_goals
    simp only [h] at hsum ⊢
    simp +contextual [sum_filter, ← mul_sum, IsCollision, collisionSum, hd,
      forcedPart, κ, @sum_comm ℕ, localAsk, ← sum_mul, -mem_inter,
      refinedJetAskTerm, refinedJetCollisionTerm, hf] at hsum ⊢
    try simp only [h, Int.cast_neg, Int.cast_one] at hsum ⊢
    have hz := congrArg (fun t : ℝ => t * (1 / ((p : ℝ) - 1) - nonsplitWeight P.d p)) z
    ring_nf at hsum hz ⊢
    linarith only [hsum, hz]

end Data
