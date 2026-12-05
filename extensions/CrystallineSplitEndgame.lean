import New.Selmer.CrystallineDirectCap

/-! Uncompiled replay of the exact archived global proof, with the short
   family supplied at independent length and index caps. -/
namespace SharpCrystalline
open Data Finset LinearMap Real Submodule LevelPlaces.LevelForm
variable {P} {D : Data P}
set_option maxHeartbeats 12000000 in
theorem joint_star_from_split_family {θ} {γ : ℕ → ℝ} {R A_G L K : ℝ}
    (fit : FitFamilyAtBudget D γ θ)
    (cap : ∀ T : Finset ℕ, (∀ l ∈ T, l.Prime) → T.sum γ ≤ R)
    (comparison : ∀ j : D.LiftIndex, JointComparisonAt j A_G)
    (hL : 0 ≤ L)
    (forms : ∃ n, ∃ y : Fin n → _, LinearIndependent ℂ y ∧
      (1 - 4 / D.b^2)*D.rowDim ≤ n ∧
      (∃ δ ≤ 5*D.rowDim*log (1+D.b^2)*K, D.IndexLe y δ) ∧
      ∀ σ, covolumeSq (D.Θ 1 ∘ y) σ ≤
        exp (n*(D.mainHeight-D.m*D.remainder+L))) :
    D.m * D.remainder ≤ jointTheoremCCost D R A_G +
      L + 4*D.x^99 + 10*log (1+D.b^2)*K := by
  obtain ⟨n,y,i,big,⟨δ,index,I⟩,short⟩ := forms
  have d0 : (0 : ℝ) < D.rowDim := mod_cast D.finrank_rows_ne_zero.pos
  set d := (D.rowDim : ℝ)
  set h := D.mainHeight - D.m * D.remainder + L with def_h
  have crude : -h ≤ D.b^2 * D.x^99 := by
    grw [def_h, ← abs_mainHeight_add_remainder_le, ← neg_le_abs, ← le_abs_self,
      ← hL]
    simp
  have both : d*(D.mainHeight-jointTheoremCCost D R A_G) ≤
      d*(D.mainHeight-D.m*D.remainder+L+4*D.x^99+
        10*log (1+D.b^2)*K) := calc
    _ ≤ d*h+(d-n)*(-h)+2*δ :=
      (joint_integral_forms_long i big I short fit cap comparison).trans_eq (by ring)
    _ ≤ d*h+4/D.b^2*d*(D.b^2*D.x^99)+2*(5*d*log (1+D.b^2)*K) := by
      grw [crude,index,show d-n ≤ 4/D.b^2*d by linarith]
      exact sub_nonneg.2 (mod_cast Fintype.card_fin n ▸ i.fintype_card_le_finrank : (n : ℝ) ≤ D.rowDim)
    _ = _ := by rw [def_h]; field [exp_ne_zero]
  linarith [le_of_mul_le_mul_left both d0]


end SharpCrystalline
