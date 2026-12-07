import New.Selmer.CrystallineSplitLevelFeedback
import New.Selmer.CrystallineSplitBudgetDecoupling
import New.Curve.LiveSum

/-! Distinguish the actual long-order mass on the tops from nominal
weight mass on the thick places. The latter is not a substitute for
the former. The short-arc lemma records the algebraic obstruction
used by the combinatorial upper bound. -/
namespace SharpCrystalline
open Classical Data Finset Real Parameters

lemma thick_short_arc_conflict {P} (D : Data P)
    (σ τ ρ : D.Φ) (hσ : σ ∈ D.thick) (hτ : τ ∈ D.thick)
    (hρ : ρ ∈ D.thick) {i j : ℕ} (hi : 0 < i)
    (hij : i < j) (hj : j ≤ 324 * D.s)
    (z : (ZMod (2 ^ (D.s + 1)))ˣ)
    (h1 : P.placeClass P.two_pow_dvd_N₁ (τ / σ) = z ^ i)
    (h2 : P.placeClass P.two_pow_dvd_N₁ (ρ / σ) = z ^ j) :
    z ^ i = 1 := by
  have he : (P.placeClass P.two_pow_dvd_N₁ (τ / σ)) ^ j =
      (P.placeClass P.two_pow_dvd_N₁ (ρ / σ)) ^ i := by
    rw [h1, h2, ← pow_mul, ← pow_mul, Nat.mul_comm i j]
  exact h1.symm.trans (D.three_term i j hi hij hj σ hσ τ hτ ρ hρ he)

lemma total_height_one_columns {P} (D : Data P) :
    (∑ τ : D.Φ, D.κ τ 1) = #D.tops * D.a := by
  calc
    _ = ∑ τ ∈ D.tops, D.a := by simp [Data.κ, Finset.sum_filter]
    _ = _ := by simp

lemma nominal_weight_mass {P} (D : Data P) :
    (∑ τ : D.Φ, D.nominalWeight τ) =
      (#D.thick : ℝ) * (D.a / D.x) +
        ((#((Finset.univ : Finset D.Φ) \ D.thick) : ℕ) : ℝ) * (D.a / D.x₁) := by
  classical
  simp [Data.nominalWeight, div_ite, sum_ite, filter_not]

/-- A lower bound on the actual level-height excess, not on primeError.
The three scalar inequalities are explicit hypotheses; in the intended
asymptotic regime they follow from Stirling and the source scales. -/
lemma exact_level_residual_floor {P} (D : Data P)
    (hS : 0 ≤ stirlingResidual D)
    (hG : 19 * D.logB ≤ levelLogG D)
    (hW : √D.logB ≤ D.logB) :
    (#D.tops : ℝ) * ((D.a : ℝ) * ((51 / 2 : ℝ) * D.logB)) ≤
      D.heightPerRow - D.mainHeight + D.m * D.remainder := by
  have hb : (51 / 2 : ℝ) * D.logB ≤
      levelLogG D + 15 / 2 * D.logB - levelLogOffset D := by
    linarith [(levelLogOffset_mem D).2]
  have hba := mul_le_mul_of_nonneg_left hb (show 0 ≤ (D.a : ℝ) by positivity)
  have hm := mul_nonneg (Nat.cast_nonneg D.m) hS
  rw [exact_level_feedback]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  linarith

end SharpCrystalline
