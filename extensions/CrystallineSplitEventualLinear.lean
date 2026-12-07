import New.Selmer.CrystallineSplitNormalizedBudget

/-! Separate the eventual data-construction and uniform cost obligations
from the verified finite and weak-window consumer. No additional axioms. -/
namespace SharpCrystalline
open Data Finset Real Filter Set Parameters NumberField

theorem full_exact_eventual_linear {P : Parameters} {C : ℝ} {B : ℝ → ℝ}
    (hbudget : ∀ᶠ x : ℝ in atTop, ∀ D : Data P, D.x = x →
      synthesisGlobalCost D ∅ ≤ C * D.f * D.a * D.logB)
    (hdata : ∀ᶠ x : ℝ in atTop, ∃ D : Data P,
      D.x = x ∧ 0 < D.logX ∧ 0 < (#D.thick:ℝ) ∧
      (towerDeg D.s : ℝ) / #D.thick ≤ exp (1e6*D.logX) ∧
      (1e6*D.logX)^2 ≤ D.logX₁ ∧
      C * D.f * D.logB / D.m / #D.thick ≤ B x) :
    ∀ᶠ x : ℝ in atTop, primeError P.d P.N₀ x ≤ B x + exp (-(1e6*log x)) := by
  filter_upwards [hbudget, hdata, full_exact_weak_window (P := P)] with x hb hd hw
  obtain ⟨D, hx, hlog, hT, hM, hX, hB⟩ := hd
  obtain ⟨D', hx', hL, hm, hs, hcard, hwin, hr⟩ := hw D hx hlog hT hM hX
  have hT' : 0 < (#D'.thick:ℝ) := by simpa only [hcard] using hT
  have hm' : 0 < (D'.m:ℝ) := HasLogBound.pos D'
  have ha' : 0 < (D'.a:ℝ) := HasLogBound.pos D'
  have hf : D'.f = D.f := by
    calc
      D'.f = towerDeg D'.s * P.N₀.totient := P.card_infinitePlace_E D'.s
      _ = towerDeg D.s * P.N₀.totient := by rw [hs]
      _ = D.f := (P.card_infinitePlace_E D.s).symm
  have hlog_eq : log x = D.logX := by rw [← hx]; exact log_exp _
  have hc := (fullExactGlobalCost_le_empty D').trans (hb D' hx')
  calc
    _ ≤ fullExactGlobalCost D' / D'.m / D'.a / #D'.thick + exp (-(1e6*D.logX)) := hr
    _ ≤ (C * D'.f * D'.a * D'.logB) / D'.m / D'.a / #D'.thick + exp (-(1e6*D.logX)) :=
      add_le_add_left
        (div_le_div_of_nonneg_right
          (div_le_div_of_nonneg_right
            (div_le_div_of_nonneg_right hc hm'.le) ha'.le) hT'.le) _
    _ = C * D'.f * D'.logB / D'.m / #D'.thick + exp (-(1e6*D.logX)) := by
      field_simp [ne_of_gt hm', ne_of_gt ha', ne_of_gt hT'] <;> ring
    _ = C * D.f * D.logB / D.m / #D.thick + exp (-(1e6*D.logX)) := by
      rw [hf, hL, hm, hcard]
    _ ≤ B x + exp (-(1e6*log x)) := by
      rw [hlog_eq]
      exact add_le_add_left hB _

end SharpCrystalline
