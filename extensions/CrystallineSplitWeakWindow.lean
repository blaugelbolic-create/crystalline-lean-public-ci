import New.Selmer.CrystallineSplitSynthesis
import New.Endgame.OneSidedCriterion

/-! The polar-window consumer requires only a nonempty thick set and
its actual multiplier bounded by exp(10^6 log x), not the stronger
density certificate used in the original exists_data. The new
existence of data at a polylogarithmic log b is deliberately not
an assumption hidden in this theorem. -/

namespace SharpCrystalline

open Data Finset Real Filter Set Parameters

theorem weak_density_window {P : Parameters} :
    ∀ᶠ x : ℝ in atTop, ∀ D : Data P, D.x = x →
    0 < D.logX → 0 < (#D.thick:ℝ) →
    (towerDeg D.s : ℝ) / #D.thick ≤ exp (1e6*D.logX) →
    (1e6*D.logX)^2 ≤ D.logX₁ →
    ∃ D' : Data P,
      D'.x = x ∧ D'.logB = D.logB ∧ D'.m = D.m ∧ D'.s = D.s ∧
      #D'.thick = #D.thick ∧
      D'.logX₁ ∈ Icc (1e6*D.logX) ((1e6*D.logX)^2) ∧
      ∀ E : Finset ℕ, (∀ p ∈ E, p.Prime) →
      primeError P.d P.N₀ x ≤
        synthesisGlobalCost D' E / D'.m / D'.a / #D'.thick +
          exp (-(1e6*D.logX)) := by
  filter_upwards [tendsto_log_atTop.const_mul_atTop (r := 1e6) (by bound)
    ((isPolar_primeError PrimeSevenModEight.mod_eight (P.coprime_N₁_d
      0).coprime_mul_right).exists_window_sub_mul_le
      (isPolar_primeError PrimeSevenModEight.mod_eight P.d.coprime_one_left))] with x W
  intro D hx hy hT hM hX
  subst x
  try simp only [log_exp, Set.mem_preimage, ← exp_mul] at W
  obtain ⟨u, ⟨a,b⟩, hw⟩ := W (towerDeg D.s / #D.thick)
    ⟨by positivity, hM⟩
  have hu : u ≤ D.logX₁ := b.trans hX
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity : 0 < 1e6*D.logX) a
  let D' : Data P := { D with
    logX₁ := u
    scale := by
      refine ⟨D.scale.1, D.scale.2.1, a, ?_, ?_⟩
      · nlinarith [D.scale.2.2.2.1, hu]
      · have hlog := Real.log_le_log hu0 hu
        linarith [D.scale.2.2.2.2]
  }
  refine ⟨D', rfl, rfl, rfl, rfl, rfl, ⟨a,b⟩, ?_⟩
  intro E hE
  exact synthesis_window D' E hE hT (by simpa [D'] using hw)

end SharpCrystalline
