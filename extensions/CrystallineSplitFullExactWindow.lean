import New.Selmer.CrystallineSplitFullSupport
import New.Selmer.CrystallineSplitExactEnvelope
import New.Selmer.CrystallineSplitWeakWindow

/-! Common finite budget: complete arithmetic support and the exact joint
gauge/index witness, then the weak polar window. No asymptotic data existence
or uniform evaluation is asserted here. -/
namespace SharpCrystalline
open Data Finset Real Filter Set Parameters

noncomputable def fullExactGlobalCost {P} (D : Data P) : ℝ :=
  linkedTheoremCCost D (fullCertifiedRowCap D)
    (D.comparisonGlueBudget + D.comparisonLineBudget) +
  200*D.f*D.a*D.logB + splitShortCost D + splitLevelCost D +
  5*D.x^99 + exactEnvelopePairCap D

lemma fullExactGlobalCost_eq {P} (D : Data P) :
    exactEnvelopeGlobalCost D (fullLossPrimes D) = fullExactGlobalCost D := by
  unfold exactEnvelopeGlobalCost fullExactGlobalCost
  rw [full_row_cap_identity]

theorem full_exact_star {P} (D : Data P) :
    D.m * D.remainder ≤ fullExactGlobalCost D := by
  rw [← fullExactGlobalCost_eq]
  exact exactEnvelope_star D (fullLossPrimes D) (fullLossPrimes_prime D)

lemma fullExactGlobalCost_le_synthesis {P} (D : Data P) :
    fullExactGlobalCost D ≤ synthesisGlobalCost D (fullLossPrimes D) := by
  rw [← fullExactGlobalCost_eq]
  exact exactEnvelopeGlobalCost_le_synthesis D (fullLossPrimes D)

theorem full_exact_weak_window {P : Parameters} :
    ∀ᶠ x : ℝ in atTop, ∀ D : Data P, D.x = x →
    0 < D.logX → 0 < (#D.thick:ℝ) →
    (towerDeg D.s : ℝ) / #D.thick ≤ exp (1e6*D.logX) →
    (1e6*D.logX)^2 ≤ D.logX₁ →
    ∃ D' : Data P,
      D'.x = x ∧ D'.logB = D.logB ∧ D'.m = D.m ∧ D'.s = D.s ∧
      #D'.thick = #D.thick ∧
      D'.logX₁ ∈ Icc (1e6*D.logX) ((1e6*D.logX)^2) ∧
      primeError P.d P.N₀ x ≤
        fullExactGlobalCost D' / D'.m / D'.a / #D'.thick +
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
  rw [← fullExactGlobalCost_eq]
  exact exactEnvelope_window D' (fullLossPrimes D') (fullLossPrimes_prime D') hT
    (by simpa [D'] using hw)

end SharpCrystalline
