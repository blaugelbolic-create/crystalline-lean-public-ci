import New.Selmer.CrystallineSplitDynamicThick
import New.Selmer.CrystallineSplitAuxPrimeSupply

/-! Explicit constructor at any admissible scales. The independent
arithmetic and analytic supplies appear as hypotheses, rather than
being hidden in an existential assumption. -/
namespace SharpCrystalline
open Finset Real Filter Set Parameters NumberField

theorem data_from_suppliers (P : Parameters) (y L u : ℝ) (s m r n M : ℕ)
    (hs : s ≤ 32 * y)
    (hscale : 1e12 * P.c ≤ log L ∧ 100 * log L ≤ y ∧
      1e6 * y ≤ u ∧ 1e6 * u ≤ L ∧ 6 * log u ≤ log L)
    (hm : (m : ℝ) ∈ Icc (exp (y / 2)) (2 * exp (y / 2)))
    (hr : (r : ℝ) ∈ Icc (exp (5 * y)) (3 * exp (5 * y)))
    (hmp : ∃ e, m = 2 ^ (e + 1) ∧ s = (e + 1) * 22)
    (hrp : ∃ e, r = 3 ^ (e + 1))
    (T : ThickSupply P s n M) (G : AuxiliaryPrimeSupply P s L)
    (hwin : ∀ U ∈ Icc (100 * L) (2 ^ s), ∃ p : ℕ, p.Prime ∧
      p ≡ 1 [MOD P.Mω s ^ 2] ∧ log (p : ℝ) ∈ Icc U (U + √L)) :
    ∃ D : Data P, D.logX = y ∧ D.logB = L ∧ D.logX₁ = u ∧
      D.s = s ∧ D.m = m ∧ D.r = r ∧
      (M ^ n / (n * M ^ 2) : ℝ) ≤ #D.thick := by
  let D : Data P := {
    logX := y
    logB := L
    logX₁ := u
    s := s
    m := m
    r := r
    s_le := hs
    thick := T.thick
    g := G.g
    piG := G.piG
    scale := hscale
    m_mem := hm
    r_mem := hr
    m_pow := hmp
    r_pow := hrp
    thick_eq_neg_one_mod := T.congruence
    three_term := T.three_term
    g_prime := G.g_prime
    g_modEq_one := G.g_modEq_one
    dvd_g_sub_one := G.dvd_g_sub_one
    g_injective := G.g_injective
    g_mem := G.g_mem
    norm_piG := G.norm_piG
    exists_prime_window := hwin
  }
  exact ⟨D, rfl, rfl, rfl, rfl, rfl, rfl, T.size⟩

end SharpCrystalline
