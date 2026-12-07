import New.Data.DataExist

/-! Class-group pigeonhole adapter for short log windows with arbitrary
width W. The prime-window existence hypothesis is explicit. -/
namespace SharpCrystalline
open Finset Behrend Real Filter NumberField ClassGroup NeZero QuadField Parameters

structure AuxiliaryPrimeSupply (P : Parameters) (s : ℕ) (L : ℝ) where
  g : Fin 2 → ℕ
  piG : 𝓞 P.K
  g_prime : ∀ i, (g i).Prime
  g_modEq_one : ∀ i, g i ≡ 1 [MOD P.N₁ s * P.d]
  dvd_g_sub_one : ∀ i, P.Mω s ^ 2 ∣ g i - 1
  g_injective : g.Injective
  g_mem : ∀ i, (g i : ℝ) ∈ Set.Icc (exp L ^ 10) (exp L ^ 11)
  norm_piG : piG * star piG = g 0 * g 1

set_option maxHeartbeats 2000000 in
theorem auxiliary_prime_supply (P : Parameters) (s : ℕ) {L W : ℝ}
    (hW : 0 < W) (hfit : 2 * (classNumber P.K + 1 : ℝ) * W ≤ L)
    (hwin : ∀ i : Fin (classNumber P.K + 1), ∃ p : ℕ, p.Prime ∧
      p ≡ 1 [MOD P.Mω s ^ 2] ∧
      log (p : ℝ) ∈ Set.Icc (10 * L + 2 * (i : ℝ) * W)
        (10 * L + 2 * (i : ℝ) * W + W)) :
    Nonempty (AuxiliaryPrimeSupply P s L) := by
  choose p hp hm hw using hwin
  have hN i := (hm i).of_dvd (P.N₁_mul_d_dvd_M_omega.pow out)
  choose I J nI nJ eJ using fun i ↦ have := Fact.mk (hp i); (FinPlace.exists_natCast_mem P.K
      (p i)).imp fun w h ↦ (prime_inert_or_eq_mul w h).imp fun _ ↦
      (·.2.resolve_left (by simp [(q_eq_iff_legendreSym_ne_neg_one w h).2, sq,
      P.chiK_eq_one_of_modEq_one (hN i), (hp i).ne_one]))
  obtain ⟨i, j, ne, α, hα⟩ := exists_mul_principal (⟨_, eJ · |>.symm⟩)
  have hmono : StrictMono p := by
    intro a b hab
    have hab' : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast (show a.val + 1 ≤ b.val from hab)
    have hl : log (p a : ℝ) < log (p b : ℝ) := by
      nlinarith [(hw a).2, (hw b).1, mul_nonneg (sub_nonneg.mpr hab') hW.le]
    exact_mod_cast (Real.log_lt_log_iff (by exact_mod_cast (hp a).pos)
      (by exact_mod_cast (hp b).pos)).mp hl
  have hmem (i : Fin (classNumber P.K + 1)) :
      (p i : ℝ) ∈ Set.Icc (exp L ^ 10) (exp L ^ 11) := by
    have hi : (i : ℝ) + 1 ≤ (classNumber P.K + 1 : ℝ) := by
      exact_mod_cast (show i.val + 1 ≤ classNumber P.K + 1 from i.isLt)
    have hlo : 10 * L ≤ log (p i : ℝ) := by
      nlinarith [(hw i).1, mul_nonneg (show (0 : ℝ) ≤ (i : ℝ) by positivity) hW.le]
    have hhi : log (p i : ℝ) ≤ 11 * L := by
      nlinarith [(hw i).2, mul_nonneg (sub_nonneg.mpr hi) hW.le]
    constructor
    · rw [← Real.exp_nat_mul]
      exact (Real.le_log_iff_exp_le (by exact_mod_cast (hp i).pos)).mp (by norm_num; exact hlo)
    · rw [← Real.exp_nat_mul]
      exact (Real.log_le_iff_le_exp (by exact_mod_cast (hp i).pos)).mp (by norm_num; exact hhi)
  refine ⟨⟨p ∘ ![i, j], α, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro l; exact hp _
  · intro l; exact hN _
  · intro l; exact (hm _).symm.dvd'
  · exact hmono.injective.comp (by simpa)
  · intro l; exact hmem _
  · simp [← absNorm_span_eq_mul_star, ← hα, nI, nJ]

end SharpCrystalline
