import New.Selmer.CrystallineSplitFullExactWindow

/-! Local level improvement from Copilot PR #8, on the already certified
exact index witness, not the older depth index. Nonlevel primes unchanged. -/
noncomputable section
namespace SharpCrystalline
open Classical Polynomial Finset Gf Kernel Module Parameters Real Submodule Data

lemma levelPrime_not_nonsplit {P} (D : Data P) : D.N ∉ D.nonsplitPrimes := by
  intro hn
  have h : D.IsSmallNonsplit D.N := by
    simpa [Data.nonsplitPrimes, Nat.lt_ceil, D.N_prime] using hn
  exact (not_lt_of_ge (D.le_of_hasLogBound : D.x₁ ≤ D.N)) h.1

noncomputable def improvedExactGauge {P} (D : Data P) (p : ℕ) : ℝ :=
  if p = D.N then 3 * D.m * D.f * D.b + 1 else depthGaugeEnvelope D p

lemma improvedExactGauge_at_N {P} (D : Data P) :
    depthGaugeEnvelope D D.N = 4 * D.m * D.f * D.b := by
  simp [depthGaugeEnvelope, Data.splitGeometricGaugeLoss, Data.allowedLoss, levelPrime_not_nonsplit D]

lemma improvedExactGauge_le {P} (D : Data P) (p : ℕ) :
    improvedExactGauge D p ≤ depthGaugeEnvelope D p := by
  by_cases hp : p = D.N
  · subst p
    have h : 1 ≤ D.m * D.f * D.b := D.le_of_hasLogBound
    rw [improvedExactGauge_at_N]
    simp only [improvedExactGauge, if_pos rfl]
    linarith
  · simp [improvedExactGauge, hp]

lemma improvedExactGauge_zero {P} (D : Data P) (p : ℕ)
    (hp : p ∉ D.nonsplitPrimes ∪ {D.N}) : improvedExactGauge D p = 0 := by
  have hN : p ≠ D.N := by grind
  simp [improvedExactGauge, hN, depthGaugeEnvelope_zero D p hp]

lemma improvedExactGauge_nonneg {P} (D : Data P) (p : ℕ) :
    0 ≤ improvedExactGauge D p := by
  by_cases hp : p = D.N
  · simp only [improvedExactGauge, hp, if_true]
    positivity
  · simpa [improvedExactGauge, hp, synthesisGauge] using synthesisGauge_nonneg D false p

set_option maxHeartbeats 6000000 in
theorem improvedExact_provider {P} (D : Data P) :
    JointLocalProvider D (improvedExactGauge D) D.splitExactIndexLoss where
  index_zero_off_support := (exactEnvelope_provider D).index_zero_off_support
  witness := by
    intro p hp hpad β hc
    by_cases hN : p = D.N
    · subst p
      have hn := levelPrime_not_nonsplit D
      simp only [improvedExactGauge, if_pos rfl, hn, if_false] at hc
      have k {ϑ Ψ φ} {c : ℝ} (h : GaugeLe 1 (D.N ^ c) (D.Bμ ϑ Ψ φ))
          (e : c ≤ -β) :
          (D.N : ℂ) ^ (-β) • Bμ ϑ Ψ φ ∈ integralFormsAt ⊤ 1 := ⟨⟨⟩, fun g ↦ by
        erw [weylGauge_smul]; grw [h g, e] <;> simp [norm_p_eq_inv, rpow_neg, NeZero.one_le, NeZero.ne]⟩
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
        k (D.gaugeLe_Bmu_at_N _ G r c) (by linarith)⟩
      simpa [Data.splitExactIndexLoss, hn] using heB
    · exact (exactEnvelope_provider D).witness (by simpa [improvedExactGauge, hN] using hc)

end SharpCrystalline
