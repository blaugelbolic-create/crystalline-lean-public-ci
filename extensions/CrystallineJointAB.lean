import New.Selmer.CrystallineJointHeight

/-! Retain the original A/B allowed-loss supplier at the final x1 window.
The original local theorem and rational rescaling are unchanged.
Pinned upstream 72fead102f663d5c7a407964a13dc0cf9d977207. All statements below are pending kernel audit. -/
namespace SharpCrystalline

open Data Real Finset

noncomputable def abPrimeCap {P} (D : Data P) : ℝ :=
  (3 * D.f * D.a * D.logB^2 * D.logX₁ * 2) * (4 * (1 + D.logX₁))

noncomputable def abLengthCost {P} (D : Data P) (K : ℝ) : ℝ :=
  D.x^99 + 3*D.budget + 2*K

section PrimeSum
open Nat ArithmeticFunction NeZero NumberField Space Subgroup
variable {P} (D : Data P)

set_option maxHeartbeats 12000000 in
/-- The four-slot majorant of the original proof, without rounding away
the log x1 window. Includes the level prime and all short classes. -/
theorem ab_allowedLoss_sum (U : Finset ℕ) :
    ∑ p ∈ U, D.allowedLoss p * Real.log p ≤ abPrimeCap D := by
  classical
  have hlog : 0 ≤ D.logX₁ := (HasLogBound.pos D).le
  have hHar : ∑ c ∈ Icc 1 ⌊D.x₁⌋₊, (c : ℝ)⁻¹ ≤ 1 + D.logX₁ := by
    simpa [harmonic_eq_sum_Icc] using harmonic_floor_le_one_add_log D.x₁ D.le_of_hasLogBound
  let T : ℝ := 3 * D.f * D.a * D.logB ^ 2 * D.logX₁ * 2
  let J := Icc 1 ⌊D.x₁⌋₊ ×ˢ range 4
  let served : ℕ × ℕ → ℕ := fun (c, r) ↦ [D.N, D.m*c-1,c,D.m*c+1][r]!
  have hterm (p : ℕ) : D.allowedLoss p * Real.log p ≤
      ∑ u ∈ J with served u = p, T/u.1 := by
    dsimp [J,served,T]
    simp [allowedLoss, lt_ceil]; split_ifs with h h
    · obtain := h.2.1.two_le, le_floor h.1.le
      rsuffices ⟨u, a, b⟩ : ∃ u ∈ @filter .., @ite .. ≤ 2 * p / Prod.fst u
      grw [Data.loss, b, ← single_le_sum (by bound) a, h.1, log_exp, cast_div_le]; simp [field]
      split; obtain ⟨c, _⟩ | ⟨c, _⟩ := ‹_› <;> [use (c, 3); use (c, 1)] <;>
        grind [c.div_lt_iff_lt_mul, mul_le_mul_left c D.le_m]
      use (p, 2); grind [mul_div_left]
    · grw [h, ← single_le_sum (by bound) (a := (1, 0)) (by simpa)]
      exacts [D.le_of_hasLogBound (by grind [log_nonneg, scale]), by positivity]
    · exact (zero_mul _).trans_le (by positivity)
  calc
    _ ≤ ∑ u ∈ J, T/u.1 := by
      grw [sum_le_sum fun p _ ↦ hterm p, sum_fiberwise_eq_sum_filter, filter_subset]
    _ = T * (4 * ∑ c ∈ Icc 1 ⌊D.x₁⌋₊, (c : ℝ)⁻¹) := by
      simp [J, sum_product, division_def, ← mul_sum]
    _ ≤ T * (4 * (1 + D.logX₁)) := by gcongr
    _ = abPrimeCap D := rfl
end PrimeSum

section Short
open Finset Module Parameters Real Stirling Submodule LevelPlaces.LevelForm
variable {P}
set_option maxHeartbeats 12000000 in
lemma joint_short_forms (D : Data P) {K : ℝ}
    (cap : ∀ U : Finset ℕ, ∑ p ∈ U, D.allowedLoss p * Real.log p ≤ K) : ∃ q > (0 : ℚ), ∃ B, B = (q : ℂ) • D.projectedPoincare ∧ (∃ S ⊆
  D.integralRamified, span ℂ S = ⊤ ∧ ∀ φ ∈ S, ∀ s σ, (D.Θ 1 (B s φ)).normSqAt σ ≤ exp (D.mainHeight
  - D.m * D.remainder + abLengthCost D K)) ∧ ∀ (t : Finset D.G) n (y : Fin n → _), (∀ i, y i ∈
  Set.image2 (B ·) t D.integralRamified) → D.IndexLe y (#t * finrank ℂ D.Column * K) := by
  -- `q` divides out the gains, less the allowed losses
  obtain ⟨q, q0, e, v⟩ := exists_rat_log_eq_and_padic_norm_eq (D.nonsplitPrimes ∪ {D.N})
    (fun l ↦ ⌊D.allowedLoss l - ite (l ∈ D.nonsplitPrimes)
    (D.gain l) 0⌋) (by grind [N_prime]) (by grind [allowedLoss, Int.floor_zero])
  choose Ψ G S using D.seesaw.choose_spec
  refine ⟨q, q0, _, rfl, ⟨_, fun φ k l _ _ ↦ ⟨φ.1.2, k.1 l⟩, D.span_short_ramifiedColumns,
    fun φ k s σ ↦ (map_smul (D.projectedPoincare s) .. ▸ normSqAt_goodProjTranslate_le
    (S .. ▸ weylNormSq_Bmu_le (B := 2 * log q + D.budget)
    (G 1) (by simpa [two_mul, exp_add, exp_log, q0, sq] using k.2 σ ·) ·)).trans (by
    grw [e, heightPerRow_le, Int.floor_le]
    simp [sub_mul, -mem_filter, -union_singleton]
    grw [cap]; unfold abLengthCost; ring_nf <;> exact le_rfl)⟩, fun t n y h ↦
    ⟨fun l ↦ #t * finrank ℂ D.Column * (_ * log l),
    fun U ↦ by grw [← mul_sum, cap], fun l _ ι ϑ c ↦
    (exists_indexDvd_Bmu_divisible (Int.ceil_lt_add_one _)).elim fun n a ↦ a.2.elim fun _ b ↦
    (IndexDvd.sup (N' := (integralForms ι).comap ((D.Θ ϑ).restrictScalars embValRing)) (f :=
    ((q : ℂ) • D.projectedPoincare · |>.restrictScalars embValRing)) (fun s ↦ b.1.comap
    (D.ramifiedColumns.subtype.restrictScalars _) le_rfl fun φ _ h ↦ congr($((D.Θ ϑ).map_smul ..) ∈
    integralForms ι).mpr (goodProjTranslate_mem_integralForms ι (fun g ↦ by
    erw [weylGauge_smul, congr($(S ..).1 g)]
    simpa [v, weylGauge_smul, ← Int.floor_neg] using (b.2 _ _ (G ϑ) c _ h φ.2).2 g) s)) t _ y
    fun k ↦ subset_span (.inl (Set.image2_subset_left (by exact fun _ ↦ (· l)) (h k)))).imp
    fun u ⟨k, h⟩ ↦ ⟨?_, h⟩⟩⟩
  · apply (Valuation.valuationSubring.integers _).le_of_dvd at k
    simp [norm_p_eq_inv, ← NNReal.coe_le_coe] at k
    grw [← k, ← le_log_iff_exp_le] <;> simp [NeZero.pos]
    linarith [mul_le_mul_of_nonneg_right a.1 (mul_nonneg (#t).cast_nonneg (log_natCast_nonneg l))]
end Short

section Family
open Finset LinearMap Real Submodule LevelPlaces.LevelForm
variable {P}
set_option maxHeartbeats 12000000 in
lemma joint_exists_family (D : Data P) {K : ℝ}
    (cap : ∀ U : Finset ℕ, ∑ p ∈ U, D.allowedLoss p * Real.log p ≤ K) : ∃ n, ∃ y : Fin n → _, LinearIndependent ℂ y ∧
    (1 - 4 / D.b ^ 2) * D.rowDim ≤ n ∧
  (∃ δ ≤ 5 * D.rowDim * log (1 + D.b ^ 2) * K, D.IndexLe y δ) ∧ ∀ σ,
  covolumeSq (D.Θ 1 ∘ y) σ ≤ exp (n * (D.mainHeight - D.m * D.remainder + abLengthCost D K)) := by
  obtain ⟨⟨q, q0, B, hB, ⟨S, hS, sp, size⟩, index⟩, -, -, t, ht, big⟩ :=
    joint_short_forms D cap, D.enough_forms
  -- the family: a basis among the translates
  let Y := Set.image2 (B ·) t S
  obtain ⟨y, hy, -, i⟩ := exists_fun_fin_finrank_span_eq ℂ Y
  rw [(by simp [Y, ← Set.iUnion_image_left, span_iUnion₂, sp]
          simp [hB, range_smul, q0.ne'] : iSup _ = span ℂ Y)] at big
  have hK : 0 ≤ K := by simpa using cap ∅
  -- index and length
  exact ⟨_, y, i, big, ⟨_, mul_le_mul_of_nonneg_right ht hK, index t _ y
    (Set.image2_subset_left hS <| hy ·)⟩, fun σ ↦ covolumeSq_le
    (have ⟨s, _, φ, h, e⟩ := hy ·; by simpa [e] using size φ h s σ)⟩
end Family

section Global
open Finset LinearMap Real Submodule LevelPlaces.LevelForm
variable {P} {D : Data P}
set_option maxHeartbeats 12000000 in
theorem joint_ab_star {θ} {γ : ℕ → ℝ} {R A_G K : ℝ}
    (fit : FitFamilyAtBudget D γ θ)
    (cap : ∀ T : Finset ℕ, (∀ l ∈ T, l.Prime) → T.sum γ ≤ R)
    (comparison : ∀ j : D.LiftIndex, JointComparisonAt j A_G)
    (abcap : ∀ U : Finset ℕ, ∑ p ∈ U, D.allowedLoss p * Real.log p ≤ K) :
    D.m * D.remainder ≤ jointTheoremCCost D R A_G +
      abLengthCost D K + 4*D.x^99 + 10*log (1+D.b^2)*K := by
  obtain ⟨n,y,i,big,⟨δ,index,I⟩,short⟩ := joint_exists_family D abcap
  have d0 : (0 : ℝ) < D.rowDim := mod_cast D.finrank_rows_ne_zero.pos
  set d := (D.rowDim : ℝ)
  have hK : 0 ≤ K := by simpa using abcap ∅
  set L := abLengthCost D K
  have hL : 0 ≤ L := by
    change 0 ≤ abLengthCost D K
    unfold abLengthCost
    have hb : 0 ≤ D.budget := (HasLogBound.pos D).le
    positivity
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

/-- Combine the verified crystalline savings with the new A/B cap,
using the original common comparison-form witness. -/
theorem joint_ab_certified_star {P} (D : Data P) (A : Finset ℕ)
    (hA : ∀ p ∈ A, p.Prime) (j : D.LiftIndex) :
    D.m * D.remainder ≤ jointTheoremCCost D
      (D.B₀ - A.sum (fun p ↦ 4*(D.f : ℝ)*
        ((_root_.loss D p : ℝ)-(certifiedLoss D p : ℝ))*Real.log (p : ℝ)))
      (2*(D.r*D.B₀)) + abLengthCost D (abPrimeCap D) + 4*D.x^99 +
        10*log (1+D.b^2)*abPrimeCap D := by
  obtain ⟨θ,fit⟩ := exists_fitFamily_certified_budget D
  exact joint_ab_star fit
    (fun U hU ↦ certified_weighted_budget_subtract D j A U hA hU)
    (fun j ↦ jointComparison_original j) (ab_allowedLoss_sum D)

end Global
end SharpCrystalline
