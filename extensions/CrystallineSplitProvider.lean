import New.Selmer.CrystallineSplitCombined

namespace SharpCrystalline

open Data Finset Module Parameters Real Stirling Submodule LevelPlaces.LevelForm

variable {P}

structure JointLocalProvider (D : Data P) (A I : ℕ → ℝ) : Prop where
  local :
    ∀ {p : ℕ} [Fact p.Prime] [PadicPlace p] {β : ℤ},
      β < (if p ∈ D.nonsplitPrimes then D.gain p else 0) - A p + 1 →
      ∃ l : ℕ, l ≤ I p * finrank ℂ D.Column ∧ ∃ S,
        IndexDvd integralColumns S (p ^ l) ∧
        ∀ ϑ Ψ, IsGoodDatum ϑ Ψ →
          p.Coprime ϑ.levelNorm →
          ∀ φ ∈ S, φ ∈ D.ramifiedColumns →
            (p : ℂ) ^ (-β) • Bμ ϑ Ψ φ ∈ integralFormsAt ⊤ 1
  index_zero_off_support :
    ∀ p, p ∉ D.nonsplitPrimes ∪ {D.N} → I p = 0

set_option maxHeartbeats 12000000 in
lemma provider_short_forms (D : Data P) {A I : ℕ → ℝ} {C KA KI Ls Ll : ℝ}
    (provider : JointLocalProvider D A I)
    (hA_support : ∀ p, p ∉ D.nonsplitPrimes ∪ {D.N} → A p = 0)
    (normCap : ChainNormAt D C)
    (capA : ∀ U : Finset ℕ, ∑ p ∈ U, A p * log p ≤ KA)
    (capI : ∀ U : Finset ℕ, ∑ p ∈ U, I p * log p ≤ KI)
    (shortCap : span ℂ {φ : D.ramifiedColumns | IsShort (exp Ls) φ.1.1} = ⊤)
    (levelCap : D.heightPerRow ≤ D.mainHeight - D.m * D.remainder + Ll) :
    ∃ q > (0 : ℚ), ∃ B, B = (q : ℂ) • D.projectedPoincare ∧
      (∃ S ⊆ D.integralRamified, span ℂ S = ⊤ ∧ ∀ φ ∈ S, ∀ s σ,
        (D.Θ 1 (B s φ)).normSqAt σ ≤
          exp (D.mainHeight - D.m * D.remainder +
            combinedLengthCost D C KA Ls Ll)) ∧
      ∀ (t : Finset D.G) n (y : Fin n → _),
        (∀ i, y i ∈ Set.image2 (B ·) t D.integralRamified) →
        D.IndexLe y (#t * finrank ℂ D.Column * KI) := by
  obtain ⟨q, q0, e, v⟩ :=
    exists_rat_log_eq_and_padic_norm_eq (D.nonsplitPrimes ∪ {D.N})
      (fun l ↦ ⌊A l - ite (l ∈ D.nonsplitPrimes) (D.gain l) 0⌋)
      (by grind [N_prime]) (by
        intro l hl
        have hn : l ∉ D.nonsplitPrimes := by
          intro h
          exact hl (Finset.mem_union_left _ h)
        have hN : l ≠ D.N := by
          intro h
          subst l
          exact hl (Finset.mem_union_right _ (Finset.mem_singleton_self _))
        simp [hA_support l hl, hn, Int.floor_zero])
  choose Ψ G S using D.seesaw.choose_spec
  refine ⟨q, q0, _, rfl, ⟨_, fun φ k l _ _ ↦ ⟨φ.1.2, k.1 l⟩, shortCap,
    fun φ k s σ ↦ (map_smul (D.projectedPoincare s) .. ▸ normSqAt_goodProjTranslate_le
    (S .. ▸ normCap (B := 2 * log q + Ls)
    (G 1) (by simpa [two_mul, exp_add, exp_log, q0, sq] using k.2 σ ·) ·)).trans (by
    apply Real.exp_le_exp.mpr
    grw [e, levelCap, Int.floor_le]
    simp [sub_mul, -mem_filter, -union_singleton]
    grw [capA]
    unfold combinedLengthCost
    all_goals first | exact le_of_eq (by ring) | ring_nf <;> linarith)⟩,
    fun t n y h ↦
    ⟨fun l ↦ #t * finrank ℂ D.Column * (I l * log l),
    fun U ↦ by grw [← mul_sum, capI], fun l _ ι ϑ c ↦
    (provider.local (Int.ceil_lt_add_one _)).elim fun n a ↦ a.2.elim fun _ b ↦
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

section Family
open LinearMap

set_option maxHeartbeats 12000000 in
lemma provider_exists_family (D : Data P) {A I : ℕ → ℝ} {C KA KI Ls Ll : ℝ}
    (provider : JointLocalProvider D A I)
    (hA_support : ∀ p, p ∉ D.nonsplitPrimes ∪ {D.N} → A p = 0)
    (normCap : ChainNormAt D C)
    (capA : ∀ U : Finset ℕ, ∑ p ∈ U, A p * log p ≤ KA)
    (capI : ∀ U : Finset ℕ, ∑ p ∈ U, I p * log p ≤ KI)
    (shortCap : span ℂ {φ : D.ramifiedColumns | IsShort (exp Ls) φ.1.1} = ⊤)
    (levelCap : D.heightPerRow ≤ D.mainHeight - D.m * D.remainder + Ll) :
    ∃ n, ∃ y : Fin n → _, LinearIndependent ℂ y ∧
      (1 - 4 / D.b^2)*D.rowDim ≤ n ∧
      (∃ δ ≤ 5*D.rowDim*log (1+D.b^2)*KI, D.IndexLe y δ) ∧
      ∀ σ, covolumeSq (D.Θ 1 ∘ y) σ ≤
        exp (n*(D.mainHeight-D.m*D.remainder+combinedLengthCost D C KA Ls Ll)) := by
  obtain ⟨⟨q,q0,B,hB,⟨S,hS,sp,size⟩,index⟩,-,-,t,ht,big⟩ :=
    provider_short_forms D provider hA_support normCap capA capI shortCap levelCap,
    D.enough_forms
  let Y := Set.image2 (B ·) t S
  obtain ⟨y,hy,-,i⟩ := exists_fun_fin_finrank_span_eq ℂ Y
  rw [(by simp [Y, ← Set.iUnion_image_left, span_iUnion₂, sp]
          simp [hB, range_smul, q0.ne'] : iSup _ = span ℂ Y)] at big
  have hKI : 0 ≤ KI := by simpa using capI ∅
  exact ⟨_, y, i, big, ⟨_, mul_le_mul_of_nonneg_right ht hKI, index t _ y
    (Set.image2_subset_left hS <| hy ·)⟩, fun σ ↦ covolumeSq_le
    (have ⟨s, _, φ, h, e⟩ := hy ·; by simpa [e] using size φ h s σ)⟩

end Family

set_option maxHeartbeats 12000000 in
theorem provider_explicit_star (D : Data P) (E : Finset ℕ)
    (hE : ∀ p ∈ E, p.Prime) {A I : ℕ → ℝ} {C KA KI Ls Ll AG : ℝ}
    (provider : JointLocalProvider D A I)
    (hA_support : ∀ p, p ∉ D.nonsplitPrimes ∪ {D.N} → A p = 0)
    (hC : 0 ≤ C)
    (normCap : ChainNormAt D C)
    (comparison : ∀ j : D.LiftIndex, JointComparisonAt j AG)
    (capA : ∀ U : Finset ℕ, ∑ p ∈ U, A p * log p ≤ KA)
    (capI : ∀ U : Finset ℕ, ∑ p ∈ U, I p * log p ≤ KI)
    (shortCap : span ℂ {φ : D.ramifiedColumns | IsShort (exp Ls) φ.1.1} = ⊤)
    (levelCap : D.heightPerRow ≤ D.mainHeight - D.m * D.remainder + Ll)
    (hLs : 0 ≤ Ls) (hLl : 0 ≤ Ll) :
    D.m * D.remainder ≤
      linkedTheoremCCost D
        (factRowCap D - E.sum (fun p ↦ 4*(D.f : ℝ)*
          ((_root_.loss D p : ℝ)-(certifiedLoss D p : ℝ))*log (p : ℝ))) AG +
      combinedLengthCost D C KA Ls Ll + 4*D.x^99 +
        10*log (1+D.b^2)*KI := by
  obtain ⟨θ,fit⟩ := exists_fitFamily_certified_budget D
  have hKA : 0 ≤ KA := by simpa using capA ∅
  exact linked_star_from_split_family fit
    (fun U hU ↦ certified_fact_budget_subtract D E U hE hU)
    comparison (by unfold combinedLengthCost; positivity)
    (provider_exists_family D provider hA_support normCap capA capI shortCap levelCap)

lemma allowedLoss_zero_off_support (D : Data P) :
    ∀ p, p ∉ D.nonsplitPrimes ∪ {D.N} → D.allowedLoss p = 0 := by
  intro p hp
  have hn : p ∉ D.nonsplitPrimes := by
    intro h
    exact hp (Finset.mem_union_left _ h)
  have hN : p ≠ D.N := by
    intro h
    subst p
    exact hp (Finset.mem_union_right _ (Finset.mem_singleton_self _))
  simp [Data.allowedLoss, hn, hN]

noncomputable def original_local_provider (D : Data P) :
    JointLocalProvider D D.allowedLoss D.splitIndexLoss where
  local := by
    intro p hp hpad β hc
    exact D.exists_indexDvd_Bmu_divisible_split hc
  index_zero_off_support := by
    intro p hp
    have hn : p ∉ D.nonsplitPrimes := by
      intro h
      exact hp (Finset.mem_union_left _ h)
    have hN : p ≠ D.N := by
      intro h
      subst p
      exact hp (Finset.mem_union_right _ (Finset.mem_singleton_self _))
    simp [Data.splitIndexLoss, hn, hN]

theorem provider_explicit_star_original (D : Data P) (E : Finset ℕ)
    (hE : ∀ p ∈ E, p.Prime) {C AG : ℝ}
    (hC : 0 ≤ C)
    (normCap : ChainNormAt D C)
    (comparison : ∀ j : D.LiftIndex, JointComparisonAt j AG) :
    D.m * D.remainder ≤
      linkedTheoremCCost D
        (factRowCap D - E.sum (fun p ↦ 4*(D.f : ℝ)*
          ((_root_.loss D p : ℝ)-(certifiedLoss D p : ℝ))*log (p : ℝ))) AG +
      combinedLengthCost D C (splitGaugeCap D) (splitShortCost D) (splitLevelCost D) +
      4*D.x^99 + 10*log (1+D.b^2)*splitIndexCap D := by
  exact provider_explicit_star D E hE
    (original_local_provider D) (allowedLoss_zero_off_support D) hC normCap comparison
    (splitGaugeCap_bound D) (splitIndexCap_bound D) (span_short_ramifiedColumns_split D)
    (heightPerRow_split_le D) (splitShortCost_nonneg D)
    (by unfold splitLevelCost; exact le_max_left _ _)

end SharpCrystalline
