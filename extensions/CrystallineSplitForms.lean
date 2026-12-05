import New.Selmer.CrystallineSplitEndgame
import New.Columns.CrystallineSplitLocal

/-! Candidate for the remaining A/B bridge. Both conclusions concern the
same rational scalar. The sharp archimedean suppliers are explicit inputs,
not axioms. The coarse suppliers are already available upstream. -/
namespace SharpCrystalline
open Data Finset Module Parameters Real Stirling Submodule LevelPlaces.LevelForm
variable {P}

noncomputable def splitLengthCost (D : Data P) (KA Ls Ll : ℝ) : ℝ :=
  D.budget + Ls + Ll + 2*KA + D.x^99

set_option maxHeartbeats 12000000 in
lemma joint_split_short_forms (D : Data P) {KA KI Ls Ll : ℝ}
    (capA : ∀ U : Finset ℕ, ∑ p ∈ U, D.allowedLoss p * log p ≤ KA)
    (capI : ∀ U : Finset ℕ, ∑ p ∈ U, D.splitIndexLoss p * log p ≤ KI)
    (shortCap : span ℂ {φ : D.ramifiedColumns | IsShort (exp Ls) φ.1.1} = ⊤)
    (levelCap : D.heightPerRow ≤ D.mainHeight - D.m * D.remainder + Ll) :
    ∃ q > (0 : ℚ), ∃ B, B = (q : ℂ) • D.projectedPoincare ∧ (∃ S ⊆
      D.integralRamified, span ℂ S = ⊤ ∧ ∀ φ ∈ S, ∀ s σ,
      (D.Θ 1 (B s φ)).normSqAt σ ≤ exp (D.mainHeight - D.m * D.remainder +
        splitLengthCost D KA Ls Ll)) ∧ ∀ (t : Finset D.G) n (y : Fin n → _),
      (∀ i, y i ∈ Set.image2 (B ·) t D.integralRamified) →
      D.IndexLe y (#t * finrank ℂ D.Column * KI) := by
  -- EXACTLY the original rational rescaling. No index cap appears here.
  obtain ⟨q, q0, e, v⟩ := exists_rat_log_eq_and_padic_norm_eq (D.nonsplitPrimes ∪ {D.N})
    (fun l ↦ ⌊D.allowedLoss l - ite (l ∈ D.nonsplitPrimes) (D.gain l) 0⌋)
    (by grind [N_prime]) (by grind [allowedLoss, Int.floor_zero])
  choose Ψ G S using D.seesaw.choose_spec
  refine ⟨q, q0, _, rfl, ⟨_, fun φ k l _ _ ↦ ⟨φ.1.2, k.1 l⟩, shortCap,
    fun φ k s σ ↦ (map_smul (D.projectedPoincare s) .. ▸ normSqAt_goodProjTranslate_le
    (S .. ▸ weylNormSq_Bmu_le (B := 2 * log q + Ls)
    (G 1) (by simpa [two_mul, exp_add, exp_log, q0, sq] using k.2 σ ·) ·)).trans (by
    apply Real.exp_le_exp.mpr
    grw [e, levelCap, Int.floor_le]
    simp [sub_mul, -mem_filter, -union_singleton]
    grw [capA]
    unfold splitLengthCost
    -- The projection contributes x^99; it is now explicitly retained.
    all_goals first | exact le_of_eq (by ring) | ring_nf <;> linarith)⟩, fun t n y h ↦
    ⟨fun l ↦ #t * finrank ℂ D.Column * (D.splitIndexLoss l * log l),
    fun U ↦ by grw [← mul_sum, capI], fun l _ ι ϑ c ↦
    (Data.exists_indexDvd_Bmu_divisible_split (Int.ceil_lt_add_one _)).elim fun n a ↦ a.2.elim fun _ b ↦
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
lemma joint_split_exists_family (D : Data P) {KA KI Ls Ll : ℝ}
    (capA : ∀ U : Finset ℕ, ∑ p ∈ U, D.allowedLoss p * log p ≤ KA)
    (capI : ∀ U : Finset ℕ, ∑ p ∈ U, D.splitIndexLoss p * log p ≤ KI)
    (shortCap : span ℂ {φ : D.ramifiedColumns | IsShort (exp Ls) φ.1.1} = ⊤)
    (levelCap : D.heightPerRow ≤ D.mainHeight - D.m * D.remainder + Ll) :
    ∃ n, ∃ y : Fin n → _, LinearIndependent ℂ y ∧
      (1 - 4 / D.b^2)*D.rowDim ≤ n ∧
      (∃ δ ≤ 5*D.rowDim*log (1+D.b^2)*KI, D.IndexLe y δ) ∧
      ∀ σ, covolumeSq (D.Θ 1 ∘ y) σ ≤
        exp (n*(D.mainHeight-D.m*D.remainder+splitLengthCost D KA Ls Ll)) := by
  obtain ⟨⟨q,q0,B,hB,⟨S,hS,sp,size⟩,index⟩,-,-,t,ht,big⟩ :=
    joint_split_short_forms D capA capI shortCap levelCap, D.enough_forms
  let Y := Set.image2 (B ·) t S
  obtain ⟨y,hy,-,i⟩ := exists_fun_fin_finrank_span_eq ℂ Y
  rw [(by simp [Y, ← Set.iUnion_image_left, span_iUnion₂, sp]
          simp [hB, range_smul, q0.ne'] : iSup _ = span ℂ Y)] at big
  have hKI : 0 ≤ KI := by simpa using capI ∅
  exact ⟨_, y, i, big, ⟨_, mul_le_mul_of_nonneg_right ht hKI, index t _ y
    (Set.image2_subset_left hS <| hy ·)⟩, fun σ ↦ covolumeSq_le
    (have ⟨s, _, φ, h, e⟩ := hy ·; by simpa [e] using size φ h s σ)⟩

/-- Explicit common endpoint. It takes the original archimedean witnesses
as inputs so the remaining sharp supplier obligations are transparent. -/
theorem joint_split_fact_star (D : Data P) (A : Finset ℕ)
    (hA : ∀ p ∈ A, p.Prime) {KA KI Ls Ll : ℝ}
    (capA : ∀ U : Finset ℕ, ∑ p ∈ U, D.allowedLoss p * log p ≤ KA)
    (capI : ∀ U : Finset ℕ, ∑ p ∈ U, D.splitIndexLoss p * log p ≤ KI)
    (shortCap : span ℂ {φ : D.ramifiedColumns | IsShort (exp Ls) φ.1.1} = ⊤)
    (levelCap : D.heightPerRow ≤ D.mainHeight - D.m * D.remainder + Ll)
    (hLs : 0 ≤ Ls) (hLl : 0 ≤ Ll) :
    D.m * D.remainder ≤
      jointTheoremCCost D (factRowCap D - A.sum (fun p ↦ 4*(D.f : ℝ)*
        ((_root_.loss D p : ℝ)-(certifiedLoss D p : ℝ))*log (p : ℝ)))
        (2*(D.r*D.B₀)) + splitLengthCost D KA Ls Ll + 4*D.x^99 +
        10*log (1+D.b^2)*KI := by
  obtain ⟨θ,fit⟩ := exists_fitFamily_certified_budget D
  have hKA : 0 ≤ KA := by simpa using capA ∅
  have hb : 0 ≤ D.budget := (HasLogBound.pos D).le
  exact joint_star_from_split_family fit
    (fun U hU ↦ certified_fact_budget_subtract D A U hA hU)
    (fun j ↦ jointComparison_original j)
    (by unfold splitLengthCost; positivity)
    (joint_split_exists_family D capA capI shortCap levelCap)
end Family
end SharpCrystalline
