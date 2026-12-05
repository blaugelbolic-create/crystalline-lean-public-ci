import New.Selmer.CrystallineSplitWindow

/-! Rank-one height refinement. Source replay from pinned Separation.lean,
   retaining the original pair, algebraic part, constant family, and all
   subsequent witnesses. The new uniform cap uses the equality of ranks. -/
namespace SharpCrystalline
open Data Real Finset

noncomputable def linkedRankOneRaw {P} (D : Data P) : ℝ :=
  log D.chosenGroupOrder + D.f * (8 * (D.r : ℝ) * log D.gProd + 8)

noncomputable def linkedRankOneCost {P} (D : Data P) : ℝ :=
  min D.B₀ (linkedRankOneRaw D)

section RankOne
open NumberField Multiset Data Int Fintype Real WeilData Data.Pair Additive Function Matrix Sum
variable {P : _} {D : Data P}
set_option maxHeartbeats 12000000 in
seal Finset.univ Finset.sum Finset.prod in
lemma linked_heightLe_norm_trivialLift_sq_raw {j p} (H : @IsRankOne P D p j) :
    HeightLe (linkedRankOneRaw D - ∑ τ, D.jetSize (D.w 0 τ)) fun _ ↦ ‖trivialLift H.1 .one‖ ^ 2 := by
  obtain ⟨q, -, h⟩ := D.exists_isFlat (RankOneIndex p.z) (by grind [IsRankOne]) 1
  have hz : q.z ≤ D.r := by
    have hq := h.2.1
    have hp := H.1.1
    have hpr := H.2.1.2
    omega
  have hlog : 0 ≤ Real.log D.gProd := Real.log_natCast_nonneg _
  have hcost : Real.log D.chosenGroupOrder + D.f * (8 * q.z * Real.log D.gProd + 8) ≤
      linkedRankOneRaw D := by
    unfold linkedRankOneRaw
    gcongr
  refine ⟨q.intAlgPart h.2 .one / ‖trivialLift H.1 .one‖ ^ 2, _, 0, by simp,
    (P.exists_algEquiv_norm_eq · |>.elim fun σ e ↦
    (log_norm_map_norm_sq_trivialLift D (RankOneIndex p.z) σ).elim fun _ k ↦
    le_exp_of_log_le ?_), by simp [(isIntegralMeasure_intAlgPart ..).norm_apply_one_le], by aesop⟩
  obtain - := k, k _ h.2, k _ H.1, sum_mono fun τ ↦ D.jetSize_le_add
    (by cases j <;> grind [IsRankOne] : D.w 0 τ ≤ p.c τ - p.z + 0)
  simp [h, Pair.intAlgPart, twist_one_spec, denomBound, log_mul, log_div, NeZero.ne, jetSize] at *
  rename_i a b _; obtain ⟨⟨_, _, _, _⟩, _, _, -, _⟩ := And.intro a b; simp only [e]
  linarith [hcost]


lemma linked_heightLe_norm_trivialLift_sq {j p} (H : @IsRankOne P D p j) :
    HeightLe (linkedRankOneCost D - ∑ τ, D.jetSize (D.w 0 τ)) fun _ ↦ ‖trivialLift H.1 .one‖ ^ 2 := by
  rcases le_total D.B₀ (linkedRankOneRaw D) with h | h
  · simpa only [linkedRankOneCost, min_eq_left h] using heightLe_norm_trivialLift_sq H
  · simpa only [linkedRankOneCost, min_eq_right h] using linked_heightLe_norm_trivialLift_sq_raw H
end RankOne

noncomputable def linkedLiftCost {P} (D : Data P) (R A_G : ℝ) : ℝ :=
  A_G + D.r * R + 10 * D.m * D.x^999 +
    D.k * (linkedRankOneCost D + 2 * D.x^999 + 2 * jointVArch D + R)

noncomputable def linkedTheoremCCost {P} (D : Data P) (R A_G : ℝ) : ℝ :=
  D.m * linkedLiftCost D R A_G + D.m^2 * D.t * D.x^999 + D.b

section Hecke
open AutChar DoubleCoset Finset Fintype IsUltrametricDist LValueData Matrix LevelPlaces
  QuotientGroup Real Submodule Data.Pair
variable {P} {D : Data P}
set_option maxHeartbeats 12000000 in
seal Finset.univ Finset.sum Finset.prod in
lemma linked_heightLe_inv_ratio {θ} {γ : ℕ → ℝ} {R : ℝ}
    (fit : SharpCrystalline.FitFamilyAtBudget D γ θ)
    (cap : ∀ T : Finset ℕ, (∀ l ∈ T, l.Prime) → T.sum γ ≤ R) (j : D.LiftIndex) (p : D.Pair) (hE :
  p.IsRankOne j) : HeightLe (linkedRankOneCost D + 2 * D.x ^ 999 + 2 * jointVArch D + R - D.dirCost) fun ι ↦ (p.ratio ((θ ι).powTwist j))⁻¹ := by
  let o := fit.toIsFitFamily
  obtain ⟨f, _, A, H, _⟩ := ofFinite (tameChars D.finite_isChosen.toFinset), D.le_m,
    D.classAut_eq_bot_of_le_chosenLevel le_rfl (card_unit.trans_le D.nat_le_of_hasLogBound), id hE
  choose _ c₁ H₁ using D.exists_isFlat (Fin (2 * p.z - 20))
  have Z := D.exists_isFlat (Fin 4)
  obtain ⟨⟨q₂, c₂, H₂⟩, t, t0, ht, hd⟩ := Z ⟨(D.χ, D.ω), D.chi_hasWeight, by simp_all⟩,
    D.depth_indicator_jet (p.c · - p.z) fun τ ↦ by
      grw [nominalWeight_le_w_sub _ j, ← @w_le_nominalWeight_add _ D j (by grind)]
      norm_cast; grind
  choose _ c₃ H₃ using Z
  have g := cap
  have G := (fit.denominator_le j).2
  obtain ⟨V, e⟩ := IsAlgClosed.exists_pow_nat_eq (∏ χ, Pair.intAlgPart (H₃ χ).2
    .one * (Pair.intAlgPart (H₁ χ).2 .one * (t * q₂.intAlgPart H₂.2 .one))) f.card_pos
  let N := Nat.card (StdClasses (n := Unit) D.chosenLevel)
  have K (l : PrimePadicIso) [PadicPlace l.1] : let ϑ := (θ l).powTwist j; ∃ Ξ,
      AuxPair.IsTestForm _ l.1 Ξ ∧ ‖ιₚ V‖ *
      l.1 ^ (-D.forcedPart l.1) ≤ ‖ιₚ (N ^ 2 * inner ℂ Ξ (Pair.trivialLift H ϑ) / q₂.ratio ϑ)‖ := ?_
  have hV (σ : ℂ ≃+* ℂ) : ‖σ V‖ ≤ exp (jointVArch D) := by
    obtain ⟨φ, χ, _, h⟩ := exists_factorisation_le (σ : ℂ →+* ℂ) e 1
    simp at h
    calc
      ‖σ V‖ ≤ _ := h
      _ ≤ exp (D.x^34) * (exp (D.x^34) *
          (exp (D.f * (D.m : ℝ) / D.k * D.b) * exp (D.x^34))) := by
        gcongr <;> first | exact ht σ | exact norm_conj_intAlgPart_le (H₃ φ) σ |
          exact norm_conj_intAlgPart_le (H₁ χ) σ | exact norm_conj_intAlgPart_le H₂ σ
      _ = exp (jointVArch D) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1
        unfold jointVArch
        ring
  refine (((linked_heightLe_norm_trivialLift_sq hE).mul
    ((o.3 j q₂ 1 (by simpa [Pair.IsRamified, c₂] using D.omega_zpow_ne_one 1)).pow 2)).mul
    (c' := 2 * jointVArch D + R + ∑ σ, D.primeSum (D.nominalWeight σ) σ)
    (y' := fun ι ↦ (q₂.ratio ((θ ι).powTwist j) / ‖Pair.trivialLift H ((θ ι).powTwist j)‖) ^ 2 /
    N ^ 3) ⟨V * star V, 2 * jointVArch D, fun l ↦
    γ l + 2 • (D.forcedPart l * log l), by simpa [prod_eq_zero_iff, t0] using congr($e = 0), fun σ ↦
    (by
      rw [two_mul, Real.exp_add, map_mul]
      exact norm_mul_le_of_le (hV σ) (hV (.trans starRingAut σ))), fun ι ↦ by
    choose Ξ b h using (@K ι ⟨(complexToCp ι.2).comp ·⟩)
    have := mul_le_mul (h 1) (h starRingAut.toRingHom) (by bound) (by bound)
    grw [Real.exp_add, Real.exp_nsmul, ← show ‖ι.2 (N * _)‖ ≤
      _ from ((G ι).2 p hE).rank_one_bound _ A (b 1) (b _)]
    simp [rpow_def_of_pos, ι.1.2.pos, exp_neg, ratio_ne_zero_and_real, field, -map_natCast, N,
      ← span_singleton_smul_eq (left_ne_zero_of_smul (trivialLift_ne_zero H .one)).isUnit
      (LValueData.trivialLift _), starProjection_singleton, ↓← Pair.trivialLift.eq_1] at this ⊢
    grw [this]; ring_nf; rfl, Filter.eventually_atTop.2 ⟨⌈D.x₁⌉₊, fun U hU ↦ by
    simp [dirCost, forcedPart, sum_mul, mul_sum, (filter ..).sum_comm, mul_assoc,
      D.primeSum_eq_sum_localAsk hU, (D.le_of_hasLogBound : D.nominalWeight _ ≤ D.a)]
    have hcapU := g ((Finset.range U).filter Nat.Prime)
      (fun l hl ↦ (Finset.mem_filter.mp hl).2)
    grw [hcapU] <;> first | exact le_rfl | (ring_nf <;> exact le_rfl) | linarith⟩⟩).mono
    (by simp [dirCost, Finset.sum_sub_distrib] <;> ring_nf <;> exact le_rfl)
    fun ι ↦ ?_
  have := @ratio_ne_zero_and_real
  have := @NeZero.ne ℕ
  simp [ratio_eq_intAlgPart_div H, Pair.intAlgPart, denomBound, twist_one_spec, field, *]
  repeat grw [norm_natCast_le_one]; simp
  intro ϑ; let b := (lValueData H ϑ).auxPair.b / (lValueData H₂.2 ϑ).auxPair.b
  obtain ⟨α, x₀, hα, hd⟩ :=
    hd (D.𝔪 ϑ 1 false) (pow_one D.piGBar ▸ D.ideal_untwistedModulus_eq_span) _
  obtain ⟨z, ψ, hr⟩ := exists_twisted_classSum_ge (D.levelPlaces ϑ).chosenPlace _
    (D.finite_isChosen.mem_toFinset.2 ·.2.2.1) ιₚ (modKernel (stdSpace ..) (stdSpace ..) 1 b _
    (Pi.single x₀ 1) (.monomial α 1) ⟨1, ·⟩ 1) le_rfl le_rfl A
  obtain ⟨ψ₃, ψ₁, hψ, h⟩ := exists_factorisation_le ιₚ e ψ
  refine (exists_test_form_inner_kernelForm (H₁ ψ₁) H₂ (H₃ ψ₃) (b := b / ψ.1.1) hE ϑ (o.1 l) x₀ hα
    (by simp [b, AuxPair.b, ← hψ, c₁, c₃, twist_one_spec, div_div, mul_assoc])).imp fun Ξ ⟨E, T⟩ ↦
    ⟨T, ?_⟩
  have n : stdClassSum (lValueData H ϑ).chosenLevel 1 =
    (N : ℂ) := show stdClassSum D.chosenLevel 1 = _ by simp [classSum, A, N]; rfl
  simp [MvPowerSeries.coeff_apply, Space.jetSeries_apply, modKernel, pairTheta, pairWeil, modDatum,
    n] at hd hr E
  grw [hd, hr, h, ratio_eq_intAlgPart_div H₂.2, Pair.trivialLift, inner_smul_right,
    ← inner_conj_symm, inner_trivialLift _ z]
  simp [map_classSum, hα, theta_eq_inner_kernelForm, division_def, ← mul_classSum, ← classSum_mul,
    α.degree_eq_sum, sum_prod_type, eq_div_of_mul_eq (by simp [N]) (E _)]
  field_simp [t0]
  ring_nf; rfl

set_option maxHeartbeats 12000000 in
lemma linked_heightLe_inv_heckeValueProd_div {θ} {γ : ℕ → ℝ} {R : ℝ}
    (fit : SharpCrystalline.FitFamilyAtBudget D γ θ)
    (cap : ∀ T : Finset ℕ, (∀ l ∈ T, l.Prime) → T.sum γ ≤ R) j :
  HeightLe (10 * D.m * D.x ^ 999 + D.k * (linkedRankOneCost D + 2 * D.x ^ 999 + 2 * jointVArch D + R - D.dirCost)) fun ι ↦ (heckeValueProd j
  ((θ ι).powTwist j) / heckeValueProd j 1)⁻¹ := by
  let hf := fit.toIsFitFamily
  exact hf.heightLe_of_eq_zpow_mul (((HeightLe.prod (s :=
    Ioc (7 * (D.m / 2)) D.heckeCount) fun z _ ↦ linked_heightLe_inv_ratio fit cap j ((linePair j none).lowerPoint
    z) (by simp [IsRankOne, HasLiftRank, Pair.lowerPoint, linePair]; grind [heckeCount, le_m])).mul
    (.prod (s := univ.sigma (Ioc 0 <| Option.elim · (7 * (D.m / 2)) D.eSign)) fun x _ ↦
    hf.3 j ((linePair j x.1).lowerPoint x.2) (x.1.getD 1)
    (by cases x.1 <;> exact omega_zpow_ne_one _ (by simp [Int.natAbs_mul]; grind)))).pow
    2) (by simp [eSign, heckeCount, Even.two_dvd, m_even, k_even]; grind) fun ι n ↦
    ⟨-∑ i, (linePair j i).z ^ 2, by
    simp [heckeValueProd,
      twist_one_spec, ↓lValueProd_eq _ _ ((θ ι).powTwist j).1, ↓_root_.zpow_neg, ↓zpow_natCast,
      Finset.prod_sigma, prod_pow, heckeCount, ← prod_Ioc_consecutive _ zero_le le_self_add, show ∀ s,
      Icc 1 (linePair j s).z = Ioc 0 (s.elim D.heckeCount D.eSign) by rintro ⟨⟩ <;> rfl] at n ⊢
    simp [*, field]; ring!⟩

end Hecke


section Gram
open Module ComplexConjugate Finset Function PolyRep IsAlgClosed LinearMap Matrix NumberField
  AuxPair Real Space LevelPlaces.LevelForm
variable {P} {D : Data P}
set_option maxHeartbeats 12000000 in
lemma linked_heightLe_liftVolume_ratio {θ} {γ₀ : ℕ → ℝ} {R A_G : ℝ}
    (fit : SharpCrystalline.FitFamilyAtBudget D γ₀ θ)
    (cap : ∀ T : Finset ℕ, (∀ l ∈ T, l.Prime) → T.sum γ₀ ≤ R)
    (j : D.LiftIndex) (comparison : JointComparisonAt j A_G) :
  HeightLe (D.rowDim * (linkedLiftCost D R A_G - D.k * D.dirCost)) fun ι ↦
  D.liftVolume 1 j / D.liftVolume (θ ι) j := by
  let O := fit.toIsFitFamily
  let β := γ₀
  have g : ∀ T : Finset ℕ, (∀ l ∈ T, l.Prime) → T.sum β ≤ R := cap
  have g' := (fit.denominator_le j).2
  rw [D.finrank_rows_eq_finrank_goodForms j, liftVolume, show TameChar.pow _ j =
    .one by rw [TameChar.pow]; congr <;> apply one_pow]
  obtain ⟨γ, A, gl, H, ad, sur, tst, int, S⟩ := comparison
  have d ϑ := finrank_range_of_inj (f := D.goodLift ϑ j) (by simp [auxLift_injective])
  replace tst ϑ y :=
    (A.adjoint.map_smul ..).trans congr($(adjoint_comp_eq_conj_smul (ad ϑ)) y).symm ▸ tst ϑ _
  let u (ϑ : D.Twist) := (compressedGramOp (smallHookNumber j) (D.goodLift ϑ j).range (gl ϑ)).det
  have V ϑ : _ * u ϑ = _ := adjoint_comp_eq_conj_smul (ad ϑ) ▸ d ϑ ▸ det_compressedGramOp _
  have T ϑ := right_ne_zero_of_mul ((V ϑ).trans_ne (by simp [H,
    normDet_eq_zero_iff_ker_ne_bot, ← orthogonal_range, range_eq_top.2 sur]))
  have sep ϑ z (h : (gl ϑ).adjoint z.1 = 0) :=
    ker_eq_bot'.1 (equivOfDetNeZero _ (T ϑ)).ker z (by simp [compressedGramOp, h])
  refine O.heightLe_of_eq_zpow_mul (.mul (c := (D.rowDim : ℝ) * (A_G + D.r * R)) (y := fun ι ↦ u ((θ ι).powTwist j) / u 1) ⟨_, _,
    (_ : ℕ) * (D.r * β), T 1, d _ ▸ norm_det_compressedGramOp_arch_le (sep 1)
    (fun | ⟨_, y, rfl⟩ => tst 1 y) rfl S, fun ι ↦ ?_, .of_forall
    fun U ↦ by
      have hcapU := g ((Finset.range U).filter Nat.Prime)
        (fun l hl ↦ (Finset.mem_filter.mp hl).2)
      simp [← mul_sum]; grw [hcapU]; simp [D.finrank_rows_eq_finrank_goodForms j] <;>
        first | exact le_rfl | (ring_nf <;> exact le_rfl)⟩
    ((linked_heightLe_inv_heckeValueProd_div fit cap j).pow _))
    (by simp [linkedLiftCost, D.finrank_rows_eq_finrank_goodForms j] <;> ring_nf <;> exact le_rfl) fun ι
    n ↦ ⟨0, by
    have := div_ne_zero_iff.1 n; simp [← (H _).2, field, div_pow, V 1, *]
    erw [V ((θ ι).powTwist j)]; simp; ring⟩
  exact mul_div_cancel₀ _ (T 1) ▸ d _ ▸ norm_det_compressedGramOp_padic_le (sep _)
    (fun | ⟨_, y, rfl⟩ => tst _ y) ι (int _ · _ · (O.1 ι)) (g' ι).1
end Gram

section Global
open Finset LinearMap Real Submodule LevelPlaces.LevelForm
variable {P} {D : Data P}
set_option maxHeartbeats 12000000 in
lemma linked_heightLe_volume_ratio_sq {θ} {γ : ℕ → ℝ} {R A_G : ℝ}
    (fit : SharpCrystalline.FitFamilyAtBudget D γ θ)
    (cap : ∀ T : Finset ℕ, (∀ l ∈ T, l.Prime) → T.sum γ ≤ R)
    (comparison : ∀ j : D.LiftIndex, JointComparisonAt j A_G) : HeightLe (2 * D.rowDim *
  (D.m * linkedLiftCost D R A_G + D.m^2 * D.t * D.x^999 - D.mainHeight)) fun ι ↦ D.𝔷 (1 : D.MFoldTwist) ^ 2 / D.𝔷 (θ ι) ^ 2 := by
  let o := fit.toIsFitFamily
  -- `vol : 𝔷 ϑ = ‖c ϑ‖ ^ D ∏ⱼ λⱼ ϑ`
  choose c const _ vol using D.volume_iota_eq_prod_liftVolume
  -- each of the `m` lifts has height `D k (log b B₀ - 𝖴)`; `m k B₀ = budget` and `m k 𝖴 = h_main`
  have lifts : HeightLe (D.rowDim * (D.m * linkedLiftCost D R A_G - D.mainHeight))
      (∏ j ∈ Icc 1 D.m, fun ι ↦ D.liftVolume 1 j / D.liftVolume (θ ι) j) := (HeightLe.prod
    fun j h ↦ by exact linked_heightLe_liftVolume_ratio fit cap ⟨j, mem_Icc.1 h⟩ (comparison ⟨j, mem_Icc.1 h⟩)).mono
    (by simp [mainHeight] <;> ring_nf <;> exact le_rfl) fun _ ↦ le_rfl
  -- the constants have height `2 m² t x ^ 999`
  have consts : HeightLe (2 * (D.m : ℝ)^2 * D.t * D.x^999) fun ι ↦ (‖c (θ ι) / c 1‖ ^ 2 :)⁻¹ :=
    (const θ o).mono (by push_cast; ring_nf <;> exact le_rfl) fun _ ↦ le_rfl
  exact ((lifts.pow 2).mul (consts.pow D.rowDim)).mono (by ring_nf <;> exact le_rfl) fun ι ↦
    (congrArg (‖ι.2 ·‖) (by simp [vol, mul_pow, div_pow, ← pow_mul]; ring)).le

theorem linked_integral_forms_long {n} {y : Fin n → _} {δ V}
    (i : LinearIndependent ℂ y) (hn : (1 - 4 / D.b^2)*D.rowDim ≤ n)
    (I : D.IndexLe y δ) (hV : ∀ σ, covolumeSq (D.Θ 1 ∘ y) σ ≤ exp V)
    {θ} {γ : ℕ → ℝ} {R A_G : ℝ}
    (fit : FitFamilyAtBudget D γ θ)
    (cap : ∀ T : Finset ℕ, (∀ l ∈ T, l.Prime) → T.sum γ ≤ R)
    (comparison : ∀ j : D.LiftIndex, JointComparisonAt j A_G) :
    D.rowDim * (D.mainHeight - linkedTheoremCCost D R A_G) ≤ V + 2*δ := by
  obtain ⟨_, _, Z⟩ := D.volume_iota_eq_prod_liftVolume
  have formula : 0 ≤ 2 * (V + 2*δ + D.rowDim*D.b) +
      2 * D.rowDim * (D.m * linkedLiftCost D R A_G +
        D.m^2 * D.t * D.x^999 - D.mainHeight) :=
    ((((heightLe_volume_rows i hn I hV fit.toIsFitFamily).pow 2).mul
      (linked_heightLe_volume_ratio_sq fit cap comparison)).mono le_rfl
      (by simp [field]; simp [(Z _).1])).nonneg
  unfold linkedTheoremCCost
  linarith only [formula]


-- The global section above remains open.
set_option maxHeartbeats 12000000 in
theorem linked_star_from_split_family {θ} {γ : ℕ → ℝ} {R A_G L K : ℝ}
    (fit : FitFamilyAtBudget D γ θ)
    (cap : ∀ T : Finset ℕ, (∀ l ∈ T, l.Prime) → T.sum γ ≤ R)
    (comparison : ∀ j : D.LiftIndex, JointComparisonAt j A_G)
    (hL : 0 ≤ L)
    (forms : ∃ n, ∃ y : Fin n → _, LinearIndependent ℂ y ∧
      (1 - 4 / D.b^2)*D.rowDim ≤ n ∧
      (∃ δ ≤ 5*D.rowDim*log (1+D.b^2)*K, D.IndexLe y δ) ∧
      ∀ σ, covolumeSq (D.Θ 1 ∘ y) σ ≤
        exp (n*(D.mainHeight-D.m*D.remainder+L))) :
    D.m * D.remainder ≤ linkedTheoremCCost D R A_G +
      L + 4*D.x^99 + 10*log (1+D.b^2)*K := by
  obtain ⟨n,y,i,big,⟨δ,index,I⟩,short⟩ := forms
  have d0 : (0 : ℝ) < D.rowDim := mod_cast D.finrank_rows_ne_zero.pos
  set d := (D.rowDim : ℝ)
  set h := D.mainHeight - D.m * D.remainder + L with def_h
  have crude : -h ≤ D.b^2 * D.x^99 := by
    grw [def_h, ← abs_mainHeight_add_remainder_le, ← neg_le_abs, ← le_abs_self,
      ← hL]
    simp
  have both : d*(D.mainHeight-linkedTheoremCCost D R A_G) ≤
      d*(D.mainHeight-D.m*D.remainder+L+4*D.x^99+
        10*log (1+D.b^2)*K) := calc
    _ ≤ d*h+(d-n)*(-h)+2*δ :=
      (linked_integral_forms_long i big I short fit cap comparison).trans_eq (by ring)
    _ ≤ d*h+4/D.b^2*d*(D.b^2*D.x^99)+2*(5*d*log (1+D.b^2)*K) := by
      grw [crude,index,show d-n ≤ 4/D.b^2*d by linarith]
      exact sub_nonneg.2 (mod_cast Fintype.card_fin n ▸ i.fintype_card_le_finrank : (n : ℝ) ≤ D.rowDim)
    _ = _ := by rw [def_h]; field [exp_ne_zero]
  linarith [le_of_mul_le_mul_left both d0]



end Global

section Family
open Data Finset Module Parameters Real Stirling Submodule LevelPlaces.LevelForm
variable {P}
theorem linked_split_fact_star (D : Data P) (A : Finset ℕ)
    (hA : ∀ p ∈ A, p.Prime) {KA KI Ls Ll : ℝ}
    (capA : ∀ U : Finset ℕ, ∑ p ∈ U, D.allowedLoss p * log p ≤ KA)
    (capI : ∀ U : Finset ℕ, ∑ p ∈ U, D.splitIndexLoss p * log p ≤ KI)
    (shortCap : span ℂ {φ : D.ramifiedColumns | IsShort (exp Ls) φ.1.1} = ⊤)
    (levelCap : D.heightPerRow ≤ D.mainHeight - D.m * D.remainder + Ll)
    (hLs : 0 ≤ Ls) (hLl : 0 ≤ Ll) :
    D.m * D.remainder ≤
      linkedTheoremCCost D (factRowCap D - A.sum (fun p ↦ 4*(D.f : ℝ)*
        ((_root_.loss D p : ℝ)-(certifiedLoss D p : ℝ))*log (p : ℝ)))
        (2*(D.r*D.B₀)) + splitLengthCost D KA Ls Ll + 4*D.x^99 +
        10*log (1+D.b^2)*KI := by
  obtain ⟨θ,fit⟩ := exists_fitFamily_certified_budget D
  have hKA : 0 ≤ KA := by simpa using capA ∅
  have hb : 0 ≤ D.budget := (HasLogBound.pos D).le
  exact linked_star_from_split_family fit
    (fun U hU ↦ certified_fact_budget_subtract D A U hA hU)
    (fun j ↦ jointComparison_original j)
    (by unfold splitLengthCost; positivity)
    (joint_split_exists_family D capA capI shortCap levelCap)

end Family

set_option maxHeartbeats 12000000 in
theorem linked_split_explicit_star {P} (D : Data P) (A : Finset ℕ)
    (hA : ∀ p ∈ A, p.Prime) :
    D.m * D.remainder ≤
      linkedTheoremCCost D (factRowCap D - A.sum (fun p ↦ 4*(D.f : ℝ)*
        ((_root_.loss D p : ℝ)-(certifiedLoss D p : ℝ))*log (p : ℝ)))
        (2*(D.r*D.B₀)) +
      splitLengthCost D (splitGaugeCap D) (splitShortCost D) (splitLevelCost D) +
      4*D.x^99 + 10*log (1+D.b^2)*splitIndexCap D := by
  exact linked_split_fact_star D A hA (splitGaugeCap_bound D) (splitIndexCap_bound D)
    (span_short_ramifiedColumns_split D) (heightPerRow_split_le D)
    (splitShortCost_nonneg D) (by unfold splitLevelCost; exact le_max_left _ _)


open Parameters

noncomputable def linkedGlobalCost {P} (D : Data P) (A : Finset ℕ) : ℝ :=
  linkedTheoremCCost D (factRowCap D - A.sum (fun p ↦ 4*(D.f : ℝ)*
    ((_root_.loss D p : ℝ)-(certifiedLoss D p : ℝ))*log (p : ℝ)))
    (2*(D.r*D.B₀)) +
  splitLengthCost D (splitGaugeCap D) (splitShortCost D) (splitLevelCost D) +
  4*D.x^99 + 10*log (1+D.b^2)*splitIndexCap D

set_option maxHeartbeats 12000000 in
lemma linked_primeError_from_window {P} (D : Data P) (A : Finset ℕ)
    (hA : ∀ p ∈ A, p.Prime) (hT : 0 < (#D.thick : ℝ)) {η : ℝ}
    (w : primeError P.d P.N₀ D.x₁ - towerDeg D.s / (#D.thick : ℝ) *
      primeError P.d 1 D.x₁ ≤ η) :
    primeError P.d P.N₀ D.x ≤ linkedGlobalCost D A / D.m / D.a / #D.thick + η := by
  have hglobal : D.m * D.remainder ≤ linkedGlobalCost D A :=
    linked_split_explicit_star D A hA
  calc
    primeError P.d P.N₀ D.x = D.m * D.remainder / D.m / D.a / #D.thick +
      (primeError P.d P.N₀ D.x₁ - towerDeg D.s / #D.thick * primeError P.d 1 D.x₁) := by
      simp [remainder_eq, tops, card_placeClass_eq, field, HasLogBound.pos D, ne_of_gt, hT]
    _ ≤ _ := by grw [hglobal, w]



/-- Exact interaction between the already certified row saving and the
rank-one height saving; the rest of the split endpoint is unchanged. -/
theorem linked_exact_joint_saving {P} (D : Data P) (R Δ A_G : ℝ) :
    jointTheoremCCost D R A_G - linkedTheoremCCost D (R - Δ) A_G =
      D.m * D.k * (D.B₀ - linkedRankOneCost D) + D.m * (D.r + D.k) * Δ := by
  unfold jointTheoremCCost jointLiftCost linkedTheoremCCost linkedLiftCost
  ring

end SharpCrystalline
