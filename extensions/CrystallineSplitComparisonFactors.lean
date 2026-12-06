import New.Selmer.CrystallineSplitEnvelopeConcrete

/-! Exact explicit comparison budgets, extracted from the successful
trace audit 47687500566. No stronger class-count theorem is required.
The original witness and all comparison identities are retained.
Candidate until kernel and axiom checks pass. -/
noncomputable section

namespace Data
open Real

noncomputable def comparisonLineBudget {P} (D : Data P) : ℝ :=
  4 * log (D.chosenGroupOrder : ℝ) + 4 * D.x^30 + 6 * D.x₁ +
  72 * (D.f : ℝ) * (D.m : ℝ)^2 * log (D.gProd : ℝ) +
  465 * (D.m : ℝ) * D.f * ((D.b₁ : ℝ) + D.b₂ + D.h + (D.m : ℝ)*D.h) *
    log (D.gProd : ℝ)

noncomputable def comparisonGlueBudget {P} (D : Data P) : ℝ :=
  let Z : ℝ := (D.f : ℝ) * (6 * (D.r : ℝ))^2 * D.h
  let W : ℝ := (D.b₁ : ℝ) + D.b₂ + D.h + (D.m : ℝ)*D.h
  3*Z^2 + 2*(3*(D.m : ℝ)*D.f*W + Z)*log (D.gProd : ℝ) +
    7*D.b + 24*(D.m : ℝ)*D.f*((D.r : ℝ)+9*D.m+1)*log (D.gProd : ℝ) +
    4*(D.f : ℝ)*D.h₂*D.m*(6*(D.m : ℝ)+1) + 2*log (D.chosenGroupOrder : ℝ)

end Data

section Line
open RingHom ComplexConjugate Finset Fintype Ideal Matrix MvPolynomial NeZero Real Sum
variable {P} {D : Data P} (j : D.LiftIndex)
set_option maxHeartbeats 16000000 in
lemma Data.lineMultiplier_integral_and_small_factors : ∃ c ≠ (0 : ℂ), ∀ i ϑ h, let y := star (c •
    lineMultiplier ϑ j i h); (∀ p [Fact p.Prime] [PadicPlace p], p.Coprime ϑ.levelNorm →
    weylGauge _ 0 h y ≤ 1) ∧ (ϑ.Q = ∅ → ∀ φ : ℂ ≃+* ℂ, weylNormSq (φ ∘ y) ≤ .exp D.comparisonLineBudget) := by
  have ⟨n, d, H, H₀, H₁, hQ⟩ := exists_denom_linePolyCoords j
  grw [(card_detIndex j _).2, sum_const, smul_eq_mul] at d; have g :=
    d.trans (D.nat_le_of_hasLogBound (B := D.gProd))
  obtain ⟨⟨c₀, _, K₀⟩, ⟨c₁, _, K₁⟩, ⟨c₂, _, K₂⟩, c, _, E⟩ := exists_modKernel_integral_bound
    (Fin D.m) D.CarrierIndex D 0, exists_modKernel_integral_bound (Fin j) (BigIndex j) D 0,
    exists_modKernel_integral_bound (LPlusIndex j) (BigIndex j) D n,
    exists_modKernel_neg_left (stdSpace D.E (Fin j)) (stdSpace _ (BigIndex j))
  use D.chosenGroupOrder * D.chosenGroupOrder * c₂ * H * c₀ * conj c₁ *
    c, by simp [ne]; grind [norm_zero]
  intro ⟨u, i⟩ ϑ h Y
  obtain ⟨⟨hL, hY⟩, e⟩ := (Space.exists_short_basis_stdSpace P.cycloConductor_mem_different
    i.1.out).choose_spec, let b := (@hasWeight_liftChar _ D ϑ j).mul_upsilonU1_pow (bigCharExp
      j); PProd.mk b (b.inv.mul_upsilonU1_pow (.card (BigIndex j)))
  specialize K₀ (unitModulus _) ϑ.levelNorm 1 (twistedChi_hasWeight ϑ j) .one ⟨⟩ (by simp) 1
  specialize K₁ _ ϑ.levelNorm (conj ∘ Pi.single (inclMatrix _ (inl ∘ inr ∘ inl)) 1 <|
    (D.𝔪 ϑ 2).normNegOne • ·) .one e.2 norm_mul_gProd_pow_mem_modulus (by simp [apply_ite]) 1 1
  specialize K₂ _ _ (lPlusDatum ϑ j u) e.1 e.1 norm_mul_gProd_pow_mem_modulus fun _ ↦
    ite_mem.2 ⟨fun _ ↦ sum_mem fun _ _ _ _ _ ι ↦ ((ι.compAddChar _).norm_apply _).le, by simp⟩
  rw [(?_ : Y = (D.chosenGroupOrder * (D.chosenGroupOrder * 1) : ℂ) • stdClassSum
    (Kf D.E D.CarrierIndex) fun w ↦ stdClassSum (Kf D.E (Fin D.m)) fun v ↦ star
    ((_ * conj _ : ℂ) • c₂ • modKernelBilin _ _ _ _ _ (1, _) (1, h) _ ∘ (H • linePolyCoords j i)))]
  use fun p _ _ hp ↦ ?_, fun _ φ ↦ let σ := starRingAut.trans φ; by
    grw (transparency := default) [weylNormSq_comp_smul, (sqrt_le_iff.1 (sqrt_weylNormSq_classSum_le
      φ fun u ↦ sqrt_weylNormSq_classSum_le _ fun v ↦ sqrt_weylNormSq_le_of_dual σ fun w k ↦ by
    simp_rw [dotProduct_smul, dotProduct, Function.comp, ← smul_eq_mul (w _), ← map_smul, ← map_sum]
    rw [smul_eq_mul, map_mul, map_mul]
    refine norm_mul_le_of_le (norm_mul_le_of_le ((K₀ v u ?_).2 ?_ ?_ ?_ ?_ _ 1 1 ?_ ?_) ((K₁ h
      ?_).2 ?_ ?_ ?_ ?_ (starRingAut.trans σ) 1 1 ?_ ?_)) ((K₂ _ _ _ ?_).2 ?_ ?_ g ?_ σ _ _ (fun σ
      _ ↦ by rw [lPlusDatum]; split; simpa using! norm_sum_le_of_le univ fun _ _ ↦
      ((σ.toRingHom.compAddChar _).norm_apply _).le; simp) fun z hz ↦ by
      specialize k ((H : ℂ) • eval z ∘ linePolyCoords j i); grw (transparency :=
        default) [weylNormSq_comp_smul, (weylNormSq_linePolyCoords_le j _ _ σ z).2 ⟨fun τ a b ↦
        (hY (.comp σ (Φ τ)) ..).trans (by simpa using D.le_of_hasLogBound), hz⟩, (card_detIndex j
        _).2] at k; simpa [dotProduct] using k; use D.le_of_hasLogBound) <;> simp +contextual
      [smul_sum, smul_comm (_ ^ n), -aeval_eq_bind₁, apply_ite, *,
      -zsmul_eq_mul, ↓card_rowIndex] <;> clear * - <;> grind)).2]
    clear * - g d H₀ H₁; repeat grw [D.card_stdClasses_le_exp principalLevel_le_Kf]
    grw [H₁, g, card_eq_nat_card, card_GL_le, Modulus.card_resRing_le
      (levelModulus_ideal_le norm_mul_gProd_pow_mem_modulus), ← le_exp_of_log_le]
    all_goals simp [log_mul, ne, log_sqrt, pos, sqrt_eq_zero', ← pow_mul, twist_one_spec]
    grw [d]
    unfold Data.comparisonLineBudget
    simp only [Finset.card_univ, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    change _ ≤ _
    ring_nf <;> rfl
  swap; ext l; simp [Y, -Pi.single_apply, inv_mul_cancel_comm, ← Pi.evalAlgHom_apply ℂ _ l (_ • _),
    lineMultiplier, bigChar, E, carrierXi, mul_classSum,
    map_classSum, ↓← Int.cast_smul_eq_zsmul ℂ H, modKernelI]; ac_rfl
  iterate 2 apply weylGauge_classSum_le_one _ (card_classAut_dvd_chosenGroupOrder (by simpa using
    D.nat_le_of_hasLogBound) le_rfl); intro
  rename_i w _; let ι := ιₚ.comp conj
  choose γ hγ _ using fun {n} [Fintype n] ↦ (exists_mul_mem_integralAbove p · 1 (stdSpace D.E n))
  erw [one_smul, star_smul, weylGauge_smul]; use mul_le_one₀ (by
    simpa [modKernel_embFin_mul (twistedChi_hasWeight ..) .one, by simpa using
      (modKernel_embFin_mul (L := Fin j) .one e.2 · · 1 1 (γ h)
      1)] using! norm_mul_le_of_le (@(K₀ _ _ (by simp)).1 p _ ⟨ι⟩ hp (hγ _) (hγ _)
    (by simp)) ((K₁ _ (by simp)).1 _ hp (by simp) (hγ h) (by simp))) (norm_nonneg _) ?_
  erw [← (?_ : (stdSpace ..).weightRep _ 0 _⁻¹ _ = star _), ← weylGauge_embFin,
    Representation.self_inv_apply, weylGauge_le_one_iff _ (hγ _)]
  use fun l ↦ @(K₂ _ _ _ (hQ i (D.shortRows i * (γ _).1.1ᵀ) l).1).1 p _ ⟨ι⟩ hp
    (sum_mem_integralAbove 1 1 (by simp) (sum_mem_integralAbove _ _ (hγ i.1.out) (hγ w))) (hγ h)
    ((hQ ..).2 _ fun τ x y ↦ let σ := ι.comp (Φ τ); by simpa [← Matrix.map_mul,
      shortRows, ← transpose_mul, mul_assoc, Function.comp_def] using! ((adeleExtension_mem_intGL σ
      (hγ i.1.out)).isIntMatrix.mul (N :=
      .map _ (adeleExtension σ)) (norm_adeleExtension_le_one _ <| hL · ·) y x))
  apply star_injective ((map_weightRep conj ..).trans _); ext
  simp [weylRep, mulVec_eq_sum, RingHom.comp, @starRingEnd_apply D.E, ← modKernelBilin_apply,
    -zsmul_eq_mul, mul_left_comm _ c₂, ← mul_sum, ← smul_sum, -coe_units_inv]
  simp_rw [← smul_eq_mul (schur ..), ← map_smul, ← map_sum]
  congr 2; apply (modKernel_embFin_mul e.1 e.1 ..).trans
  erw [twoSidedSubst_firstColsCoord _ _
    (.trans (congrArg _ (congrArg _ ?_)) (twoSidedSubst_stackedDetProd _ (detRows j i) ..))]
  simp [← modKernelBilin_apply, ← map_det, mul_pow, ← card_detIndex_add_bigCharExp,
    add_assoc, -card_sum, ← mapMatrix_apply]
  field_simp [prod_ne_zero_iff]
  ext τ (k | k) x (y | y | y | y) <;> simp [U.sum, detRows, mul_apply,
    inclMatrix] <;> split <;> simp [eq_comm]

end Line

section Comparison
open Finset Real ComplexConjugate Data WeilData Submodule Function.Embedding MeasureTheory LinearMap
  Fintype LevelPlaces AuxPair
variable {P} {D : Data P} (j : D.LiftIndex)
seal Subgroup.one levelSpace weylGauge
variable (ϑ : D.Twist)
def lineScale_factors := Classical.indefiniteDescription _ (lineMultiplier_integral_and_small_factors j)

attribute [local simp] apply_eq_evalForm map_classSum levelOf_le_Kf classSum
attribute [-simp] star_smul sum_ite_irrel ite_smul Sum.elim_inl isUnit_map_iff

set_option backward.isDefEq.respectTransparency false in
/-- The linear map sending a table ζ to g^loss ∑_{(i,c)} of the class sum over h, level
`rowFixingLevel`, of the point forms `DividedSplitting.productForm` of conj(β₁·yQ_i(h))·ζ(i, c)
(β₁ = `lineScale_factors`, yQ_i = `Data.lineMultiplier` ϑ j i, g = `Data.gProd`, loss =
`DividedSplitting.loss`) at
(h, c). -/
@[simps -isSimp] def comparisonForm_factors : Tables j →ₗ[ℂ] (D.auxPair ϑ j).FormV where
  toFun ζ := (D.gProd ^ (splittingV j ϑ).loss : ℂ) • ∑ b, stdClassSum (rowFixingLevel _ ((splittingV
    j ϑ).stackOverGenScalar b.1.1) (splittingV j ϑ).fixedEmb) fun h ↦ (splittingV j ϑ).productForm
    (glueLattice j ϑ b.1) (h, b.2.out) (star ((lineScale_factors j).1 • lineMultiplier ϑ j b.1 h)) (ζ b)
  map_add' := by simp [↓classAut_rowFixingLevel_eq_bot]
  map_smul' a := by simp [↓classAut_rowFixingLevel_eq_bot, smul_comm a, ← smul_sum]

/-- Let β₁ = `lineScale_factors`, β_L = `DividedLattice.weilScalar`, yQ_i = `Data.lineMultiplier` ϑ j i.
If F♮_i = κ·`cosetKernelSum` of the vectors yQ_i for all choices i, then for good F: κ̄⟨F,
(θ_j^*)^† gl ζ⟩ = #Γ·g^loss·conj(β₁)·∑_i conj(β_{L_i}) ∫ conj(F F♮_i)·θo(ζ(i, ·)), with
L_i = `glueLattice`, gl = `comparisonForm_factors`, Γ the r×r matrices mod ϖ² congruent to 1 mod ϖ. -/
lemma inner_adjoint_comparisonForm_factors {κ} (e : ∀ i g, D.fNatural j i g =
  κ * cosetKernelSum _ (bigChar ϑ j) ((splittingV j ϑ).stackOverGenScalar i.1)
  (.trans inl inl) (lineMultiplier ϑ j i) g) F ζ : conj κ * inner ℂ F ((D.goodLift ϑ j).adjoint
  (comparisonForm_factors j ϑ ζ)) = Nat.card (splittingV j 1).congruenceGroup * D.gProd ^
  (splittingV j 1).loss * conj (lineScale_factors j).1 * ∑ i, conj (glueLattice j 1 i).1.weilScalar *
  ∫ g, conj (F.1.1 g * D.fNatural j i g) * tableTheta j (ζ ⟨i, ·⟩) g ∂(D.spaceW j).quotMeasure := by
  obtain _ := rank_bounds_card_bigIndex j, D.card_V, D.m_eq_two_mul_varrho_add_two
  let V := splittingV j 1
  have k b h Q := star_mul' (_ * D.fNatural j b) _ ▸ star_mem_rapidOfLevel
    (mul_modKernel_mem_rapidOfLevel (T := stdSpace _ D.SmallIndex) (a := (untwistedAuxPair j).a)
    D.ideal_untwistedModulus_eq_span (hb := hasWeight_upsilonU1_zpow (D.m / 2 - j))
    (mul_fNatural_mem_rapidOfLevel_and_hol F b).1 (Pi.single (inclMatrix _ inl) 1) Q (1, h))
  have i Y := Space.mem_levelSpace_formRep_iff.1 F.1.2 _ (mem_levelOf.2 ⟨(liftMod _).2,
    funext (V.reduceAt_liftMod_congruenceGroup Y)⟩)
  have R (x : (_ × _) × V.congruenceGroup) := (k x.1.1 x.1.2.out
    (letterPoly (D.signsW j) (untwistedAuxPair j).ord (-1) _ (star (ζ x.1)))).1.elim fun A r ↦
    (Space.integral_comp_mul_right (liftMod x.2.1) A.2 A.1).imp_right (·.2 (r.integrable A.1))
  erw [adjoint_inner_right, inner_auxLift, ← integral_const_mul]
  refine (congrArg _ (funext fun g ↦ ?_)).trans ((integral_finsetSum univ fun x _ ↦
    (R x).2.const_mul
    (D.gProd ^ V.loss * conj ((glueLattice j 1 x.1.1).1.weilScalar * lineScale_factors j))).trans ?_)
  erw [comparisonForm_factors_apply, map_smul, map_sum, Pi.smul_apply, Finset.sum_apply,
    funext fun _ ↦ DividedSplitting.theta_stdClassSum_productForm _ (glueLattice j ϑ _).2 ..]
  simp [*, mul_assoc, mul_sum, ← sum_prod_type', mul_left_comm (conj (F.1.1 _)),
    mul_left_comm _ (conj κ)]
  rfl
  simp [bigChar, bigCharExp, rankTwist, mul_assoc, ← zpow_natCast, ← zpow_add, *]; congr; omega
  simp [↓R, ↓integral_const_mul, @sum_prod_type _ _ V.congruenceGroup,
    @sum_prod_type _ _ D.SmallClasses, ← mul_sum, mul_assoc, mul_left_comm _ (conj (lineScale_factors j).1)]
  left; congr!
  simpa [tableTheta, mul_assoc] using! (integral_mul_sum_const_mul (c := 1) fun _ ↦ k ..).symm

/-- Let p be prime to the norm N(Q) of the twist ϑ and φ a p-adic place. If each conj ζ(a) is
integral (`weylGauge` ≤ 1) at its class representative for φ∘conj, then the form `comparisonForm_factors` ζ
is integral at φ. -/
lemma comparisonForm_mem_integralForms_factors ζ p [Fact p.Prime] (φ : PadicPlace p) (q : p.Coprime
  ϑ.levelNorm) (hζ : ∀ a, weylGauge (ι := ⟨φ.ιₚ.comp conj⟩) _ 0 a.2.out (star (ζ a)) ≤ 1) :
  comparisonForm_factors j ϑ ζ ∈ LevelForm.integralForms φ := by
  simp_rw [comparisonForm_factors_apply, classSum, finsum_eq_sum_of_fintype, smul_sum]
  refine sum_mem fun b _ ↦ sum_mem fun _ _ _ ↦ ?_
  simp [↓classAut_rowFixingLevel_eq_bot j ϑ b.1.1]
  grw (transparency := default) [weylGauge_smul, weylGauge_deltaForm_le isOfFinOrder_level_char,
    weylGauge_mul, (splittingV j ϑ).weylGauge_cartanProduct_le (M := D.gProd)
    (D.ideal_untwistedModulus_eq_span.ge (by simp [← piGBar_mul_star, Ideal.mul_mem_right]))
    (glueLattice ..).2, ((lineScale_factors j).2.2
    ..).1 _ q, hζ] <;> simp [Kf_le_localLevel _, mul_inv_le_one]; simp [weylGauge]

/-- At the trivial twist, for every table ζ and automorphism σ of ℂ: 𝖧·‖gl ζ‖²_σ ≤ exp(2rB₀)·∑_a
‖σζ_a‖², with 𝖧 the hook number (`hookNumber`) of the weight of the table vectors on V° and
gl = `comparisonForm_factors`. -/
lemma normSqAt_comparisonForm_le_factors ζ σ : smallHookNumber j * (comparisonForm_factors j 1 ζ).normSqAt σ ≤
  exp (D.comparisonGlueBudget + D.comparisonLineBudget) * ∑ a, weylNormSq (σ ∘ ζ a) := by
  rw [exp_add, mul_assoc]; set S := exp _ * Finset.sum ..
  obtain ⟨_, M, g, this⟩ := (by simp [S, exp_pos, Finset.sum_nonneg] : 0 ≤ S),
    NeZero.pos D.chosenGroupOrder, NeZero.pos D.gProd, rank_bounds_card_bigIndex j
  have hm τ i : (untwistedAuxPair j).colsMinus τ i ≤
    D.h := by grind [add_mul, auxPair, rowParameter]
  have c {n} [Fintype n] {K} (h : principalLevel n (D.piGBar ^ 2) ≤ K) hn :=
    (D.card_stdClasses_le_exp_mul_log (D.gProd ^ 2) hn ((principalLevel_le_of_dvd
    (by simp [← piGBar_mul_star])).trans h)).trans (exp_le_exp.2 (D.le_of_hasLogBound (G := D.b)))
  simp [comparisonForm_factors_apply, LevelForm.normSqAt, ← mul_classSum, -classSum]
  grw [← exp_log (Int.cast_pos.2 hookNumber_pos), classSum_le_card_mul_sq fun _ ↦
    (sqrt_weylNormSq_sum_le ..).trans (sum_le_card_nsmul _ _ _ fun _ _ ↦
    (sqrt_weylNormSq_classSum_le σ (B := √(D.chosenGroupOrder ^ 2 * S)) fun _ ↦
    sqrt_le_sqrt ?_).trans (by grw [c (by
    with_unfolding_all use Modulus.principalLevel_le_levelOfSubgroup
                         (D.ideal_untwistedModulus_eq_span.ge (by simp))) (by lia)]))]
  simp (disch := positivity) only [card_univ, card_eq_nat_card,
    Nat.card_prod, Matrix, Nat.card_fun, nsmul_eq_mul, Nat.cast_mul, mul_pow, sq_sqrt, ← mul_assoc]
  grw [c (principalLevel_le_levelOf (Sum.rec (Ideal.pow_mem_of_mem _ ·.2.2.1 2 two_pos) nofun)),
    c le_rfl,
    c le_rfl, Modulus.card_resRing_le (levelModulus_ideal_le norm_mul_gProd_pow_mem_modulus),
    DividedSplitting.loss, (card_detIndex j _).elim (·.ge.trans), hm, hookNumber_le (sum_le_sum
    fun _ _ ↦ sum_le_sum fun _ e ↦ mul_le_mul' (mem_range_le e) (hm ..)), ← le_exp_of_log_le]
  simp (disch := positivity) [log_mul, this, twist_one_spec, add_assoc]
  grw +useKAbstract [@log_le_self (_ + _), @log_le_self (_ * _), ← sq, Nat.sub_sub, Nat.sub_sub,
    reducedHalfGap, Nat.sub_le, Nat.sub_le]
  · unfold Data.comparisonGlueBudget
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    ring_nf <;> rfl
  all_goals first | positivity | simp [*, twist_one_spec] <;> lia
  simp [DividedSplitting.productForm]
  grw (transparency := default) [weylNormSq_deltaForm_le isOfFinOrder_level_char, map_cartanProduct
    (f := σ.toRingHom), weylNormSq_cartanProduct, ((lineScale_factors j).2.2 ..).2 rfl, single_le_sum (f :=
    (weylNormSq <| σ ∘ ζ ·)) (by simp), Nat.le_of_dvd M (card_classAut_dvd_chosenGroupOrder ..)] <;>
    simp [this, (splittingV j 1).low, HasColumnsBelow]; lia

set_option backward.isDefEq.respectTransparency false in
/-- If Ξ is a good form on V_j, killed by the Hecke polynomial at a split place w off the level,
evaluated at `AuxPair.testValue` w, and
orthogonal to the lifts of good forms, then the functions θ°ζ_i (`Data.tableTheta`) of the table
ζ = gl* Ξ, gl = `comparisonForm_factors`, all vanish. -/
lemma tableTheta_adjoint_eq_zero_factors {w} {hw : _ ≠ w} {hS Ξ} (h : Ξ ∈ (groupAlgAction _ D.e₀).range ⊓
  ((D.auxPair ϑ j).heckePolyOnForms hw hS ((D.auxPair ϑ j).testValue w)).ker ⊓
  (D.goodLift ϑ j).rangeᗮ) i g : tableTheta j ((comparisonForm_factors j ϑ).adjoint Ξ ⟨i, ·⟩) g = 0 := by
  obtain ⟨⟨⟨x, a⟩, z⟩, N, _⟩ := h, rank_bounds_card_bigIndex j, D.card_V
  have H := (splittingV j ϑ).stdClassSum_inner_productForm_eq_zero (D.fitsParams_auxPair _ j)
    ((liftTamePart_eq_of_mem_Q ..).trans_ne <| ϑ.psi_ne_one _ ·.2) (fun i _ h ↦ range_le_ker_iff.2
    ((map_mul ..).symm.trans (by erw [D.reflectionSum_mul_e₀ i (D.omega_zpow_mul_pow_eq_one j (ϑ.1.5
    _ fun h ↦ (D.levelNorm_mem_and_notMem_of_mem_Q ϑ (.inl h)).2.1 i.2.2.1)) h rfl, map_zero])) x)
    (by rw [← (exists_theta_to_principalForms ..).choose_spec j.2,
    inner_self_eq_zero.1 ((adjoint_inner_left ..).symm.trans ((D.isCentralProj_e₀.1.map
    _).mem_range_iff.1 x ▸ (innerAt_groupAlgAction _ D.isCentralProj_e₀ ..).symm.trans (z _ ⟨⟨_, _,
    rfl⟩, groupAlgAction_auxLift ..⟩)))]; rfl) a (by omega) D.ideal_untwistedModulus_eq_span
  simp [↓D.classAut_eq_bot_of_le_chosenLevel (n :=
    D.SmallIndex) (D.principalLevel_le_chosenLevel ⟨_, sq _⟩) (by simp [N]; omega)] at H
  refine .trans ?_ ((adjoint_inner_right (comparisonForm_factors j ϑ) (.toLp 2 fun b ↦
    ite (b.1 = i) (star ∘ kernelVector (untwistedAuxPair j) (upsilonU1 ^ (D.m / 2 - j : ℤ))
    (D.untwistedModulus 2) (Pi.single (inclMatrix _ .inl) 1) _ g b.2.out) 0) Ξ).trans ?_)
  · rw [PiLp.inner_apply, sum_prod_type, Fintype.sum_eq_single i (by simp +contextual)]
    simp [tableTheta, kernelVector, inner, letterPoly, toPoly, linearCombination_apply,
      ← modKernelBilin_apply, entrywise]; rfl
  simp [comparisonForm_factors_apply, @sum_prod_type _ _ D.SmallClasses, ← classSum_sum, -classSum]
  simpa [↓classAut_rowFixingLevel_eq_bot, inner_smul_left, sum_inner] using
    .inr (sum_eq_zero fun _ _ ↦ sum_eq_zero fun _ _ ↦ by split_ifs; exacts [H .., by simp])

/-- Comparison forms: there are γ_ϑ ≠ 0 with |γ_ϑ/γ_1|² = Γ(ϑ)/Γ(1) (`Data.heckeValueProd`), a
linear surjection A from tables onto good forms on U(W_j), and linear Ξ_ϑ with u_ϑ*Ξ_ϑ = γ_ϑA
(`Data.goodLift`), Ξ_ϑA*y tested, Ξ_ϑζ φ-integral for l prime to `ϑ.levelNorm` and ζ̄ integral at
φ∘conj, and 𝗁‖Ξ_1ζ‖²_σ ≤ exp(2rB₀)∑_a‖σζ_a‖² (𝗁 = `smallHookNumber`).

Integral comparison forms seeing the twist through one number. -/
lemma exists_comparison_forms_factors : ∃ (γ : _ → ℂ) (A : Tables j →ₗ[ℂ] D.goodForms _) (gl : ∀ _, _
    →ₗ[ℂ] _), (∀ ϑ, γ ϑ ≠ 0 ∧ ‖γ ϑ / γ 1‖ ^ 2 = Data.heckeValueProd j ϑ / Data.heckeValueProd j 1) ∧
  (∀ ϑ : D.Twist, (D.goodLift ϑ j).adjoint ∘ₗ gl ϑ = γ ϑ • A) ∧ Function.Surjective A ∧ (∀ (ϑ :
  D.Twist) y, AuxPair.IsTested _ D.e₀ (D.goodLift ϑ j).rangeᗮ (gl ϑ (A.adjoint y))) ∧
  (∀ ϑ ζ l [Fact l.Prime] (φ : PadicPlace l), l.Coprime ϑ.levelNorm → (∀ a, weylGauge (ι :=
  ⟨φ.ιₚ.comp conj⟩) _ 0 a.2.out (star (ζ a)) ≤ 1) → gl ϑ ζ ∈ LevelForm.integralForms φ) ∧ ∀ ζ σ,
  smallHookNumber j * (gl 1 ζ).normSqAt σ ≤ exp (D.comparisonGlueBudget + D.comparisonLineBudget) * ∑ a, weylNormSq (σ ∘ ζ a) := by
  choose _ κ hn e using cosetKernelSum_eq_fNatural (a := D.CarrierIndex ⊕ BigIndex j) j
  replace e ϑ i g := e ϑ (.fromCols 1 0) i g ((splittingV j ϑ).stackOverGenScalar i.1)
    (by erw [Matrix.fromCols_mul_fromRows, Matrix.zero_mul]; simp)
  have hκ ϑ : κ ϑ ≠ 0 := fun h ↦
    D.finrank_rows_ne_zero ((D.finrank_rows_eq_finrank_goodForms j).trans
    (finrank_zero_iff_forall_zero.2 (eq_zero_of_integral_fNatural_tableTheta · (by simp [e ϑ, h]))))
  have U ϑ := inner_adjoint_comparisonForm_factors j ϑ (e ϑ)
  refine ⟨(conj <| κ 1 / κ ·), (D.goodLift _ j).adjoint ∘ₗ comparisonForm_factors j 1, _, fun ϑ ↦ ?_,
    fun ϑ ↦ ext fun ζ ↦
    ext_inner_left ℂ fun F ↦ by simpa [inner_smul_right, hκ, field, mul_comm] using (U ϑ ..).trans
                                  (U 1 ..).symm, range_eq_top.1 (orthogonal_eq_bot_iff.1
    (bot_unique fun F m ↦ eq_zero_of_integral_fNatural_tableTheta F fun i ζ ↦ ?_)),
    fun ϑ F _ _ _ Ξ m ↦ ?_, comparisonForm_mem_integralForms_factors j, normSqAt_comparisonForm_le_factors j⟩
  · simp; clear * - hn hκ
    grind [Complex.ofReal_eq_zero, norm_eq_zero]
  · have := (U ..).symm.trans (mul_eq_zero_of_right _
      (inner_eq_zero_symm.1 (m _ ⟨.toLp 2 fun b ↦ ite (b.1 = i) ζ 0 b.2, rfl⟩)))
    rw [Fintype.sum_eq_single i (by simp +contextual [tableTheta, ← modKernelBilin_apply])] at this
    simpa [(lineScale_factors j).2.1, DividedLattice.weilScalar, NeZero.ne]
  · rw [← adjoint_inner_left, adjoint_inner_right, inner_eq_zero_symm]
    simpa [hκ, tableTheta_adjoint_eq_zero_factors _ _ m] using U 1 F ((comparisonForm_factors j ϑ).adjoint Ξ)

end Comparison

namespace SharpCrystalline
open Data Finset Real Parameters

theorem comparison_factors {P} {D : Data P} (j : D.LiftIndex) :
    JointComparisonAt j (D.comparisonGlueBudget + D.comparisonLineBudget) :=
  exists_comparison_forms_factors j


set_option maxHeartbeats 12000000 in
theorem geometric_depth_factors_star {P} (D : Data P) (E : Finset ℕ)
    (hE : ∀ p ∈ E, p.Prime) :
    D.m * D.remainder ≤
      linkedTheoremCCost D
        (factRowCap D - E.sum (fun p ↦ 4*(D.f : ℝ)*
          ((_root_.loss D p : ℝ)-(certifiedLoss D p : ℝ))*log (p : ℝ)))
        (D.comparisonGlueBudget + D.comparisonLineBudget) +
      combinedLengthCost D (200*D.f*D.a*D.logB) (depthGaugeEnvelopeCap D)
        (splitShortCost D) (splitLevelCost D) + 4*D.x^99 +
      10*log (1+D.b^2)*splitDepthIndexCap D := by
  have hlog : 0 ≤ D.logB := (HasLogBound.pos D).le
  exact provider_explicit_star D E hE (depthGaugeEnvelope_provider D)
    (depthGaugeEnvelope_zero D) (by positivity)
    (chainNorm_linear_candidate D) (fun j ↦ comparison_factors j)
    (depthGaugeEnvelopeCap_bound D) (splitDepthIndexCap_bound D)
    (span_short_ramifiedColumns_split D) (heightPerRow_split_le D)
    (splitShortCost_nonneg D) (by unfold splitLevelCost; exact le_max_left _ _)

end SharpCrystalline
