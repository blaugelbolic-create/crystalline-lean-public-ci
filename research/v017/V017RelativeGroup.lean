import New.Selmer.V017LabelEndpoint

/-! Smaller clearing group: the actual group acting on the rows, not
the larger group used for all class automorphism denominators.
The relative group-ring identities also allow changing an operator
outside the good summand. Existing checked modules are not modified. -/
noncomputable section
open Module LinearMap Submodule Finset Complex ComplexConjugate Data
  Polynomial NumberField Space LevelPlaces.LevelForm AuxPair Representation
  MonoidHom ComplexOrder Gf

namespace V017

attribute [local simp] Finsupp.sum MonoidAlgebra.lift_apply Representation.asAlgebraHom_def

set_option maxHeartbeats 16000000 in
/-- The integral coefficients of an actual group-algebra action suffice
for integrality of its action on the original Weyl-gauge lattice.
This is the integral part of exists_baseLevel, without its Galois
representation or auxiliary-twist conditions. -/
lemma groupAlgAction_integral_of_coeff {ℓ} [ThePrime ℓ] [PadicIso ℓ]
    {P} {D : Data P} {r n} [Fintype r] [Fintype n] [Nonempty n]
    {O : AuxPair D.E r n} (e : MonoidAlgebra ℂ (O.ChosenGL r))
    (he : ∀ g, IsIntegral ℤ (e.coeff g))
    (y : O.FormV) (hy : y ∈ integralForms ⟨complexToCp ιℓ⟩) :
    O.groupAlgAction e y ∈ integralForms ⟨complexToCp ιℓ⟩ := by
  classical
  let π := ((stdSpace _ n).formTranslation (O.κ, O.detExp)).comp
    (Gf.componentOn n O.places.toFinset)
  have hπ {k} (h : k ∈ Gf.supportedOn n O.places) :
      π k = formTranslation _ _ k :=
    congrArg (formTranslation ..) (Gf.ext (by simp_all))
  let ρ := (O.chosenGLRep π).asAlgebraHom e
  have hρ u := (show (ρ u).1 = _ by
    simp [ρ, AuxPair.chosenGLRep, levelRep]; rfl :)
  let j (z : O.FormV) : levelSpace π _ O.levelChar :=
    ⟨z.toSmoothForm, fun k ↦ congr(⟨$(levelSpace_levelOf_apply z.2
      ⟨_, Gf.componentOn_mem_Kf (levelOf_le_Kf k.2)⟩ _
      (funext fun j ↦ (Kf.reduceAt _).div_mem_ker_iff.1
        (Kf.reduceAt_eq_one_of_atPlace (by
          have hm : O.placeAt j ∈ (↑O.places.toFinset : Set (FinPlace D.E)).conjClosure :=
            Or.inl (Set.mem_toFinset.mpr ⟨j, rfl⟩)
          change (Gf.atPlace (O.placeAt j))
            (Gf.componentOn n O.places.toFinset (k : Gf D.E n) / (k : Gf D.E n)) = 1
          rw [_root_.map_div, Gf.atPlace_componentOn, if_pos hm] <;> simp)))), _⟩)⟩
  have hj z : (ρ (j z)).1 = (O.groupAlgAction e z).toSmoothForm := by
    simp [hρ, AuxPair.groupAlgAction, hπ (liftResidue_mem_supportedOn _)]; rfl
  have hs : y.toSmoothForm ∈ BaseLevel.ellIntegralForms := by
    intro x hx
    simpa using! (weylGauge_le_one_iff (ι := _) _ hx).1 (hy x)
  have ht : (O.groupAlgAction e y).toSmoothForm ∈ BaseLevel.ellIntegralForms := by
    intro x m i
    simpa [← hj, hρ, mul_assoc] using! (sum_mem fun g _ ↦
      mul_mem (norm_le_one_of_isIntegral ιℓ.toRingHom (he g))
      (mul_mem (ιℓ.toRingHom.isOfFinOrder (O.isOfFinOrder_prod_psi_det g)).norm_eq_one.le
      (hs _ (mul_mem m (Kf_le_localLevel (Gf.componentOn_mem_Kf (by simp)))) i)))
  intro g
  exact weylGauge_le_one_of_integralAbove (ι := _) _
    (by
      intro x hx i
      have hi := ht x hx i
      change ‖algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]
        (ιℓ ((O.groupAlgAction e y).1.1 x i))‖ ≤ 1
      rw [← PadicComplex.coe_eq, PadicComplex.norm_extends]
      change ‖ιℓ ((O.groupAlgAction e y).toSmoothForm.1 x i)‖ ≤ 1 at hi
      exact hi) g

/-- The character of the actual finite group is integral after multiplying
by its own order, independently of the larger stabilizer allowance. -/
lemma group_order_clearing {ℓ} [ThePrime ℓ] [PadicIso ℓ]
    {P} {D : Data P} {r n} [Fintype r] [Fintype n] [Nonempty n]
    {O : AuxPair D.E r n} (e : MonoidAlgebra ℂ (O.ChosenGL r)) (he : IsCentralProj e)
    (y : O.FormV) (hy : y ∈ integralForms ⟨complexToCp ιℓ⟩) :
    (Nat.card (O.ChosenGL r) : ℂ) • O.groupAlgAction e y ∈
      integralForms ⟨complexToCp ιℓ⟩ := by
  let a : ℂ := Nat.card (O.ChosenGL r)
  let b := a • e
  have hb (g : O.ChosenGL r) : IsIntegral ℤ (b.coeff g) := by
    change IsIntegral ℤ (a * e.coeff g)
    exact he.isChar.isIntegral g
  have h := groupAlgAction_integral_of_coeff (D := D) (ℓ := ℓ) b hb y hy
  let f : MonoidAlgebra ℂ (O.ChosenGL r) →ₐ[ℂ] Module.End ℂ O.FormV :=
    O.formAction.asAlgebraHom
  have hf : f b = a • f e := map_smul f a e
  change f b y ∈ integralForms ⟨complexToCp ιℓ⟩ at h
  rw [hf, LinearMap.smul_apply] at h
  exact h

/-- A relative group-algebra witness has the desired scalar action on the
good range. It need not agree with the projector outside that range. -/
lemma relative_action_on_range {R V : Type} [Ring R] [Algebra ℂ R]
    [AddCommGroup V] [Module ℂ V] (f : R →ₐ[ℂ] Module.End ℂ V)
    (b e0 es : R) (a : ℂ) (h : b * e0 = a • es)
    (hs : es * e0 = es) (x : V) (hx : x ∈ (f e0).range) :
    f b x = a • f es x := by
  obtain ⟨z,rfl⟩ := hx
  calc
    f b (f e0 z) = f (b * e0) z := by rw [map_mul, Module.End.mul_apply]
    _ = a • f es z := by rw [h, map_smul f, LinearMap.smul_apply]
    _ = a • f es (f e0 z) := by rw [← Module.End.mul_apply, ← map_mul, hs]

lemma relative_complement_witness {R : Type} [Ring R] [Algebra ℂ R]
    (b e0 es : R) (a : ℂ) (h : b * e0 = a • es) :
    (a • (1 : R) - b) * e0 = a • (e0 - es) := by
  rw [sub_mul, smul_mul_assoc, one_mul, h, smul_sub]

variable {P} (D : Data P) (j : D.LiftIndex)

set_option maxHeartbeats 16000000 in
lemma label_cut_local_repair_group_order (s : Finset (LabelFamily D)) (hs : s ⊆ D.goodTupleFamilies)
    (ι : PrimePadicIso) (ϑ : D.Twist)
    (A : Data.Tables j →ₗ[ℂ] D.goodForms (D.spaceW j))
    (X : Data.Tables j →ₗ[ℂ] (D.auxPair ϑ j).FormV)
    (γ : ℂ) (hγ : γ ≠ 0) (had : (D.goodLift ϑ j).adjoint ∘ₗ X = γ • A) :
    V016.CutRepairIn ι.2 _ D.e₀ (cutSpace j (labelCut D j s) ϑ)
      (D.goodLift ϑ j).range
      (LinearMap.range (X ∘ₗ X.adjoint.domRestrict (cutSpace j (labelCut D j s) ϑ)))
      ((finrank ℂ (((labelCut D j s)ᗮ.starProjection.toLinearMap ∘ₗ A ∘ₗ
        A.adjoint ∘ₗ (labelCut D j s).subtype).range) : ℝ) *
        (-Real.log ‖ι.2 ((Nat.card D.G) : ℂ)‖)) := by
  let e := labelIdemSum D s
  have he : IsCentralProj e := labelIdemSum_central D s
  let S := labelCut D j s
  let q := finrank ℂ ((Sᗮ.starProjection.toLinearMap ∘ₗ A ∘ₗ A.adjoint ∘ₗ S.subtype).range)
  have hn : (Nat.card D.G) ≠ 0 := Nat.card_pos.ne'
  have hb : ∀ c ∈ D.goodTupleFamilies, ∀ z ∈
      ((D.auxPair ϑ j).groupAlgAction (tupleIdem _ c)).range,
        (D.auxPair ϑ j).groupAlgAction e z = z ∨
          (D.auxPair ϑ j).groupAlgAction e z = 0 := by
    intro c hc z hz
    exact sum_idempotents_binary (tupleIdem D.RowIndex) tupleIdem_orthogonal
      (D.auxPair ϑ j).formAction.asAlgebraHom s c z hz
  have hpres := binary_preserves_goodLift (D := D) (j := j) ϑ
    ((D.auxPair ϑ j).groupAlgAction e) hb
  letI : ThePrime ι.1 := ⟨⟩
  letI : PadicIso ι.1 := ⟨ι.2⟩
  let O := D.auxPair ϑ j
  let u := D.goodLift ϑ j
  let W := u.range
  let L := cutSpace j S ϑ
  let Q := O.groupAlgAction e
  let E' : O.FormV →ₗ[ℂ] O.FormV := ((Nat.card D.G) : ℂ) • Q
  have hm : L = W.map Q := cutSpace_eq_map_of_intertwines D j e he ϑ
  have hm' : L = S.map u := by
    change (u.domRestrict S).range = S.map u
    exact LinearMap.range_domRestrict _ _
  have hQ : Q.IsSymmetric := O.innerAt_groupAlgAction he 1
  have hQQ (x : O.FormV) : Q (Q x) = Q x := by
    change O.groupAlgAction e (O.groupAlgAction e x) = O.groupAlgAction e x
    let f : MonoidAlgebra ℂ D.G →ₐ[ℂ] Module.End ℂ O.FormV :=
      O.formAction.asAlgebraHom
    have h : f e * f e = f e := by
      rw [← map_mul f, he.1.eq]
    exact congrArg (fun g : Module.End ℂ O.FormV ↦ g x) h
  have hLW : L ≤ W := by
    rw [hm]
    rintro x ⟨y,hy,rfl⟩
    exact hpres y hy
  have hW : ∀ w hw hS, W ≤ (O.groupAlgAction D.e₀).range ⊓
      (O.heckePolyOnForms (w := w) hw hS (O.testValue w)).ker := by
    intro w hw hS
    apply D.range_goodLift_le
    intro p y a c k m
    exact ⟨D.range_tupleIdem_le k m, heckePolyOnForms_testValue_eq_zero _ _
      (D.lifts_auxLift _ a.2)⟩
  have hfix (z : O.FormV) (hz : z ∈ L) : Q z = z := by
    rw [hm] at hz
    obtain ⟨x,hx,rfl⟩ := hz
    exact hQQ x
  have hkill (z : O.FormV) (hz : z ∈ W ⊓ Lᗮ) : Q z = 0 := by
    rw [hm] at hz
    exact idempotent_kills_cut_complement W Q hQ hQQ hz
  have hEint (y : O.FormV) (hy : y ∈ integralForms ⟨complexToCp ι.2⟩) :
      E' y ∈ integralForms ⟨complexToCp ι.2⟩ := by
    change ((Nat.card D.G) : ℂ) • Q y ∈ integralForms ⟨complexToCp ι.2⟩
    exact @group_order_clearing ι.1 ⟨⟩ ⟨ι.2⟩ _ D _ _ _ _ _ O e he y hy
  have hEtest (y : O.FormV) (hy : O.IsTested D.e₀ Wᗮ y) :
      O.IsTested D.e₀ Wᗮ (E' y) := by
    have ht : O.IsTested D.e₀ Wᗮ (Q y) :=
      isTested_map_of_symmetric O D.e₀ W Q hQ (hpres)
        (fun w hw hS x hx ↦ central_preserves_test_intersection O e D.e₀ he hw hS _ x hx) hy
    exact (testedSpace O D.e₀ W).smul_mem ((Nat.card D.G) : ℂ) ht
  have hret (y : O.FormV) : L.starProjection (E' y) =
      ((Nat.card D.G) : ℂ) • L.starProjection y := by
    change L.starProjection (((Nat.card D.G) : ℂ) • Q y) = _
    rw [map_smul, retain_projection_of_symmetric L Q hQ hfix]
  have hleak (y : O.FormV) : (W ⊓ Lᗮ).starProjection (E' y) = 0 := by
    change (W ⊓ Lᗮ).starProjection (((Nat.card D.G) : ℂ) • Q y) = _
    rw [map_smul, leak_projection_of_symmetric (W ⊓ Lᗮ) Q hQ hkill, smul_zero]
  have ho : Sᗮ.map u ≤ (S.map u)ᗮ :=
    image_sectors_orthogonal u (sourceLabelProj D j e he) Q S
      (sourceLabelProj_intertwines D j e he ϑ) hQ
      (sourceLabelProj_fix D j e he) (sourceLabelProj_kill D j e he)
  have hrank : finrank ℂ ((LinearMap.range (X ∘ₗ (X).adjoint.domRestrict L)).map
      (W ⊓ Lᗮ).starProjection.toLinearMap) = q := by
    have h := cut_comparison_image_rank u (X) A γ hγ had S ho
    have hh := congrArg (fun R : Submodule ℂ O.FormV ↦
      finrank ℂ ((LinearMap.range (X ∘ₗ (X).adjoint.domRestrict R)).map
        (W ⊓ Rᗮ).starProjection.toLinearMap)) hm'
    exact hh.trans h
  apply cutRepairIn_of_rank ι.2 O D.e₀ L W _ hLW hW E' ((Nat.card D.G) : ℂ)
    hEint hEtest hret hleak _
  intro t ht
  rw [hrank] at ht
  have hx : 0 < ‖ι.2 ((Nat.card D.G) : ℂ)‖ := by simp [hn]
  have hx' : ‖ι.2 ((Nat.card D.G) : ℂ)‖ ≤ 1 := by
    rw [map_natCast]
    exact IsUltrametricDist.norm_natCast_le_one _ _
  change Real.exp (-((q : ℝ) * (-Real.log ‖ι.2 ((Nat.card D.G) : ℂ)‖))) ≤ _
  rw [← neg_mul]
  exact rank_cost_le_pow _ hx hx' t q ht

set_option maxHeartbeats 16000000 in
lemma heightLe_label_cut_group_order (θ : PrimePadicIso → D.MFoldTwist)
    (hf : D.IsFitFamily θ) (hd : CutDenominatorSupply D θ)
    (s : Finset (LabelFamily D)) (hs : s ⊆ D.goodTupleFamilies) :
    ∃ (A : Data.Tables j →ₗ[ℂ] D.goodForms (D.spaceW j)), Function.Surjective A ∧
    HeightLe ((finrank ℂ (labelCut D j s) : ℝ) * (D.k * (D.logB * D.B₀ - D.dirCost)) +
      (finrank ℂ (( (labelCut D j s)ᗮ.starProjection.toLinearMap ∘ₗ A ∘ₗ
        A.adjoint ∘ₗ (labelCut D j s).subtype).range) : ℝ) * Real.log (Nat.card D.G))
      (fun ι ↦ cutVolume j (labelCut D j s) 1 /
        cutVolume j (labelCut D j s) ((θ ι).powTwist j)) := by
  obtain ⟨γ,A,gl,H,ad,sur,tst,int,arch⟩ := exists_comparison_forms (D := D) j
  refine ⟨A,sur,?_⟩
  let e := labelIdemSum D s
  have he : IsCentralProj e := labelIdemSum_central D s
  let S := labelCut D j s
  let q := finrank ℂ ((Sᗮ.starProjection.toLinearMap ∘ₗ A ∘ₗ A.adjoint ∘ₗ S.subtype).range)
  have heq (ϑ : D.Twist) : cutSpace j S ϑ =
      (D.goodLift ϑ j).range.map ((D.auxPair ϑ j).groupAlgAction e) :=
    cutSpace_eq_map_of_intertwines D j e he ϑ
  have hb (ϑ : D.Twist) : ∀ c ∈ D.goodTupleFamilies, ∀ z ∈
      ((D.auxPair ϑ j).groupAlgAction (tupleIdem _ c)).range,
        (D.auxPair ϑ j).groupAlgAction e z = z ∨
          (D.auxPair ϑ j).groupAlgAction e z = 0 := by
    intro c hc z hz
    exact sum_idempotents_binary (tupleIdem D.RowIndex) tupleIdem_orthogonal
      (D.auxPair ϑ j).formAction.asAlgebraHom s c z hz
  have hpres (ϑ : D.Twist) := binary_preserves_goodLift (D := D) (j := j) ϑ
    ((D.auxPair ϑ j).groupAlgAction e) (hb ϑ)
  have hden (ι : PrimePadicIso) : DenominatorLe ι.2 _ D.e₀
      (cutSpace j S ((θ ι).powTwist j)) (rowBudget D ι.1 * Real.log ι.1) := by
    rw [heq]
    exact hd.2 j ι _ (hb ((θ ι).powTwist j))
  have hproj (y : (D.auxPair (1 : D.Twist) j).FormV) (σ : ℂ ≃+* ℂ) :
      normSqAt ((cutSpace j S 1).starProjection y) σ ≤
        normSqAt ((D.goodLift (1 : D.Twist) j).range.starProjection y) σ :=
    label_cut_arch D j s y σ
  have hn : (Nat.card D.G) ≠ 0 := Nat.card_pos.ne'
  have hrepair (ι : PrimePadicIso) :
      let ϑ := (θ ι).powTwist j
      let L := cutSpace j S ϑ
      V016.CutRepairIn ι.2 _ D.e₀ L (D.goodLift ϑ j).range
        (LinearMap.range (gl ϑ ∘ₗ (gl ϑ).adjoint.domRestrict L))
        ((q : ℝ) * (-Real.log ‖ι.2 ((Nat.card D.G) : ℂ)‖)) := by
    exact label_cut_local_repair_group_order D j s hs ι ((θ ι).powTwist j)
      A (gl _) (γ _) (H _).1 (ad _)
  exact heightLe_cut_liftVolume_from_repair j θ S hf γ A gl H ad sur tst int arch
    (fun l ↦ rowBudget D l * Real.log l) hd.1 hden hproj (Nat.card D.G) q hn hrepair

end V017

#print axioms V017.groupAlgAction_integral_of_coeff
#print axioms V017.group_order_clearing
#print axioms V017.relative_action_on_range
#print axioms V017.relative_complement_witness
#print axioms V017.label_cut_local_repair_group_order
#print axioms V017.heightLe_label_cut_group_order
