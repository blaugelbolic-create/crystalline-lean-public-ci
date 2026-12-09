import New.Selmer.V017EndToEnd
import New.Selmer.V017FitCuts
import New.Selmer.V017LabelSupply

/-! Instantiate the cut consumer with actual sums of good label idempotents.
All twists come from the same strengthened original fit-family existence
argument. The rank cap uses the same comparison A at every embedding. -/
noncomputable section
open Module LinearMap Submodule Finset Complex ComplexConjugate Data
  Polynomial NumberField Space LevelPlaces.LevelForm AuxPair Representation

namespace V017

variable {P} (D : Data P) (j : D.LiftIndex)

abbrev LabelFamily := (x : (i : Fin 2) × D.ChosenPlace i) →
  Polynomial (ResField (D.chosen x))

def labelIdemSum (s : Finset (LabelFamily D)) : MonoidAlgebra ℂ D.G :=
  ∑ c ∈ s, tupleIdem D.RowIndex c

abbrev sourceLabelOp (e : MonoidAlgebra ℂ D.G) :=
  (D.principalRep (D.spaceW j)).asAlgebraHom e

/-- Centrality suffices for preservation of the original good subspace. -/
lemma sourceLabelOp_preserves (e : MonoidAlgebra ℂ D.G) (he : IsCentralProj e)
    (y : D.goodForms (D.spaceW j)) :
    sourceLabelOp D j e y.1 ∈ D.goodForms (D.spaceW j) := by
  obtain ⟨z,hz⟩ := y.2
  refine ⟨sourceLabelOp D j e z, ?_⟩
  rw [← hz]
  change sourceLabelOp D j D.e₀ (sourceLabelOp D j e z) =
    sourceLabelOp D j e (sourceLabelOp D j D.e₀ z)
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul,
    he.2.commute]

def sourceLabelProj (e : MonoidAlgebra ℂ D.G) (he : IsCentralProj e) :
    D.goodForms (D.spaceW j) →ₗ[ℂ] D.goodForms (D.spaceW j) :=
  (sourceLabelOp D j e ∘ₗ (D.goodForms (D.spaceW j)).subtype).codRestrict _
    (sourceLabelOp_preserves D j e he)

lemma sourceLabelProj_idempotent (e : MonoidAlgebra ℂ D.G) (he : IsCentralProj e)
    (x : D.goodForms (D.spaceW j)) :
    sourceLabelProj D j e he (sourceLabelProj D j e he x) =
      sourceLabelProj D j e he x := by
  apply Subtype.ext
  change sourceLabelOp D j e (sourceLabelOp D j e x.1) = sourceLabelOp D j e x.1
  rw [← Module.End.mul_apply, ← map_mul, he.1.eq]

lemma sourceLabelProj_symmetric (e : MonoidAlgebra ℂ D.G) (he : IsCentralProj e) :
    (sourceLabelProj D j e he).IsSymmetric := by
  intro x y
  change inner ℂ (sourceLabelOp D j e x.1) y.1 =
    inner ℂ x.1 (sourceLabelOp D j e y.1)
  letI : Fintype D.G := Fintype.ofFinite _
  exact he.self_adjoint (D.principalRep (D.spaceW j)) 1 (innerₛₗ ℂ)
    (fun _ _ _ ↦ Space.inner_formRep ..) _ _

lemma sourceLabelProj_intertwines (e : MonoidAlgebra ℂ D.G) (he : IsCentralProj e)
    (ϑ : D.Twist) :
    (D.auxPair ϑ j).groupAlgAction e ∘ₗ D.goodLift ϑ j =
      D.goodLift ϑ j ∘ₗ sourceLabelProj D j e he := by
  apply LinearMap.ext
  intro x
  exact (D.groupAlgAction_auxLift x.1).symm

/-- The cut is independent of the twist; its target image is exactly QW. -/
lemma cutSpace_eq_map_of_intertwines
    (e : MonoidAlgebra ℂ D.G) (he : IsCentralProj e) (ϑ : D.Twist) :
    cutSpace j (sourceLabelProj D j e he).range ϑ =
      (D.goodLift ϑ j).range.map ((D.auxPair ϑ j).groupAlgAction e) := by
  have h := sourceLabelProj_intertwines D j e he ϑ
  rw [cutSpace, cutLift, LinearMap.range_domRestrict, ← LinearMap.range_comp,
    ← LinearMap.range_comp, h]

lemma sourceLabelProj_fix (e : MonoidAlgebra ℂ D.G) (he : IsCentralProj e)
    (x : D.goodForms (D.spaceW j)) (hx : x ∈ (sourceLabelProj D j e he).range) :
    sourceLabelProj D j e he x = x := by
  obtain ⟨z,rfl⟩ := hx
  exact sourceLabelProj_idempotent D j e he z

lemma sourceLabelProj_kill (e : MonoidAlgebra ℂ D.G) (he : IsCentralProj e)
    (x : D.goodForms (D.spaceW j)) (hx : x ∈ (sourceLabelProj D j e he).rangeᗮ) :
    sourceLabelProj D j e he x = 0 := by
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [← sourceLabelProj_symmetric D j e he (sourceLabelProj D j e he x) x,
    sourceLabelProj_idempotent D j e he]
  exact hx _ ⟨x,rfl⟩

/-- Local integrality of a sum of actual good-label projectors. -/
lemma label_sum_clearing (s : Finset (LabelFamily D)) (hs : s ⊆ D.goodTupleFamilies)
    (ϑ : D.Twist) {ℓ} [ThePrime ℓ] [PadicIso ℓ]
    (haux : IsAuxiliary (badPlaces D ℓ) ϑ.Q)
    (y : (D.auxPair ϑ j).FormV) (hy : y ∈ integralForms ⟨complexToCp ιℓ⟩) :
    D.chosenGroupOrder • (D.auxPair ϑ j).groupAlgAction (labelIdemSum D s) y
      ∈ integralForms ⟨complexToCp ιℓ⟩ := by
  classical
  let f : MonoidAlgebra ℂ D.G →ₐ[ℂ] Module.End ℂ (D.auxPair ϑ j).FormV :=
    (D.auxPair ϑ j).formAction.asAlgebraHom
  have hf : f (∑ c ∈ s, tupleIdem D.RowIndex c) =
      ∑ c ∈ s, f (tupleIdem D.RowIndex c) :=
    map_sum f (fun c : LabelFamily D ↦ tupleIdem D.RowIndex c) s
  change D.chosenGroupOrder • (f (∑ c ∈ s, tupleIdem D.RowIndex c)) y ∈ _
  rw [hf]
  simp only [LinearMap.sum_apply, smul_sum]
  apply Submodule.sum_mem
  intro c hc
  exact label_clearing_integral (D := D) (isApt_auxPair D ϑ j (hs hc)) haux y hy

/-- The actual local comparison-image leakage rank equals the common
source off-diagonal rank, not merely a dimension upper bound. -/
lemma cut_comparison_image_rank {H V T : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Module.Finite ℂ H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V]
    [NormedAddCommGroup T] [InnerProductSpace ℂ T] [Module.Finite ℂ T]
    (u : H →ₗ[ℂ] V) (X : T →ₗ[ℂ] V) (A : T →ₗ[ℂ] H)
    (γ : ℂ) (hγ : γ ≠ 0) (had : u.adjoint ∘ₗ X = γ • A)
    (S : Submodule ℂ H) (ho : Sᗮ.map u ≤ (S.map u)ᗮ) :
    finrank ℂ ((LinearMap.range (X ∘ₗ X.adjoint.domRestrict (S.map u))).map
      (u.range ⊓ (S.map u)ᗮ).starProjection.toLinearMap) =
    finrank ℂ ((Sᗮ.starProjection.toLinearMap ∘ₗ A ∘ₗ A.adjoint ∘ₗ S.subtype).range) := by
  have hp : (u.range ⊓ (S.map u)ᗮ).starProjection.toLinearMap =
      (Sᗮ.map u).starProjection.toLinearMap :=
    congrArg (fun R : Submodule ℂ V ↦ R.starProjection.toLinearMap)
      (image_orthogonal_eq_cut_complement u S ho).symm
  rw [hp]
  have h : (LinearMap.range (X ∘ₗ X.adjoint.domRestrict (S.map u))).map
      (Sᗮ.map u).starProjection.toLinearMap =
      ((Sᗮ.map u).starProjection.toLinearMap ∘ₗ X ∘ₗ X.adjoint ∘ₗ u ∘ₗ S.subtype).range := by
    ext z
    constructor
    · rintro ⟨v, ⟨w, rfl⟩, rfl⟩
      obtain ⟨x,hx,hx'⟩ := w.property
      refine ⟨⟨x,hx⟩, ?_⟩
      change (Sᗮ.map u).starProjection (X (X.adjoint (u x))) =
        (Sᗮ.map u).starProjection (X (X.adjoint w.val))
      rw [hx']
    · rintro ⟨x,rfl⟩
      exact ⟨X (X.adjoint (u x.val)), ⟨⟨u x.val, ⟨x.val,x.property,rfl⟩⟩,rfl⟩,rfl⟩
  rw [h]
  exact rank_transport u X A γ hγ had S


lemma labelIdemSum_central (s : Finset (LabelFamily D)) :
    IsCentralProj (labelIdemSum D s) := isCentralProj_sum_tupleIdem

def labelCut (s : Finset (LabelFamily D)) :
    Submodule ℂ (D.goodForms (D.spaceW j)) :=
  (sourceLabelProj D j (labelIdemSum D s) (labelIdemSum_central D s)).range

set_option maxHeartbeats 4000000 in
/-- Keep the expensive source types fixed before invoking the conjugate
projection estimate. This also supplies a separate kernel checkpoint. -/
lemma label_cut_arch (s : Finset (LabelFamily D))
    (y : (D.auxPair (1 : D.Twist) j).FormV) (σ : ℂ ≃+* ℂ) :
    normSqAt ((cutSpace j (labelCut D j s) 1).starProjection y) σ ≤
      normSqAt ((D.goodLift (1 : D.Twist) j).range.starProjection y) σ := by
  let ϑ : D.Twist := 1
  let O := D.auxPair ϑ j
  let W := (D.goodLift ϑ j).range
  let e := labelIdemSum D s
  have he : IsCentralProj e := labelIdemSum_central D s
  let Q : O.FormV →ₗ[ℂ] O.FormV := O.groupAlgAction e
  have hb : ∀ c ∈ D.goodTupleFamilies, ∀ z ∈ (O.groupAlgAction (tupleIdem _ c)).range,
      Q z = z ∨ Q z = 0 := by
    intro c hc z hz
    exact sum_idempotents_binary (tupleIdem D.RowIndex) tupleIdem_orthogonal
      O.formAction.asAlgebraHom s c z hz
  have hW : ∀ x ∈ W, Q x ∈ W := binary_preserves_goodLift (D := D) (j := j) ϑ Q hb
  have hp : (cutSpace j (labelCut D j s) 1).starProjection y = (W.map Q).starProjection y :=
    congrArg (fun R : Submodule ℂ O.FormV ↦ R.starProjection y)
      (cutSpace_eq_map_of_intertwines D j e he ϑ)
  rw [hp]
  exact label_cut_projection_bound O e he W hW y σ

set_option maxHeartbeats 16000000 in
/-- Local rank-cost repair for an actual label cut; the comparison forms
are passed as explicit maps rather than existential terms. -/
lemma label_cut_local_repair (s : Finset (LabelFamily D)) (hs : s ⊆ D.goodTupleFamilies)
    (ι : PrimePadicIso) (ϑ : D.Twist)
    (haux : IsAuxiliary (@badPlaces _ D ι.1 ⟨⟩) ϑ.Q)
    (A : Data.Tables j →ₗ[ℂ] D.goodForms (D.spaceW j))
    (X : Data.Tables j →ₗ[ℂ] (D.auxPair ϑ j).FormV)
    (γ : ℂ) (hγ : γ ≠ 0) (had : (D.goodLift ϑ j).adjoint ∘ₗ X = γ • A) :
    V016.CutRepairIn ι.2 _ D.e₀ (cutSpace j (labelCut D j s) ϑ)
      (D.goodLift ϑ j).range
      (LinearMap.range (X ∘ₗ X.adjoint.domRestrict (cutSpace j (labelCut D j s) ϑ)))
      ((finrank ℂ (((labelCut D j s)ᗮ.starProjection.toLinearMap ∘ₗ A ∘ₗ
        A.adjoint ∘ₗ (labelCut D j s).subtype).range) : ℝ) *
        (-Real.log ‖ι.2 (D.chosenGroupOrder : ℂ)‖)) := by
  let e := labelIdemSum D s
  have he : IsCentralProj e := labelIdemSum_central D s
  let S := labelCut D j s
  let q := finrank ℂ ((Sᗮ.starProjection.toLinearMap ∘ₗ A ∘ₗ A.adjoint ∘ₗ S.subtype).range)
  have hn : D.chosenGroupOrder ≠ 0 := NeZero.ne _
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
  let E' : O.FormV →ₗ[ℂ] O.FormV := (D.chosenGroupOrder : ℂ) • Q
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
    change (D.chosenGroupOrder : ℂ) • Q y ∈ integralForms ⟨complexToCp ι.2⟩
    simpa only [Nat.cast_smul_eq_nsmul] using
      @label_sum_clearing _ D j s hs ϑ ι.1 ⟨⟩ ⟨ι.2⟩ haux y hy
  have hEtest (y : O.FormV) (hy : O.IsTested D.e₀ Wᗮ y) :
      O.IsTested D.e₀ Wᗮ (E' y) := by
    have ht : O.IsTested D.e₀ Wᗮ (Q y) :=
      isTested_map_of_symmetric O D.e₀ W Q hQ (hpres)
        (fun w hw hS x hx ↦ central_preserves_test_intersection O e D.e₀ he hw hS _ x hx) hy
    exact (testedSpace O D.e₀ W).smul_mem (D.chosenGroupOrder : ℂ) ht
  have hret (y : O.FormV) : L.starProjection (E' y) =
      (D.chosenGroupOrder : ℂ) • L.starProjection y := by
    change L.starProjection ((D.chosenGroupOrder : ℂ) • Q y) = _
    rw [map_smul, retain_projection_of_symmetric L Q hQ hfix]
  have hleak (y : O.FormV) : (W ⊓ Lᗮ).starProjection (E' y) = 0 := by
    change (W ⊓ Lᗮ).starProjection ((D.chosenGroupOrder : ℂ) • Q y) = _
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
  apply cutRepairIn_of_rank ι.2 O D.e₀ L W _ hLW hW E' (D.chosenGroupOrder : ℂ)
    hEint hEtest hret hleak _
  intro t ht
  rw [hrank] at ht
  have hx : 0 < ‖ι.2 (D.chosenGroupOrder : ℂ)‖ := by simp [hn]
  have hx' : ‖ι.2 (D.chosenGroupOrder : ℂ)‖ ≤ 1 := by
    rw [map_natCast]
    exact IsUltrametricDist.norm_natCast_le_one _ _
  change Real.exp (-((q : ℝ) * (-Real.log ‖ι.2 (D.chosenGroupOrder : ℂ)‖))) ≤ _
  rw [← neg_mul]
  exact rank_cost_le_pow _ hx hx' t q ht

set_option maxHeartbeats 16000000 in
/-- All the local repair data are produced from the same auxiliary family
and the actual label cut. No extra cut denominator or integrality assumption. -/
lemma heightLe_label_cut_of_family (θ : PrimePadicIso → D.MFoldTwist)
    (hf : D.IsFitFamily θ) (hd : CutDenominatorSupply D θ) (ha : CutAuxiliarySupply D θ)
    (s : Finset (LabelFamily D)) (hs : s ⊆ D.goodTupleFamilies) :
    ∃ (A : Data.Tables j →ₗ[ℂ] D.goodForms (D.spaceW j)), Function.Surjective A ∧
    HeightLe ((finrank ℂ (labelCut D j s) : ℝ) * (D.k * (D.logB * D.B₀ - D.dirCost)) +
      (finrank ℂ (( (labelCut D j s)ᗮ.starProjection.toLinearMap ∘ₗ A ∘ₗ
        A.adjoint ∘ₗ (labelCut D j s).subtype).range) : ℝ) * Real.log D.chosenGroupOrder)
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
  have hn : D.chosenGroupOrder ≠ 0 := NeZero.ne _
  have hrepair (ι : PrimePadicIso) :
      let ϑ := (θ ι).powTwist j
      let L := cutSpace j S ϑ
      V016.CutRepairIn ι.2 _ D.e₀ L (D.goodLift ϑ j).range
        (LinearMap.range (gl ϑ ∘ₗ (gl ϑ).adjoint.domRestrict L))
        ((q : ℝ) * (-Real.log ‖ι.2 (D.chosenGroupOrder : ℂ)‖)) := by
    exact label_cut_local_repair D j s hs ι ((θ ι).powTwist j)
      (ha j ι) A (gl _) (γ _) (H _).1 (ad _)
  exact heightLe_cut_liftVolume_from_repair j θ S hf γ A gl H ad sur tst int arch
    (fun l ↦ rowBudget D l * Real.log l) hd.1 hden hproj D.chosenGroupOrder q hn hrepair

/-- The same certified twist family is available for every label cut and
every lift index. The comparison map can depend on the lift index. -/
lemma exists_heightLe_all_label_cuts :
    ∃ θ, D.IsFitFamily θ ∧ ∀ (j : D.LiftIndex) (s : Finset (LabelFamily D)),
      s ⊆ D.goodTupleFamilies →
      ∃ (A : Data.Tables j →ₗ[ℂ] D.goodForms (D.spaceW j)), Function.Surjective A ∧
        HeightLe ((finrank ℂ (labelCut D j s) : ℝ) * (D.k * (D.logB * D.B₀ - D.dirCost)) +
          (finrank ℂ (((labelCut D j s)ᗮ.starProjection.toLinearMap ∘ₗ A ∘ₗ
            A.adjoint ∘ₗ (labelCut D j s).subtype).range) : ℝ) * Real.log D.chosenGroupOrder)
          (fun ι ↦ cutVolume j (labelCut D j s) 1 /
            cutVolume j (labelCut D j s) ((θ ι).powTwist j)) := by
  obtain ⟨θ,hf,hd,ha⟩ := exists_isFitFamily_with_cut_auxiliary D
  exact ⟨θ,hf,fun j s hs ↦ heightLe_label_cut_of_family D j θ hf hd ha s hs⟩


end V017

#print axioms V017.sourceLabelOp_preserves
#print axioms V017.sourceLabelProj_idempotent
#print axioms V017.sourceLabelProj_symmetric
#print axioms V017.sourceLabelProj_intertwines
#print axioms V017.cutSpace_eq_map_of_intertwines
#print axioms V017.sourceLabelProj_fix
#print axioms V017.sourceLabelProj_kill
#print axioms V017.label_sum_clearing
#print axioms V017.cut_comparison_image_rank

#print axioms V017.labelIdemSum_central
#print axioms V017.heightLe_label_cut_of_family
#print axioms V017.exists_heightLe_all_label_cuts

#print axioms V017.label_cut_arch
#print axioms V017.label_cut_local_repair
