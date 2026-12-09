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
  exact he.self_adjoint (D.principalRep (D.spaceW j)) 1 (innerₛₗ ℂ)
    (fun _ _ _ ↦ Space.inner_formRep ..) _ _

lemma sourceLabelProj_intertwines (e : MonoidAlgebra ℂ D.G) (he : IsCentralProj e)
    (ϑ : D.Twist) :
    (D.auxPair ϑ j).groupAlgAction e ∘ₗ D.goodLift ϑ j =
      D.goodLift ϑ j ∘ₗ sourceLabelProj D j e he := by
  ext x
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
  simp only [labelIdemSum, AuxPair.groupAlgAction, map_sum, LinearMap.sum_apply, smul_sum]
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
  rw [← image_orthogonal_eq_cut_complement u S ho]
  have h : (LinearMap.range (X ∘ₗ X.adjoint.domRestrict (S.map u))).map
      (Sᗮ.map u).starProjection.toLinearMap =
      ((Sᗮ.map u).starProjection.toLinearMap ∘ₗ X ∘ₗ X.adjoint ∘ₗ u ∘ₗ S.subtype).range := by
    rw [LinearMap.range_comp, LinearMap.range_domRestrict]
    simp only [LinearMap.range_comp, Submodule.map_map, Submodule.range_subtype]
    rfl
  rw [h]
  exact rank_transport u X A γ hγ had S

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
