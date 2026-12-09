import New.Selmer.V017LabelEndpoint

/-! Simultaneous comparison witness, stronger quantifier order than the
verified label endpoint. No new arithmetic hypotheses are used.
The full verified endpoint remains untouched. -/
noncomputable section
open Module LinearMap Submodule Finset Complex ComplexConjugate Data
  Polynomial NumberField Space LevelPlaces.LevelForm AuxPair Representation

namespace V017
variable {P} (D : Data P) (j : D.LiftIndex)

set_option maxHeartbeats 16000000 in
/-- The proven endpoint with the original comparison witness passed as
arguments. All cuts may therefore use exactly the same A, gamma and gl. -/
lemma heightLe_label_cut_fixed_comparison (θ : PrimePadicIso → D.MFoldTwist)
    (hf : D.IsFitFamily θ) (hd : CutDenominatorSupply D θ) (ha : CutAuxiliarySupply D θ)
    (γ : D.Twist → ℂ) (A : Data.Tables j →ₗ[ℂ] D.goodForms (D.spaceW j))
    (gl : ∀ ϑ : D.Twist, Data.Tables j →ₗ[ℂ] (D.auxPair ϑ j).FormV)
    (H : ∀ ϑ : D.Twist, γ ϑ ≠ 0 ∧ ‖γ ϑ / γ 1‖ ^ 2 =
      Data.heckeValueProd j ϑ / Data.heckeValueProd j 1)
    (ad : ∀ ϑ : D.Twist, (D.goodLift ϑ j).adjoint ∘ₗ gl ϑ = γ ϑ • A)
    (sur : Function.Surjective A)
    (tst : ∀ (ϑ : D.Twist) y, AuxPair.IsTested _ D.e₀ (D.goodLift ϑ j).rangeᗮ (gl ϑ (A.adjoint y)))
    (int : ∀ (ϑ : D.Twist) ζ l [Fact l.Prime] (φ : PadicPlace l), l.Coprime ϑ.levelNorm →
      (∀ a, weylGauge (ι := ⟨φ.ιₚ.comp conj⟩) _ 0 a.2.out (star (ζ a)) ≤ 1) →
      gl ϑ ζ ∈ integralForms φ)
    (arch : ∀ ζ σ, smallHookNumber j * (gl 1 ζ).normSqAt σ ≤
      Real.exp (2 * (D.r * D.B₀)) * ∑ a, weylNormSq (σ ∘ ζ a))
    (s : Finset (LabelFamily D)) (hs : s ⊆ D.goodTupleFamilies) :
    HeightLe ((finrank ℂ (labelCut D j s) : ℝ) * (D.k * (D.logB * D.B₀ - D.dirCost)) +
      (finrank ℂ (( (labelCut D j s)ᗮ.starProjection.toLinearMap ∘ₗ A ∘ₗ
        A.adjoint ∘ₗ (labelCut D j s).subtype).range) : ℝ) * Real.log D.chosenGroupOrder)
      (fun ι ↦ cutVolume j (labelCut D j s) 1 /
        cutVolume j (labelCut D j s) ((θ ι).powTwist j)) := by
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

set_option maxHeartbeats 16000000 in
/-- ONE family of twists for every lift; ONE comparison witness per lift
for ALL label cuts. This is stronger than choosing A after the cut. -/
lemma exists_heightLe_all_label_cuts_common_comparison :
    ∃ θ, D.IsFitFamily θ ∧ ∀ (j : D.LiftIndex),
      ∃ (A : Data.Tables j →ₗ[ℂ] D.goodForms (D.spaceW j)), Function.Surjective A ∧
        ∀ (s : Finset (LabelFamily D)), s ⊆ D.goodTupleFamilies →
        HeightLe ((finrank ℂ (labelCut D j s) : ℝ) * (D.k * (D.logB * D.B₀ - D.dirCost)) +
          (finrank ℂ (( (labelCut D j s)ᗮ.starProjection.toLinearMap ∘ₗ A ∘ₗ
            A.adjoint ∘ₗ (labelCut D j s).subtype).range) : ℝ) * Real.log D.chosenGroupOrder)
          (fun ι ↦ cutVolume j (labelCut D j s) 1 /
            cutVolume j (labelCut D j s) ((θ ι).powTwist j)) := by
  obtain ⟨θ,hf,hd,ha⟩ := exists_isFitFamily_with_cut_auxiliary D
  refine ⟨θ,hf,?_⟩
  intro j
  obtain ⟨γ,A,gl,H,ad,sur,tst,int,arch⟩ := exists_comparison_forms (D := D) j
  exact ⟨A,sur,fun s hs ↦
    heightLe_label_cut_fixed_comparison D j θ hf hd ha γ A gl H ad sur tst int arch s hs⟩

end V017

#print axioms V017.heightLe_label_cut_fixed_comparison
#print axioms V017.exists_heightLe_all_label_cuts_common_comparison
