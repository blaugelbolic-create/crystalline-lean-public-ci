import New.Selmer.V017JointCuts
import New.Selmer.V018Explicit

/- Conditional endpoint. The label pairing identity remains an obligation.
   Nothing here asserts that an arbitrary existential witness is equivariant. -/
noncomputable section
open Module LinearMap Submodule Finset Complex ComplexConjugate Data
  Polynomial NumberField Space LevelPlaces.LevelForm AuxPair Representation
namespace V018
open V017
variable {P} (D : Data P) (j : D.LiftIndex)
set_option synthInstance.maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

abbrev explicitMap :=
  (D.goodLift (1 : D.Twist) j).adjoint ∘ₗ comparisonForm j 1

def PairingSymmetry : Prop :=
  ∀ (s : Finset (LabelFamily D)), s ⊆ D.goodTupleFamilies →
    let Q := sourceLabelProj D j (labelIdemSum D s) (labelIdemSum_central D s)
    let A := explicitMap D j
    ∀ x y, inner ℂ (A.adjoint (Q x)) (A.adjoint y) =
      inner ℂ (A.adjoint x) (A.adjoint (Q y))

set_option maxHeartbeats 16000000 in
lemma zero_leak (h : PairingSymmetry D j)
    (s : Finset (LabelFamily D)) (hs : s ⊆ D.goodTupleFamilies) :
    (labelCut D j s)ᗮ.starProjection.toLinearMap ∘ₗ explicitMap D j ∘ₗ
      (explicitMap D j).adjoint ∘ₗ (labelCut D j s).subtype = 0 := by
  apply LinearMap.ext
  intro x
  let A := explicitMap D j
  change (labelCut D j s)ᗮ.starProjection (A (A.adjoint x.val)) = 0
  apply (V017.starProjection_eq_zero_iff_mem_orthogonal _ _).mpr
  intro y hy
  have he := labelIdemSum_central D s
  have eq := h s hs y x.val
  change inner ℂ (A.adjoint (sourceLabelProj D j _ he y)) (A.adjoint x.val) =
    inner ℂ (A.adjoint y) (A.adjoint (sourceLabelProj D j _ he x.val)) at eq
  rw [sourceLabelProj_kill D j _ he y hy, sourceLabelProj_fix D j _ he x.val x.property,
    map_zero, inner_zero_left, adjoint_inner_left] at eq
  exact eq.symm

set_option maxHeartbeats 16000000 in
theorem all_label_heights_of_pairing (h : ∀ j, PairingSymmetry D j) :
    ∃ θ, D.IsFitFamily θ ∧ ∀ (j : D.LiftIndex) (s : Finset (LabelFamily D)),
      s ⊆ D.goodTupleFamilies →
      HeightLe ((finrank ℂ (labelCut D j s) : ℝ) * (D.k * (D.logB * D.B₀ - D.dirCost)))
        (fun ι ↦ cutVolume j (labelCut D j s) 1 /
          cutVolume j (labelCut D j s) ((θ ι).powTwist j)) := by
  obtain ⟨θ,hf,hd,ha⟩ := exists_isFitFamily_with_cut_auxiliary D
  refine ⟨θ,hf,?_⟩
  intro j
  obtain ⟨γ,A,gl,hA,H,ad,sur,tst,hint,arch⟩ := exists_comparison_forms_explicit (D := D) j
  intro s hs
  have e := heightLe_label_cut_fixed_comparison D j θ hf hd ha γ A gl H ad sur tst hint arch s hs
  change A = explicitMap D j at hA
  rw [hA, LinearMap.range_eq_bot.mpr (zero_leak D j (h j) s hs), finrank_bot] at e
  simpa using e

end V018
#print axioms V018.zero_leak
#print axioms V018.all_label_heights_of_pairing
