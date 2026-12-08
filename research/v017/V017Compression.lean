import New.Rows.LiftVolumeHeight

/-! The common comparison determinant for an arbitrary source cut.
The proof is the original determinant identity applied to the restricted
lift. No assumption that the cut reduces the common Gram is needed. -/
noncomputable section
open Module LinearMap Submodule Complex

namespace V017
variable {H V T : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [Module.Finite ℂ H] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Module.Finite ℂ V] [NormedAddCommGroup T] [InnerProductSpace ℂ T]
  [Module.Finite ℂ T]

lemma cut_comparison_adjoint (u : H →ₗ[ℂ] V) (X : T →ₗ[ℂ] V)
    (A : T →ₗ[ℂ] H) (γ : ℂ) (had : u.adjoint ∘ₗ X = γ • A)
    (S : Submodule ℂ H) :
    X.adjoint ∘ₗ u.domRestrict S = star γ • A.adjoint.domRestrict S := by
  have h := Data.adjoint_comp_eq_conj_smul had
  ext s
  exact LinearMap.congr_fun h s.1

/-- Injectivity of the cut comparison follows from the original common
surjection and nonzero twist scalar, not from Gram invariance. -/
lemma cut_comparison_injective (u : H →ₗ[ℂ] V) (X : T →ₗ[ℂ] V)
    (A : T →ₗ[ℂ] H) (γ : ℂ) (hγ : γ ≠ 0)
    (had : u.adjoint ∘ₗ X = γ • A) (hsur : Function.Surjective A)
    (S : Submodule ℂ H) :
    Function.Injective (X.adjoint ∘ₗ u.domRestrict S) := by
  rw [cut_comparison_adjoint u X A γ had S]
  have hA : Function.Injective A.adjoint := by
    intro x y hxy
    apply ext_inner_left ℂ
    intro z
    obtain ⟨t,rfl⟩ := hsur z
    rw [← adjoint_inner_right, ← adjoint_inner_right, hxy]
  intro x y hxy
  apply Subtype.ext
  apply hA
  exact (smul_right_injective _ (by simpa using hγ)) hxy

/-- The nonzero common determinant is exactly the squared norm determinant
of the restriction of A* to S, multiplied by the hook power. -/
lemma cut_compression_identity (u : H →ₗ[ℂ] V) (X : T →ₗ[ℂ] V)
    (A : T →ₗ[ℂ] H) (γ k : ℂ) (had : u.adjoint ∘ₗ X = γ • A)
    (hu : Function.Injective u) (S : Submodule ℂ H) :
    ((u.domRestrict S).normDet ^ 2 : ℂ) *
      (Data.compressedGramOp k (u.domRestrict S).range X).det =
      ((‖γ‖ ^ 2 : ℝ) : ℂ) ^ finrank ℂ S *
        (k ^ finrank ℂ S * ((A.adjoint.domRestrict S).normDet ^ 2 : ℂ)) := by
  have hdim : finrank ℂ (u.domRestrict S).range = finrank ℂ S :=
    LinearMap.finrank_range_of_inj (fun x y h ↦ Subtype.ext (hu h))
  rw [Data.det_compressedGramOp, hdim, cut_comparison_adjoint u X A γ had S,
    LinearMap.normDet_smul, norm_star]
  push_cast
  ring

/-- Separation on the cut in the exact form required by the original
spectral and p-adic consumers. -/
lemma cut_separation (u : H →ₗ[ℂ] V) (X : T →ₗ[ℂ] V)
    (A : T →ₗ[ℂ] H) (γ : ℂ) (hγ : γ ≠ 0)
    (had : u.adjoint ∘ₗ X = γ • A) (hsur : Function.Surjective A)
    (S : Submodule ℂ H) :
    ∀ z : (u.domRestrict S).range, X.adjoint z.1 = 0 → z = 0 := by
  intro z hz
  obtain ⟨s,hs⟩ := z.2
  have h : (X.adjoint ∘ₗ u.domRestrict S) s =
      (X.adjoint ∘ₗ u.domRestrict S) 0 := by
    simpa [LinearMap.comp_apply, hs] using hz
  have he := cut_comparison_injective u X A γ hγ had hsur S h
  apply Subtype.ext
  simpa [he] using hs.symm

end V017

#print axioms V017.cut_comparison_adjoint
#print axioms V017.cut_comparison_injective
#print axioms V017.cut_compression_identity
#print axioms V017.cut_separation
