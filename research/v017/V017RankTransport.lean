import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Transport of the actual leakage rank across a non-isometric common lift.
No Gram inverse or diagonalization of the comparison operator is required. -/
noncomputable section
open Module LinearMap Submodule

namespace V017
variable {H V T : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [Module.Finite ℂ H] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Module.Finite ℂ V] [NormedAddCommGroup T] [InnerProductSpace ℂ T]
  [Module.Finite ℂ T]

lemma rank_eq_of_ker_eq (f : H →ₗ[ℂ] V) (g : H →ₗ[ℂ] T)
    (h : f.ker = g.ker) :
    finrank ℂ f.range = finrank ℂ g.range := by
  have hf := f.finrank_range_add_finrank_ker
  have hg := g.finrank_range_add_finrank_ker
  rw [h] at hf
  omega

/-- Adjoint transfer of the vanishing complementary component. -/
lemma orthogonal_map_iff_adjoint (u : H →ₗ[ℂ] V) (R : Submodule ℂ H) (x : V) :
    x ∈ (R.map u)ᗮ ↔ u.adjoint x ∈ Rᗮ := by
  constructor
  · intro hx z hz
    rw [adjoint_inner_right]
    exact hx (u z) ⟨z, hz, rfl⟩
  · intro hx z hz
    obtain ⟨y, hy, rfl⟩ := hz
    rw [← adjoint_inner_right]
    exact hx y hy

lemma starProjection_eq_zero_iff_mem_orthogonal (R : Submodule ℂ V) (x : V) :
    R.starProjection x = 0 ↔ x ∈ Rᗮ := by
  rw [← R.orthogonalProjectionOnto_eq_zero_iff]
  constructor
  · intro h
    apply Subtype.ext
    change (↑(R.orthogonalProjectionOnto x) : V) = 0 at h
    exact h
  · intro h
    change (↑(R.orthogonalProjectionOnto x) : V) = 0
    rw [h, Submodule.coe_zero]

/-- Exact rank identity on the common source cut, with Y = u(S^perp).
This statement has no isometry hypothesis and allows non-invariant A A*. -/
theorem rank_transport (u : H →ₗ[ℂ] V) (X : T →ₗ[ℂ] V)
    (A : T →ₗ[ℂ] H) (γ : ℂ) (hγ : γ ≠ 0)
    (had : u.adjoint ∘ₗ X = γ • A) (S : Submodule ℂ H) :
    finrank ℂ (((Sᗮ.map u).starProjection.toLinearMap ∘ₗ X ∘ₗ
      X.adjoint ∘ₗ u ∘ₗ S.subtype).range) =
    finrank ℂ ((Sᗮ.starProjection.toLinearMap ∘ₗ A ∘ₗ
      A.adjoint ∘ₗ S.subtype).range) := by
  have had' : X.adjoint ∘ₗ u = (star γ) • A.adjoint := by
    simpa [map_smulₛₗ] using congrArg LinearMap.adjoint had
  have hcomp (s : H) :
      u.adjoint (X (X.adjoint (u s))) = (star γ * γ) • (A (A.adjoint s)) := by
    have h₁ := LinearMap.congr_fun had' s
    have h₂ := LinearMap.congr_fun had (A.adjoint s)
    change X.adjoint (u s) = star γ • A.adjoint s at h₁
    change u.adjoint (X (A.adjoint s)) = γ • A (A.adjoint s) at h₂
    rw [h₁, map_smul, map_smul, h₂, smul_smul]
  apply rank_eq_of_ker_eq
  ext s
  simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply,
    ContinuousLinearMap.coe_coe, starProjection_eq_zero_iff_mem_orthogonal]
  rw [orthogonal_map_iff_adjoint, hcomp]
  constructor
  · intro h
    have hn : star γ * γ ≠ 0 := mul_ne_zero (by simpa using hγ) hγ
    have hh := (Sᗮ)ᗮ.smul_mem (star γ * γ)⁻¹ h
    rw [smul_smul, inv_mul_cancel₀ hn, one_smul] at hh
    exact hh
  · intro h
    exact (Sᗮ)ᗮ.smul_mem _ h

/-- A self-adjoint intertwining maps the two orthogonal source sectors
to orthogonal target sectors. -/
lemma image_sectors_orthogonal (u : H →ₗ[ℂ] V) (P : H →ₗ[ℂ] H)
    (Q : V →ₗ[ℂ] V) (S : Submodule ℂ H)
    (hQu : Q ∘ₗ u = u ∘ₗ P) (hQ : Q.IsSymmetric)
    (hP : ∀ s ∈ S, P s = s) (hP' : ∀ s ∈ Sᗮ, P s = 0) :
    Sᗮ.map u ≤ (S.map u)ᗮ := by
  intro x hx y hy
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  have h₁ := LinearMap.congr_fun hQu b
  have h₂ := LinearMap.congr_fun hQu a
  change Q (u b) = u (P b) at h₁
  change Q (u a) = u (P a) at h₂
  rw [hP b hb] at h₁
  rw [hP' a ha, map_zero] at h₂
  calc
    inner ℂ (u b) (u a) = inner ℂ (Q (u b)) (u a) := by rw [h₁]
    _ = inner ℂ (u b) (Q (u a)) := hQ _ _
    _ = 0 := by rw [h₂, inner_zero_right]

/-- Identification of the leakage space, using the full source decomposition
and orthogonality of its images. No injectivity of the lift is required. -/
lemma image_orthogonal_eq_cut_complement (u : H →ₗ[ℂ] V)
    (S : Submodule ℂ H) (ho : Sᗮ.map u ≤ (S.map u)ᗮ) :
    Sᗮ.map u = u.range ⊓ (S.map u)ᗮ := by
  apply le_antisymm
  · exact le_inf (by rintro x ⟨a, ha, rfl⟩; exact ⟨a,rfl⟩) ho
  · rintro x ⟨⟨a,rfl⟩,ha⟩
    obtain ⟨b,hb,c,hc,h⟩ := S.exists_add_mem_mem_orthogonal a
    have hb' : u b ∈ S.map u := ⟨b,hb,rfl⟩
    have hc' : u c ∈ (S.map u)ᗮ := ho ⟨c,hc,rfl⟩
    have hborth : u b ∈ (S.map u)ᗮ := by
      have hh := (S.map u)ᗮ.sub_mem ha hc'
      simpa [h,map_add] using hh
    have hz : u b = 0 := inner_self_eq_zero.mp (hborth _ hb')
    refine ⟨c,hc,?_⟩
    simp [h,map_add,hz]

end V017

#print axioms V017.rank_eq_of_ker_eq
#print axioms V017.orthogonal_map_iff_adjoint
#print axioms V017.starProjection_eq_zero_iff_mem_orthogonal
#print axioms V017.rank_transport
#print axioms V017.image_sectors_orthogonal
#print axioms V017.image_orthogonal_eq_cut_complement
