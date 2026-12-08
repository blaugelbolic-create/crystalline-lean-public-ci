import New.Selmer.FitTwistsExist
import New.Selmer.V017RankTransport

/-! Label projector obligations, derived from the pinned source. -/
noncomputable section
open Module LinearMap Submodule Finset Complex Space LevelPlaces.LevelForm
  MonoidHom ComplexOrder Gf Representation

namespace V017

/-- Sums of mutually orthogonal idempotents act as zero or identity on
each individual range. This discharges the binary requirement of the
strengthened fit-family supply for actual label projectors. -/
lemma sum_idempotents_binary {I R V : Type} [Ring R] [Algebra ℂ R]
    [AddCommGroup V] [Module ℂ V]
    (e : I → R) (he : OrthogonalIdempotents e)
    (f : R →ₐ[ℂ] Module.End ℂ V) (s : Finset I) (c : I)
    (y : V) (hy : y ∈ (f (e c)).range) :
    f (∑ b ∈ s, e b) y = y ∨ f (∑ b ∈ s, e b) y = 0 := by
  classical
  obtain ⟨z,rfl⟩ := hy
  have h : (∑ b ∈ s, e b) * e c = if c ∈ s then e c else 0 := by
    simp [Finset.sum_mul, he.mul_eq]
  rw [← Module.End.mul_apply, ← map_mul, h]
  by_cases hc : c ∈ s <;> simp [hc]

/-- Recover exactly the same Weyl-gauge lattice used by the comparison
forms from the smooth-form lattice in exists_baseLevel. -/
lemma label_clearing_integral {ℓ} [ThePrime ℓ] [PadicIso ℓ] {P} {D : Data P}
    {r n} [Fintype r] [Fintype n] [Nonempty n]
    {O : AuxPair _ r n} {ϑ c} (h : IsApt O c ϑ)
    (hQ : IsAuxiliary (badPlaces D ℓ) ϑ.Q)
    (y : O.FormV) (hy : y ∈ integralForms ⟨complexToCp ιℓ⟩) :
    D.chosenGroupOrder • tupleProj O c y ∈ integralForms ⟨complexToCp ιℓ⟩ := by
  obtain ⟨J,B,sp,j,co⟩ := exists_baseLevel h hQ
  have h' := j y (fun _ hg ↦ by
    simpa using! (weylGauge_le_one_iff (ι := _) _ hg).1 (hy _))
  intro g
  exact weylGauge_le_one_of_integralAbove (ι := _) _
    (by
      intro x hx i
      have hi := h' x hx i
      change ‖ιℓ ((D.chosenGroupOrder • tupleProj O c y).toSmoothForm x i)‖ ≤ 1
      simpa [nsmul_eq_mul] using hi) g

/-- Self-adjoint projections preserve a test if they preserve its defining
intersection. This uses the actual IsTested predicate. -/
lemma isTested_map_of_symmetric {E r n} [Field E] [CMType E] [WeilData E]
    [Fintype r] [Fintype n] (O : AuxPair E r n)
    (e₀ : MonoidAlgebra ℂ (O.ChosenGL r)) (W : Submodule ℂ O.FormV)
    (Q : O.FormV →ₗ[ℂ] O.FormV) (hQ : Q.IsSymmetric)
    (hW : ∀ x ∈ W, Q x ∈ W)
    (hM : ∀ w hw hS, ∀ x ∈ (O.groupAlgAction e₀).range ⊓
      (O.heckePolyOnForms (w := w) hw hS (O.testValue w)).ker,
      Q x ∈ (O.groupAlgAction e₀).range ⊓
        (O.heckePolyOnForms (w := w) hw hS (O.testValue w)).ker)
    {y : O.FormV} (hy : O.IsTested e₀ Wᗮ y) :
    O.IsTested e₀ Wᗮ (Q y) := by
  intro w hw hS x hx
  rw [← hQ x y]
  apply hy w hw hS
  refine ⟨hM w hw hS x hx.1, ?_⟩
  intro z hz
  rw [← hQ z x]
  exact hx.2 (Q z) (hW z hz)

/-- Projection identity onto the retained subspace, without requiring the
group-algebra projector to equal the retained projection on all forms. -/
lemma retain_projection_of_symmetric {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [Module.Finite ℂ V] (Z : Submodule ℂ V)
    (Q : V →ₗ[ℂ] V) (hQ : Q.IsSymmetric)
    (hZ : ∀ z ∈ Z, Q z = z) (y : V) :
    Z.starProjection (Q y) = Z.starProjection y := by
  apply Z.eq_starProjection_of_mem_orthogonal (Z.starProjection_apply_mem y)
  intro z hz
  rw [inner_sub_right, ← hQ z y, hZ z hz]
  have h := Z.sub_starProjection_mem_orthogonal y z hz
  rw [inner_sub_right] at h
  exact h

lemma leak_projection_of_symmetric {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [Module.Finite ℂ V] (Y : Submodule ℂ V)
    (Q : V →ₗ[ℂ] V) (hQ : Q.IsSymmetric)
    (hY : ∀ z ∈ Y, Q z = 0) (y : V) :
    Y.starProjection (Q y) = 0 := by
  apply (starProjection_eq_zero_iff_mem_orthogonal Y _).2
  intro z hz
  rw [← hQ z y, hY z hz, inner_zero_left]

/-- Central-idempotent contraction for EVERY conjugated class-sum norm.
No ordinary-complex-to-conjugate isometry assumption is used. -/
lemma normSqAt_centralProj_le {E r n} [Field E] [CMType E] [WeilData E]
    [Fintype r] [Fintype n] (O : AuxPair E r n)
    (e : MonoidAlgebra ℂ (O.ChosenGL r)) (he : IsCentralProj e)
    (σ : ℂ ≃+* ℂ) (y : O.FormV) :
    normSqAt (O.groupAlgAction e y) σ ≤ normSqAt y σ := by
  let Q := O.groupAlgAction e
  have hQQ : Q (Q y) = Q y := by
    change (O.groupAlgAction e) ((O.groupAlgAction e) y) = _
    rw [← Module.End.mul_apply, ← map_mul, he.1.eq]
  have h1 : innerAt σ (Q y) (y - Q y) = 0 := by
    have h := O.innerAt_groupAlgAction he σ (Q y) y
    change innerAt σ (Q (Q y)) y = innerAt σ (Q y) (Q y) at h
    rw [hQQ] at h
    rw [map_sub, h, sub_self]
  have h2 : innerAt σ (y-Q y) (Q y) = 0 := by
    have h := O.innerAt_groupAlgAction he σ y (Q y)
    change innerAt σ (Q y) (Q y) = innerAt σ y (Q (Q y)) at h
    rw [hQQ] at h
    simp only [map_sub, LinearMap.sub_apply, h, sub_self]
  have hsum : Q y + (y-Q y) = y := by abel
  have hdecomp : innerAt σ y y =
      innerAt σ (Q y) (Q y) + innerAt σ (y-Q y) (y-Q y) := by
    conv_lhs => rw [← hsum]
    simp only [map_add, LinearMap.add_apply, h1, h2, add_zero, zero_add]
  have e' (x : O.FormV) : normSqAt x σ = (σ (x.innerAt σ x)).re := by
    simpa [innerAt_eq_stdClassSum] using! (map_classSum reLm _).symm
  have hn : 0 ≤ normSqAt (y-Q y) σ := by
    unfold normSqAt classSum
    exact finsum_nonneg (by simp [smul_nonneg])
  have heq : normSqAt y σ = normSqAt (Q y) σ + normSqAt (y-Q y) σ := by
    rw [e' y, e' (Q y), e' (y-Q y), hdecomp, map_add, Complex.add_re]
  change normSqAt (Q y) σ ≤ normSqAt y σ
  linarith

end V017

#print axioms V017.sum_idempotents_binary
#print axioms V017.label_clearing_integral
#print axioms V017.isTested_map_of_symmetric
#print axioms V017.retain_projection_of_symmetric
#print axioms V017.leak_projection_of_symmetric
#print axioms V017.normSqAt_centralProj_le
