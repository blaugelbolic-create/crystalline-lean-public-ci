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
      change ‖algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]
        (ιℓ ((D.chosenGroupOrder • tupleProj O c y).1.1 x i))‖ ≤ 1
      rw [← PadicComplex.coe_eq, PadicComplex.norm_extends]
      change ‖ιℓ ((D.chosenGroupOrder • (tupleProj O c y).toSmoothForm).1 x i)‖ ≤ 1 at hi
      change ‖ιℓ ((toSmoothForm (D.chosenGroupOrder • tupleProj O c y)).1 x i)‖ ≤ 1
      rw [map_nsmul]
      exact hi) g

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


/-- The actual cut projection is the full projection followed by the
self-adjoint label idempotent, without any additional norm hypothesis. -/
lemma projection_map_idempotent {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [Module.Finite ℂ V] (W : Submodule ℂ V)
    (Q : V →ₗ[ℂ] V) (hQ : Q.IsSymmetric) (hQQ : ∀ x, Q (Q x) = Q x)
    (hW : ∀ x ∈ W, Q x ∈ W) (y : V) :
    (W.map Q).starProjection y = Q (W.starProjection y) := by
  apply (W.map Q).eq_starProjection_of_mem_orthogonal
    ⟨W.starProjection y, W.starProjection_apply_mem y, rfl⟩
  intro z hz
  obtain ⟨w,hw,rfl⟩ := hz
  rw [inner_sub_right, ← hQ (Q w) (W.starProjection y), hQQ w]
  have h := W.sub_starProjection_mem_orthogonal y (Q w) (hW w hw)
  rw [inner_sub_right] at h
  exact h

lemma idempotent_kills_cut_complement {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [Module.Finite ℂ V] (W : Submodule ℂ V)
    (Q : V →ₗ[ℂ] V) (hQ : Q.IsSymmetric) (hQQ : ∀ x, Q (Q x) = Q x)
    {x : V} (hx : x ∈ W ⊓ (W.map Q)ᗮ) : Q x = 0 := by
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [← hQ (Q x) x, hQQ x]
  exact hx.2 (Q x) ⟨x,hx.1,rfl⟩

/-- All good-lift generators are either kept or killed, hence the actual
full lift space is preserved by every binary label projector. -/
lemma binary_preserves_goodLift {P} {D : Data P} {j : D.LiftIndex} (ϑ : D.Twist)
    (Q : (D.auxPair ϑ j).FormV →ₗ[ℂ] (D.auxPair ϑ j).FormV)
    (hb : ∀ c ∈ D.goodTupleFamilies, ∀ z ∈
      ((D.auxPair ϑ j).groupAlgAction (tupleIdem _ c)).range, Q z = z ∨ Q z = 0) :
    ∀ x ∈ (D.goodLift ϑ j).range, Q x ∈ (D.goodLift ϑ j).range := by
  have h : (D.goodLift ϑ j).range ≤ ((D.goodLift ϑ j).range).comap Q := by
    apply D.range_goodLift_le
    intro p y hy c hc hm
    change Q (D.auxLift ϑ j y) ∈ (D.goodLift ϑ j).range
    rcases hb c hc _ hm with hfix | hzero
    · rw [hfix]
      exact ⟨⟨y,hy.1⟩,rfl⟩
    · rw [hzero]
      exact zero_mem _
  exact fun x hx ↦ h hx

/-- The conjugate-uniform comparison needed by the archimedean cut
consumer follows from the actual central idempotent, not an assumed
isometry of the lift. -/
lemma label_cut_projection_bound {E r n} [Field E] [CMType E] [WeilData E]
    [Fintype r] [Fintype n] (O : AuxPair E r n)
    (e : MonoidAlgebra ℂ (O.ChosenGL r)) (he : IsCentralProj e)
    (W : Submodule ℂ O.FormV)
    (hW : ∀ x ∈ W, O.groupAlgAction e x ∈ W) (y : O.FormV) (σ : ℂ ≃+* ℂ) :
    normSqAt ((W.map (O.groupAlgAction e)).starProjection y) σ ≤
      normSqAt (W.starProjection y) σ := by
  have hQ : (O.groupAlgAction e).IsSymmetric := O.innerAt_groupAlgAction he 1
  have hQQ (x : O.FormV) : O.groupAlgAction e (O.groupAlgAction e x) =
      O.groupAlgAction e x := by rw [← Module.End.mul_apply, ← map_mul, he.1.eq]
  rw [projection_map_idempotent W (O.groupAlgAction e) hQ hQQ hW]
  exact normSqAt_centralProj_le O e he σ _

/-- Off-level Hecke operators commute with the entire finite chosen-level
group algebra action, by the original disjoint-support translation proof. -/
lemma groupAlgAction_hecke_commute {E r n} [Field E] [CMType E] [WeilData E]
    [Fintype r] [Fintype n] (O : AuxPair E r n)
    (e : MonoidAlgebra ℂ (O.ChosenGL r)) {w} (hw : star w ≠ w)
    (hS : w ∉ O.places.conjClosure) (X : ℂ) (y : O.FormV) :
    O.heckePolyOnForms hw hS X (O.groupAlgAction e y) =
      O.groupAlgAction e (O.heckePolyOnForms hw hS X y) := by
  have h (g : O.ChosenGL r) (z : O.FormV) :
      O.heckePolyOnForms hw hS X (O.formAction g z) =
        O.formAction g (O.heckePolyOnForms hw hS X z) := by
    apply Subtype.ext
    exact (map_smul ..).trans
      (congrArg _ (map_heckePolyOp (algFormRep _ _ _) X fun _ h ↦ by
        rw [← Module.End.mul_apply,
          ← (commute_supportedOn_trivialOn h (by grind [liftResidue, mem_trivialOn, mem_supportedOn])).map,
          Module.End.mul_apply]).symm)
  change (O.heckePolyOnForms hw hS X) ((O.formAction.asAlgebraHom e) y) =
    (O.formAction.asAlgebraHom e) ((O.heckePolyOnForms hw hS X) y)
  letI : Fintype (O.ChosenGL r) := Fintype.ofFinite _
  rw [asAlgebraHom_eq_sum O.formAction]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, h]

/-- Every central group-algebra action preserves the intersection
defining the actual off-level Hecke test. -/
lemma central_preserves_test_intersection {E r n} [Field E] [CMType E] [WeilData E]
    [Fintype r] [Fintype n] (O : AuxPair E r n)
    (e e₀ : MonoidAlgebra ℂ (O.ChosenGL r)) (he : IsCentralProj e)
    {w} (hw : star w ≠ w) (hS : w ∉ O.places.conjClosure)
    (X : ℂ) (x : O.FormV)
    (hx : x ∈ (O.groupAlgAction e₀).range ⊓ (O.heckePolyOnForms hw hS X).ker) :
    O.groupAlgAction e x ∈ (O.groupAlgAction e₀).range ⊓
      (O.heckePolyOnForms hw hS X).ker := by
  constructor
  · obtain ⟨z,rfl⟩ := hx.1
    refine ⟨O.groupAlgAction e z, ?_⟩
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul,
      he.2.commute]
  · change O.heckePolyOnForms hw hS X (O.groupAlgAction e x) = 0
    rw [groupAlgAction_hecke_commute O e hw hS X x, LinearMap.mem_ker.mp hx.2, map_zero]

end V017

#print axioms V017.sum_idempotents_binary
#print axioms V017.label_clearing_integral
#print axioms V017.isTested_map_of_symmetric
#print axioms V017.retain_projection_of_symmetric
#print axioms V017.leak_projection_of_symmetric
#print axioms V017.normSqAt_centralProj_le

#print axioms V017.projection_map_idempotent
#print axioms V017.idempotent_kills_cut_complement
#print axioms V017.binary_preserves_goodLift
#print axioms V017.label_cut_projection_bound
#print axioms V017.groupAlgAction_hecke_commute
#print axioms V017.central_preserves_test_intersection
