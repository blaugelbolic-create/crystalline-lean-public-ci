import New.Selmer.V016CutRepair
import New.Selmer.V017PivotSelection

open Module Complex Fint LinearMap Matrix MonoidHom Submodule LevelPlaces.LevelForm ComplexOrder Gf Representation

namespace V017
variable {E r n} [Field E] [CMType E] [WeilData E] [Fintype r] [Fintype n]
  {ℓ : ℕ} [Fact ℓ.Prime]
  (ι : ℂ ≃+* PadicAlgCl ℓ) (O : AuxPair E r n)
  (e₀ : MonoidAlgebra ℂ (O.ChosenGL r)) (Z W B : Submodule ℂ O.FormV)

/-- Full-space tested forms form a complex linear subspace. -/
def testedSpace : Submodule ℂ O.FormV where
  carrier := {y | O.IsTested e₀ Wᗮ y}
  zero_mem' := fun w hw hS ↦ Submodule.zero_mem _
  add_mem' hx hy := fun w hw hS ↦ Submodule.add_mem _ (hx w hw hS) (hy w hw hS)
  smul_mem' a x hx := fun w hw hS ↦ Submodule.smul_mem _ a (hx w hw hS)

lemma mem_testedSpace (y : O.FormV) :
    y ∈ testedSpace O e₀ W ↔ O.IsTested e₀ Wᗮ y := Iff.rfl

/-- Apply the verified orthogonal cut lemma to every actual Hecke test. -/
lemma isTested_cut_of_full (hZW : Z ≤ W)
    (hW : ∀ w hw hS, W ≤ (O.groupAlgAction e₀).range ⊓
      (O.heckePolyOnForms (w := w) hw hS (O.testValue w)).ker)
    {y : O.FormV} (hy : O.IsTested e₀ Wᗮ y)
    (hY : y ∈ (W ⊓ Zᗮ)ᗮ) : O.IsTested e₀ Zᗮ y := by
  intro w hw hS
  exact cut_test_of_full Z W _ hZW (hW w hw hS) y (hy w hw hS) hY

/-- Exact source-compatible local repair. All first columns remain untouched.
The scalar clearing map E' must preserve integrality and the full test, and
its action on the retained and discarded components must be as stated.
The cost is bounded by the dimension of the image of the ACTUAL comparison
column subspace B under the complementary projection. -/
lemma cutRepairIn_of_rank (hZW : Z ≤ W)
    (hW : ∀ w hw hS, W ≤ (O.groupAlgAction e₀).range ⊓
      (O.heckePolyOnForms (w := w) hw hS (O.testValue w)).ker)
    (E' : O.FormV →ₗ[ℂ] O.FormV) (a : ℂ)
    (hEint : ∀ y, y ∈ integralForms ⟨complexToCp ι⟩ →
      E' y ∈ integralForms ⟨complexToCp ι⟩)
    (hEtest : ∀ y, O.IsTested e₀ Wᗮ y → O.IsTested e₀ Wᗮ (E' y))
    (hret : ∀ y, Z.starProjection (E' y) = a • Z.starProjection y)
    (hleak : ∀ y, (W ⊓ Zᗮ).starProjection (E' y) = 0)
    (κ : ℝ)
    (hcost : ∀ t : ℕ, t ≤ finrank ℂ (B.map (W ⊓ Zᗮ).starProjection.toLinearMap) →
      Real.exp (-κ) ≤ ‖ι a‖ ^ t) :
    V016.CutRepairIn ι O e₀ Z W B κ := by
  classical
  intro d hd y y' hi hj hB
  let place : PadicPlace ℓ := ⟨complexToCp ι⟩
  let good (x : O.FormV) : Prop := x ∈ integralForms place ∧
    x ∈ testedSpace O e₀ W
  have hzero : good 0 := ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
  have hadd (x z : O.FormV) (hx : good x) (hz : good z) : good (x+z) :=
    ⟨Submodule.add_mem _ hx.1 hz.1, Submodule.add_mem _ hx.2 hz.2⟩
  have hneg (x : O.FormV) (hx : good x) : good (-x) :=
    ⟨Submodule.neg_mem _ hx.1, Submodule.neg_mem _ hx.2⟩
  have hsmul (b : ℂ) (x : O.FormV) (hb : ‖ι.toRingHom b‖ ≤ 1) (hx : good x) :
      good (b • x) := by
    let b' : embValRing (ι := place) := ⟨b, by
      change ‖algebraMap (PadicAlgCl ℓ) ℂ_[ℓ] (ι b)‖ ≤ 1
      rw [← PadicComplex.coe_eq]
      exact (PadicComplex.norm_extends ℓ (ι b)).trans_le hb⟩
    exact ⟨Submodule.smul_mem (integralForms place) b' hx.1,
      Submodule.smul_mem (testedSpace O e₀ W) b hx.2⟩
  let ret := Z.starProjection.toLinearMap
  let leak := (W ⊓ Zᗮ).starProjection.toLinearMap
  have hgood (b : Fin d) : good (y' b) := hj b
  obtain ⟨v,U,hv,hmat,hdet⟩ := family_rank_pairing_repair ι.toRingHom good hzero hadd hneg
    hsmul ret leak E' a (fun x hx ↦ ⟨hEint x hx.1, hEtest x hx.2⟩)
    hret hleak y' hgood (fun i ↦ innerₛₗ ℂ (y i))
  refine ⟨U, v, ?_, hmat, ?_⟩
  · intro j
    refine ⟨(hv j).1.1, isTested_cut_of_full O e₀ Z W hZW hW (hv j).1.2 ?_⟩
    apply (Submodule.orthogonalProjectionOnto_eq_zero_iff).1
    apply Subtype.ext
    have hz := (hv j).2
    change (↑((W ⊓ Zᗮ).orthogonalProjectionOnto (v j)) : O.FormV) = 0 at hz
    exact hz
  · have hspan : Submodule.span ℂ (Set.range (leak ∘ y')) ≤ B.map leak := by
      apply Submodule.span_le.2
      rintro _ ⟨i, rfl⟩
      exact ⟨y' i, hB i, rfl⟩
    rw [hdet, map_pow, norm_pow]
    exact hcost _ (Submodule.finrank_mono hspan)

end V017

open Module ComplexConjugate Finset Function PolyRep IsAlgClosed LinearMap Matrix NumberField
  AuxPair Real Space LevelPlaces.LevelForm

namespace Data
variable {P} {D : Data P} {j : D.LiftIndex} {ϑ : D.Twist} {gl : Tables j →ₗ[ℂ]
  (D.auxPair ϑ j).FormV} {L Lfull : Submodule ℂ (D.auxPair ϑ j).FormV}
  {β : ℝ} (sep : ∀ z : L, gl.adjoint z.1 = 0 → z = 0)
  (tst : ∀ z : L, (D.auxPair ϑ j).IsTested D.e₀ Lfullᗮ (gl (gl.adjoint z.1)))

set_option maxHeartbeats 16000000 in
include sep tst in
/-- The upstream spectral determinant argument on a cut, using the
full-space tested forms and a conjugate-uniform projection comparison. -/
lemma norm_det_compressedGramOp_arch_le_cut (e : Lfull = (D.goodLift ϑ j).range)
  (hproj : ∀ y σ, normSqAt (L.starProjection y) σ ≤ normSqAt (Lfull.starProjection y) σ)
  (S : ∀ ζ σ, smallHookNumber j * (gl ζ).normSqAt σ ≤ Real.exp β * ∑ a, weylNormSq (σ ∘ ζ a))
  (σ : ℂ ≃+* ℂ) :
  ‖σ (compressedGramOp (smallHookNumber j) L gl).det‖ ≤ Real.exp (finrank ℂ L * β) := by
  erw [← place_apply σ.toRingHom, End.det_eq_prod_roots_charpoly_of_splits (splits _), Real.exp_nat_mul,
    map_multiset_prod, ← charpoly_natDegree, ← card_roots_eq_natDegree]
  refine Multiset.prod_map_le_pow_card (by simp) fun α h ↦ ((End.hasEigenvalue_iff_isRoot_charpoly
    ..).2 (Polynomial.mem_roots'.1 h).2).exists_hasEigenvector.elim fun z h ↦ ?_
  obtain ⟨w, hw, t⟩ := (frequently_isSplit_notMem_places (D.auxPair ϑ j)).exists
  let ζ := gl.adjoint z
  have := congr(‖σ (inner ℂ (gl (.toLp 2 (star ∘ σ.symm ∘ star ∘ σ ∘ ζ ·)))
    ($h.apply_eq_smul).1)‖).ge
  simp [compressedGramOp, ← adjoint_inner_right gl _ z, ← le_div_iff₀'] at this S
  grw [show σ (inner ..) = ∑ i, weylNormSq (σ <| ζ i ·) by simp [ζ, inner, coe_weylNormSq,
    dotProduct, mulVec, mul_comm (conj _)], norm_map_inner_le, hproj,
    normSqAt_starProjection_le _ hw t
    D.isCentralProj_e₀ (e ▸ D.range_goodLift_le fun _ _ a _ k m ↦ ⟨D.range_tupleIdem_le k m,
    heckePolyOnForms_testValue_eq_zero _ _ (D.lifts_auxLift _ a.2)⟩) (tst z), S, S] at this
  simpa [ζ, comp_def, abs_of_pos, field, ↓Complex.norm_real, le_of_lt, (sum_pos' (by simp)
    ((not_forall.1 (h.2 ∘ sep z ∘ PiLp.ext)).imp (⟨mem_univ ·,
    weylGram_posDef.re_dotProduct_pos <| by simpa [funext_iff, SmallFormValues] using! ·⟩)) : 0 <
    ∑ i, weylNormSq (σ <| ζ i ·)), Real.exp_pos] using this
end Data

#print axioms V017.testedSpace
#print axioms V017.isTested_cut_of_full
#print axioms V017.cutRepairIn_of_rank
#print axioms Data.norm_det_compressedGramOp_arch_le_cut
