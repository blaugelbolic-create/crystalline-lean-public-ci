import New.Rows.LiftVolumeHeight
import New.Selmer.V016Core
/-! Source-specific repair interface for the actual Auerbach determinant.
The repair hypothesis is explicit; it does not assert the DVR length bound. -/
open Module Complex Fint LinearMap Matrix MonoidHom Submodule LevelPlaces.LevelForm ComplexOrder Gf Representation

namespace V016
variable {E r n} [Field E] [CMType E] [WeilData E] [Fintype r] [Fintype n]
  {ℓ : ℕ} [Fact ℓ.Prime]
  (ι : ℂ ≃+* PadicAlgCl ℓ) (O : AuxPair E r n)
  (e₀ : MonoidAlgebra ℂ (O.ChosenGL r)) (Z L : Submodule ℂ O.FormV)

/-- Full-tested integral second columns admit cut-tested integral replacements.
The correction matrix acts on the right, and its cost is its determinant
valuation. -/
def CutRepair (κ : ℝ) := ∀ d, finrank ℂ Z = d → ∀ y y' : Fin d → O.FormV,
    (∀ a (j : PadicPlace ℓ), y a ∈ integralForms j) →
    (∀ b, y' b ∈ integralForms ⟨(algebraMap _ ℂ_[ℓ]).comp ι.toRingHom⟩ ∧
      O.IsTested e₀ Lᗮ (y' b)) →
    ∃ (U : Matrix (Fin d) (Fin d) ℂ) (z : Fin d → O.FormV),
      (∀ b, z b ∈ integralForms ⟨(algebraMap _ ℂ_[ℓ]).comp ι.toRingHom⟩ ∧
        O.IsTested e₀ Zᗮ (z b)) ∧
      (Matrix.of fun a b ↦ inner ℂ (y a) (Z.starProjection (z b))) =
        (Matrix.of fun a b ↦ inner ℂ (y a) (Z.starProjection (y' b))) * U ∧
      Real.exp (-κ) ≤ ‖ι U.det‖

lemma repaired_denominator_bound (β κ : ℝ) (h : DenominatorLe ι O e₀ Z β)
    (repair : CutRepair ι O e₀ Z L κ) :
    ∀ d, finrank ℂ Z = d → ∀ y y' : Fin d → O.FormV,
    (∀ a (j : PadicPlace ℓ), y a ∈ integralForms j) →
    (∀ b, y' b ∈ integralForms ⟨(algebraMap _ ℂ_[ℓ]).comp ι.toRingHom⟩ ∧
      O.IsTested e₀ Lᗮ (y' b)) →
    ‖ι (Matrix.of fun a b ↦ inner ℂ (y a) (Z.starProjection (y' b))).det‖ ≤
      Real.exp (d * (Fintype.card r * β) + κ) := by
  intro d hd y y' hi hj
  obtain ⟨U,z,hz,hmat,hU⟩ := repair d hd y y' hi hj
  have hdet := h d hd y z hi hz
  rw [hmat, Matrix.det_mul, map_mul, norm_mul] at hdet
  exact one_sided_cost _ _ _ _ (norm_nonneg _) hU hdet

/-- Repair is needed only for the image of the actual comparison operator. -/
def CutRepairIn (B : Submodule ℂ O.FormV) (κ : ℝ) := ∀ d, finrank ℂ Z = d → ∀ y y' : Fin d → O.FormV,
    (∀ a (j : PadicPlace ℓ), y a ∈ integralForms j) →
    (∀ b, y' b ∈ integralForms ⟨(algebraMap _ ℂ_[ℓ]).comp ι.toRingHom⟩ ∧
      O.IsTested e₀ Lᗮ (y' b)) →
    (∀ b, y' b ∈ B) →
    ∃ (U : Matrix (Fin d) (Fin d) ℂ) (z : Fin d → O.FormV),
      (∀ b, z b ∈ integralForms ⟨(algebraMap _ ℂ_[ℓ]).comp ι.toRingHom⟩ ∧
        O.IsTested e₀ Zᗮ (z b)) ∧
      (Matrix.of fun a b ↦ inner ℂ (y a) (Z.starProjection (z b))) =
        (Matrix.of fun a b ↦ inner ℂ (y a) (Z.starProjection (y' b))) * U ∧
      Real.exp (-κ) ≤ ‖ι U.det‖

lemma repaired_denominator_bound_in (B : Submodule ℂ O.FormV) (β κ : ℝ) (h : DenominatorLe ι O e₀ Z β)
    (repair : CutRepairIn ι O e₀ Z L B κ) :
    ∀ d, finrank ℂ Z = d → ∀ y y' : Fin d → O.FormV,
    (∀ a (j : PadicPlace ℓ), y a ∈ integralForms j) →
    (∀ b, y' b ∈ integralForms ⟨(algebraMap _ ℂ_[ℓ]).comp ι.toRingHom⟩ ∧
      O.IsTested e₀ Lᗮ (y' b)) →
    (∀ b, y' b ∈ B) →
    ‖ι (Matrix.of fun a b ↦ inner ℂ (y a) (Z.starProjection (y' b))).det‖ ≤
      Real.exp (d * (Fintype.card r * β) + κ) := by
  intro d hd y y' hi hj hB
  obtain ⟨U,z,hz,hmat,hU⟩ := repair d hd y y' hi hj hB
  have hdet := h d hd y z hi hz
  rw [hmat, Matrix.det_mul, map_mul, norm_mul] at hdet
  exact one_sided_cost _ _ _ _ (norm_nonneg _) hU hdet
end V016

open Module ComplexConjugate Finset Function PolyRep IsAlgClosed LinearMap Matrix NumberField
  AuxPair Real Space LevelPlaces.LevelForm
open V016

namespace Data
variable {T U V} [NormedAddCommGroup T] [InnerProductSpace ℂ T] [Module.Finite ℂ T]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [Module.Finite ℂ U] [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] [Module.Finite ℂ V] {gl : T →ₗ[ℂ] V} {u : U →ₗ[ℂ] V} {A} {γ : ℂ} (k : ℂ)


variable {P} {D : Data P} {j : D.LiftIndex} {ϑ : D.Twist} {gl : Tables j →ₗ[ℂ]
  (D.auxPair ϑ j).FormV} {L Lfull : Submodule ℂ (D.auxPair ϑ j).FormV}
  {β : ℝ} (sep : ∀ z : L, gl.adjoint z.1 = 0 → z = 0)
  (tst : ∀ z : L, (D.auxPair ϑ j).IsTested D.e₀ Lfullᗮ (gl (gl.adjoint z.1)))


set_option maxHeartbeats 16000000 in
include sep tst in
lemma norm_det_compressedGramOp_padic_le_repaired_in (ι : PrimePadicIso) (int : ∀ ζ (φ : PadicPlace ι.1),
  (∀ a, weylGauge (ι := ⟨φ.ιₚ.comp conj⟩) _ 0
  a.2.out (star (ζ a)) ≤ 1) → gl ζ ∈ integralForms φ) (h : DenominatorLe ι.2 _ D.e₀ L β)
  (κ : ℝ) (repair : CutRepairIn ι.2 _ D.e₀ L Lfull
    (LinearMap.range (gl ∘ₗ gl.adjoint.domRestrict L)) κ) :
  ‖ι.2 (compressedGramOp (smallHookNumber j) L gl).det‖ ≤ Real.exp (finrank ℂ L * (D.r * β) + κ) := by
  choose δ hγ _ using fun c : D.SmallClasses ↦ exists_mul_mem_integralAbove ι.1 c.out 1
  let f (a : _ × _) : Tables j := .toLp 2 fun b ↦ (star (weightRep _ 0 _ (δ b.2)⁻¹
    (star (((ite (b = a.1) (of fun i k ↦ fockPairing ℤ (nablaBasis ℤ _ _ i)
    (nablaBasis ℤ _ (untwistedAuxPair j).colsMinus k)) 0).map (↑)).col a.2))) :)
  have Y a ζ : inner ℂ (f a) ζ = smallHookNumber j * conj (weightRep _ 0 _ (δ a.1.2) (star (ζ a.1))
    a.2) := by erw [PiLp.inner_apply, Fintype.sum_eq_single a.1, show inner .. = gramForm _ _ from
    dotProduct_comm .., ← conj_gramForm, ← star_star (R := _ → ℂ) (ζ _), ← gramForm_map_weightRep
    (e := 0) conj (δ a.1.2)] <;> simp +contextual [f, comp_def, gramForm_apply, ← mulVec_single_one,
    -mulVec_single, ← map_mul_intCast, weylGram_mul_fockPairing, ← diagonal_intCast]
  choose c z e hz using exists_auerbach (finBasis ..) (fun a ↦ innerₛₗ ℂ (f a) ∘ₗ
    gl.adjoint.domRestrict _) (fun v h ↦ sep v (PiLp.ext fun c ↦ star_injective (R := _ → ℂ)
    ((Representation.apply_bijective ..).1 (by ext; simpa [Y] using h (c, _)))))
    (complexToCp ι.2) fun _ ↦ continuous_bot
  let v : Fin (finrank ℂ L) → (D.auxPair ϑ j).FormV :=
    fun a ↦ gl (gl.adjoint (((smallHookNumber j : ℂ) • z a : L) : (D.auxPair ϑ j).FormV))
  have hv_range (a : Fin (finrank ℂ L)) :
      v a ∈ LinearMap.range (gl ∘ₗ gl.adjoint.domRestrict L) :=
    ⟨(smallHookNumber j : ℂ) • z a, rfl⟩
  have hrepair := repaired_denominator_bound_in ι.2 _ D.e₀ L Lfull
    (LinearMap.range (gl ∘ₗ gl.adjoint.domRestrict L)) β κ h repair
  convert card_rowIndex D ▸ hrepair _ rfl (gl ∘ f ∘ c) v ?_ (fun a ↦
    ⟨?_, tst ((smallHookNumber j : ℂ) • z a)⟩) hv_range using 1
  any_goals intros; apply int; intro; rw [← weylGauge_embFin, @weylGauge_le_one_iff (hk := hγ _)]
  simp [v, ← det_toMatrix z, toMatrix_apply, ← z.coord_apply, e, compressedGramOp, adjoint_inner_right,
    det_apply]
  · simp [f, IsUltrametricDist.norm_intCast_le_one]
  simpa [v, Y] using fun i ↦ hz (_, i) a

set_option maxHeartbeats 16000000 in
include sep tst in
/-- The previous universal repair interface is still a valid sufficient
condition, but is no longer needed for the rank-sensitive consumer. -/
lemma norm_det_compressedGramOp_padic_le_repaired (ι : PrimePadicIso) (int : ∀ ζ (φ : PadicPlace ι.1),
  (∀ a, weylGauge (ι := ⟨φ.ιₚ.comp conj⟩) _ 0
  a.2.out (star (ζ a)) ≤ 1) → gl ζ ∈ integralForms φ) (h : DenominatorLe ι.2 _ D.e₀ L β)
  (κ : ℝ) (repair : CutRepair ι.2 _ D.e₀ L Lfull κ) :
  ‖ι.2 (compressedGramOp (smallHookNumber j) L gl).det‖ ≤
    Real.exp (finrank ℂ L * (D.r * β) + κ) := by
  apply norm_det_compressedGramOp_padic_le_repaired_in sep tst ι int h κ
  intro d hd y y' hi hj _
  exact repair d hd y y' hi hj

end Data
#print axioms V016.repaired_denominator_bound
#print axioms Data.norm_det_compressedGramOp_padic_le_repaired

#print axioms V016.repaired_denominator_bound_in
#print axioms Data.norm_det_compressedGramOp_padic_le_repaired_in
