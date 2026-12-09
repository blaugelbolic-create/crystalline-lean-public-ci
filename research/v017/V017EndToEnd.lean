import New.Selmer.V017CutBridge
import New.Selmer.V017Compression
import New.Selmer.V017GlobalHeight

/-! The original height consumer, now applied to a common cut of good forms.
The cut supply and projector compatibility are explicit inputs. In particular
this theorem does not silently infer them from the full-space fit family. -/
noncomputable section
open Module Complex ComplexConjugate Finset Function LinearMap Submodule
  NumberField AuxPair Real Space LevelPlaces.LevelForm Filter

namespace V017
variable {P} {D : Data P} (j : D.LiftIndex)
  (θ : PrimePadicIso → D.MFoldTwist)
  (S : Submodule ℂ (D.goodForms (D.spaceW j)))

abbrev cutLift (ϑ : D.Twist) := (D.goodLift ϑ j).domRestrict S
abbrev cutSpace (ϑ : D.Twist) := (cutLift j S ϑ).range
def cutVolume (ϑ : D.Twist) : ℂ := ((cutLift j S ϑ).normDet : ℂ)^2

set_option maxHeartbeats 16000000 in
/-- All local and global determinant bounds consumed together at the actual
source height interface. The ONLY cut-specific inputs here are the cut
denominator supply, conjugate projection contraction and local repair at
the actual comparison image. The latter is provided by the rank bridge. -/
lemma heightLe_cut_liftVolume_from_repair (hf : D.IsFitFamily θ)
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
    (β : ℕ → ℝ)
    (hsum : ∀ T : Finset ℕ, (∀ l ∈ T, l.Prime) → T.sum β ≤ D.B₀)
    (hden : ∀ ι : PrimePadicIso, DenominatorLe ι.2 _ D.e₀
      (cutSpace j S ((θ ι).powTwist j)) (β ι.1))
    (hproj : ∀ y σ, normSqAt ((cutSpace j S 1).starProjection y) σ ≤
      normSqAt ((D.goodLift (1 : D.Twist) j).range.starProjection y) σ)
    (n q : ℕ) (hn : n ≠ 0)
    (hrepair : ∀ ι : PrimePadicIso,
      let ϑ := (θ ι).powTwist j
      let L := cutSpace j S ϑ
      V016.CutRepairIn ι.2 _ D.e₀ L (D.goodLift ϑ j).range
        (LinearMap.range (gl ϑ ∘ₗ (gl ϑ).adjoint.domRestrict L))
        ((q : ℝ) * (-Real.log ‖ι.2 (n : ℂ)‖))) :
    HeightLe ((finrank ℂ S : ℝ) * (D.k * (D.logB * D.B₀ - D.dirCost)) +
      (q : ℝ) * Real.log n)
      (fun ι ↦ cutVolume j S 1 / cutVolume j S ((θ ι).powTwist j)) := by
  let d := finrank ℂ S
  let c (ϑ : D.Twist) :=
    (Data.compressedGramOp (smallHookNumber j) (cutSpace j S ϑ) (gl ϑ)).det
  let m := cutVolume j S
  let a (ϑ : D.Twist) : ℂ := ((‖γ ϑ‖ ^ 2 : ℝ) : ℂ)^d
  let common : ℂ := (smallHookNumber j : ℂ)^d * ((A.adjoint.domRestrict S).normDet : ℂ)^2
  have hu (ϑ : D.Twist) : Function.Injective (D.goodLift ϑ j) := by
    simp [Data.auxLift_injective]
  have hdim (ϑ : D.Twist) : finrank ℂ (cutSpace j S ϑ) = d :=
    LinearMap.finrank_range_of_inj (fun x y h ↦ Subtype.ext (hu ϑ h))
  have V (ϑ : D.Twist) : m ϑ * c ϑ = a ϑ * common := by
    exact cut_compression_identity (D.goodLift ϑ j) (gl ϑ) A (γ ϑ)
      (smallHookNumber j) (ad ϑ) (hu ϑ) S
  have hAdj : Function.Injective A.adjoint := by
    intro x y he
    apply ext_inner_left ℂ
    intro z
    obtain ⟨t,rfl⟩ := sur z
    rw [← adjoint_inner_right, ← adjoint_inner_right, he]
  have hA : Function.Injective (A.adjoint.domRestrict S) :=
    fun x y he ↦ Subtype.ext (hAdj he)
  have ha (ϑ : D.Twist) : a ϑ ≠ 0 := by simp [a, (H ϑ).1]
  have hcommon : common ≠ 0 := by
    simp [common, normDet_eq_zero_iff_ker_ne_bot, LinearMap.ker_eq_bot.mpr hA,
      smallHookNumber]
  have hm (ϑ : D.Twist) : m ϑ ≠ 0 :=
    left_ne_zero_of_mul ((V ϑ).trans_ne (mul_ne_zero (ha ϑ) hcommon))
  have hc (ϑ : D.Twist) : c ϑ ≠ 0 :=
    right_ne_zero_of_mul ((V ϑ).trans_ne (mul_ne_zero (ha ϑ) hcommon))
  have sep (ϑ : D.Twist) := cut_separation (D.goodLift ϑ j) (gl ϑ) A (γ ϑ)
    (H ϑ).1 (ad ϑ) sur S
  replace tst ϑ y :=
    (A.adjoint.map_smul ..).trans congr($(Data.adjoint_comp_eq_conj_smul (ad ϑ)) y).symm ▸ tst ϑ _
  have tst' (ϑ : D.Twist) (z : cutSpace j S ϑ) :
      (D.auxPair ϑ j).IsTested D.e₀ (D.goodLift ϑ j).rangeᗮ
        (gl ϑ ((gl ϑ).adjoint z.1)) := by
    obtain ⟨x,hx⟩ := z.2
    rw [← hx]
    exact tst ϑ x.1
  have ha0 (σ : ℂ ≃+* ℂ) : ‖σ (c 1)‖ ≤ Real.exp (d * (2 * (D.r * D.B₀))) := by
    rw [← hdim 1]
    exact Data.norm_det_compressedGramOp_arch_le_cut (sep 1) (tst' 1) rfl hproj arch σ
  have hp (ι : PrimePadicIso) :
      ‖ι.2 ((n : ℂ)^q * c ((θ ι).powTwist j))‖ ≤
        Real.exp (d * (D.r * β ι.1)) := by
    let ϑ := (θ ι).powTwist j
    let x := ‖ι.2 (n : ℂ)‖
    have hx : 0 < x := by simp [x, hn]
    have hb := Data.norm_det_compressedGramOp_padic_le_repaired_in (sep ϑ) (tst' ϑ) ι
      (int ϑ · _ · (hf.1 ι)) (hden ι) _ (hrepair ι)
    rw [hdim ϑ] at hb
    change ‖ι.2 (c ϑ)‖ ≤ Real.exp (d * (D.r * β ι.1) + (q : ℝ) * (-Real.log x)) at hb
    rw [map_mul, map_pow, norm_mul, norm_pow]
    change x^q * ‖ι.2 (c ϑ)‖ ≤ _
    calc
      _ ≤ x^q * Real.exp (d * (D.r * β ι.1) + (q : ℝ) * (-Real.log x)) :=
        mul_le_mul_of_nonneg_left hb (pow_nonneg hx.le _)
      _ = Real.exp (d * (D.r * β ι.1)) := by
        have he : Real.exp ((q : ℝ) * Real.log x) = x ^ q := by
          rw [Real.exp_nat_mul, Real.exp_log hx]
        rw [Real.exp_add, mul_neg, Real.exp_neg, he]
        field_simp
  have hbudget : ∀ᶠ M in atTop, ∑ l ∈ range M with l.Prime, d * (D.r * β l) ≤
      d * (D.r * D.B₀) := .of_forall fun M ↦ by
    simp only [← mul_sum]
    gcongr
    apply hsum
    simp
  have hhecke : HeightLe (d * (10 * D.m * D.x ^ 999 + D.k * (6 * D.B₀ - D.dirCost)))
      (fun ι ↦ a 1 / a ((θ ι).powTwist j)) := by
    have h := (Data.heightLe_inv_heckeValueProd_div hf j).pow d
    apply h.mono le_rfl
    intro ι
    have he := (H ((θ ι).powTwist j)).2
    have he' : ((‖γ ((θ ι).powTwist j)‖ ^ 2 : ℝ) : ℂ) /
        ((‖γ 1‖ ^ 2 : ℝ) : ℂ) =
        Data.heckeValueProd j ((θ ι).powTwist j) / Data.heckeValueProd j 1 := by
      simpa [norm_div, div_pow] using he
    have hratio : a 1 / a ((θ ι).powTwist j) =
        ((Data.heckeValueProd j ((θ ι).powTwist j) / Data.heckeValueProd j 1)⁻¹)^d := by
      rw [← he', inv_div]
      simp [a, div_pow]
    rw [hratio]
    rfl
  have h := heightLe_common_cut_ratio n hn q (m 1) (c 1) (a 1) common
    (fun ι ↦ m ((θ ι).powTwist j)) (fun ι ↦ c ((θ ι).powTwist j))
    (fun ι ↦ a ((θ ι).powTwist j)) (fun ι ↦ hm _) (hc 1) (fun ι ↦ ha _)
    (V 1) (fun ι ↦ V _) _ _ _ (fun l ↦ d * (D.r * β l)) ha0 hp hbudget hhecke
  apply h.mono ?_ (fun _ ↦ le_rfl)
  change (d : ℝ) * (2 * (D.r * D.B₀)) + d * (D.r * D.B₀) + q * Real.log n +
    d * (10 * D.m * D.x ^ 999 + D.k * (6 * D.B₀ - D.dirCost)) ≤
    d * (D.k * (D.logB * D.B₀ - D.dirCost)) + q * Real.log n
  have hscalar : 2 * (D.r * D.B₀) + D.r * D.B₀ +
      (10 * D.m * D.x ^ 999 + D.k * (6 * D.B₀ - D.dirCost)) ≤
      D.k * (D.logB * D.B₀ - D.dirCost) := by
    simpa [mul_sub, add_sub, add_assoc] using D.le_of_hasLogBound
  nlinarith [mul_le_mul_of_nonneg_left hscalar (Nat.cast_nonneg d)]

end V017

#print axioms V017.heightLe_cut_liftVolume_from_repair
