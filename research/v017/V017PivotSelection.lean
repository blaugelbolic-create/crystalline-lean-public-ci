import Lib.General.LinearAlgebra.CommonEigenvectors
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! Rank-sensitive second-family repair for the v0.17 manuscript.
This module is a proof candidate until its kernel and axiom audit passes.
It uses the original Auerbach lemma on the dual of the leakage space.
The coefficient bounds are obtained from that lemma, not assumed. -/

noncomputable section
namespace V017
open Module LinearMap Matrix

/-- A spanning finite family has a selected basis whose expansion coefficients
are integral for the given normed-field embedding. The selected family is
indexed by the dimension of the space, not by the number of input columns. -/
theorem exists_integral_pivots {K V F I J : Type} [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    [NormedField F] [Fintype I] [Fintype J]
    (b : Module.Basis J K V) (v : I → V)
    (hspan : Submodule.span K (Set.range v) = ⊤)
    (φ : K →+* F) :
    ∃ (a : J → I) (c : I → J → K),
      Function.Injective a ∧
      (∀ i, v i = ∑ j, c i j • v (a j)) ∧
      (∀ i j, ‖φ (c i j)‖ ≤ 1) := by
  classical
  let l : I → Module.Dual K (Module.Dual K V) :=
    fun i ↦ Module.Dual.eval K V (v i)
  have hs : ∀ f : Module.Dual K V, (∀ a, l a f = 0) → f = 0 := by
    intro f hf
    have hh : Submodule.span K (Set.range v) ≤ LinearMap.ker f := by
      apply Submodule.span_le.2
      rintro _ ⟨i, rfl⟩
      exact LinearMap.mem_ker.2 (hf i)
    apply LinearMap.ext
    intro x
    have hx : x ∈ LinearMap.ker f :=
      hh (by rw [hspan]; exact Submodule.mem_top)
    simpa using LinearMap.mem_ker.1 hx
  letI : TopologicalSpace I := ⊥
  letI : CompactSpace I := inferInstance
  choose a z e hb using exists_auerbach b.dualBasis l hs φ
    (fun _ ↦ continuous_bot)
  have hδ (k j : J) : z k (v (a j)) = if k = j then 1 else 0 := by
    change l (a j) (z k) = _
    rw [← e j]
    by_cases h : k = j
    · subst j
      simp [Module.Basis.coord_apply]
    · simp [Module.Basis.coord_apply, Finsupp.single_apply, h, eq_comm]
  refine ⟨a, fun i k ↦ z k (v i), ?_, ?_, hb⟩
  · intro i j h
    by_contra hn
    have h₁ := hδ i i
    have h₂ := hδ i j
    rw [h] at h₁
    simp [hn] at h₁ h₂
    exact zero_ne_one (h₂.symm.trans h₁)
  · intro i
    apply (Module.evalEquiv K V).injective
    change Module.Dual.eval K V (v i) =
      Module.Dual.eval K V (∑ j, z j (v i) • v (a j))
    apply z.ext
    intro k
    change z k (v i) = z k (∑ j, z j (v i) • v (a j))
    simp [map_sum, map_smul, hδ, mul_ite, eq_comm]

/-- The selected pivot columns are scaled, and the remaining columns are
corrected by integral combinations of those pivots. The determinant cost
is exactly one factor per pivot, including the zero-pivot case. -/
theorem pivot_block_det {K P N : Type} [Field K]
    [Fintype P] [Fintype N] [DecidableEq P] [DecidableEq N]
    (a : K) (c : Matrix P N K) :
    (Matrix.fromBlocks (Matrix.diagonal (fun _ : P ↦ a)) (-c)
      (0 : Matrix N P K) (1 : Matrix N N K)).det =
      a ^ Fintype.card P := by
  have h := Matrix.det_fromBlocks_zero₂₁
    (Matrix.diagonal (fun _ : P ↦ a)) (-c) (1 : Matrix N N K)
  have h' : (Matrix.diagonal (fun _ : P ↦ a)).det * (1 : Matrix N N K).det =
      a ^ Fintype.card P := by simp [Matrix.det_diagonal]
  convert h.trans h' using 1
  let M : Matrix (P ⊕ N) (P ⊕ N) K :=
    Matrix.fromBlocks (Matrix.diagonal (fun _ : P ↦ a)) (-c)
      (0 : Matrix N P K) (1 : Matrix N N K)
  have heq (d e : DecidableEq (P ⊕ N)) :
      @Matrix.det (P ⊕ N) d _ K _ M = @Matrix.det (P ⊕ N) e _ K _ M := by
    rw [Subsingleton.elim d e]
  exact heq _ _

/-- Ordinary algebraic interface for the cancellation of the leakage:
the projector need be applied only to the selected columns.
Integrality and source-specific test preservation are separate consumers. -/
theorem corrected_leakage_zero {K V Y P : Type} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup Y] [Module K Y]
    [Fintype P] (leak : V →ₗ[K] Y) (v : P → V) (w : V) (c : P → K)
    (h : leak w = ∑ i, c i • leak (v i)) :
    leak (w - ∑ i, c i • v i) = 0 := by
  classical
  simp [map_sum, map_smul, h]

/-- The actual repair of a second family, after arranging its selected columns
first. No common scalar projector is applied to the other columns. The
predicate `good` represents integrality AND the original full-space test. -/
theorem split_family_repair {K F V Y Z P N : Type} [Field K] [NormedField F]
    [AddCommGroup V] [Module K V] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z]
    [Fintype P] [Fintype N] [DecidableEq P] [DecidableEq N]
    (φ : K →+* F) (good : V → Prop) (hzero : good 0)
    (hadd : ∀ x y, good x → good y → good (x+y))
    (hneg : ∀ x, good x → good (-x))
    (hsmul : ∀ (a : K) x, ‖φ a‖ ≤ 1 → good x → good (a • x))
    (retain : V →ₗ[K] Z) (leak : V →ₗ[K] Y)
    (E : V →ₗ[K] V) (a : K)
    (hE : ∀ x, good x → good (E x))
    (hret : ∀ x, retain (E x) = a • retain x)
    (hleak : ∀ x, leak (E x) = 0)
    (v : P ⊕ N → V) (hv : ∀ j, good (v j))
    (c : Matrix P N K)
    (hc : ∀ i j, ‖φ (c i j)‖ ≤ 1)
    (hrel : ∀ j, leak (v (Sum.inr j)) =
      ∑ i, c i j • leak (v (Sum.inl i))) :
    ∃ (w : P ⊕ N → V) (U : Matrix (P ⊕ N) (P ⊕ N) K),
      (∀ j, good (w j) ∧ leak (w j) = 0) ∧
      (∀ j, retain (w j) = ∑ i, U i j • retain (v i)) ∧
      U.det = a ^ Fintype.card P := by
  classical
  let w : P ⊕ N → V := Sum.elim
    (fun i ↦ E (v (Sum.inl i)))
    (fun j ↦ v (Sum.inr j) - ∑ i, c i j • v (Sum.inl i))
  let U : Matrix (P ⊕ N) (P ⊕ N) K :=
    Matrix.fromBlocks (Matrix.diagonal (fun _ : P ↦ a)) (-c)
      (0 : Matrix N P K) (1 : Matrix N N K)
  have hsum (j : N) (s : Finset P) :
      good (∑ i ∈ s, c i j • v (Sum.inl i)) := by
    induction s using Finset.induction_on with
    | empty => simpa using hzero
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact hadd _ _ (hsmul _ _ (hc i j) (hv _)) ih
  refine ⟨w, U, ?_, ?_, pivot_block_det a c⟩
  · intro j
    cases j with
    | inl i => exact ⟨hE _ (hv _), hleak _⟩
    | inr j =>
      change good (v (Sum.inr j) - ∑ i, c i j • v (Sum.inl i)) ∧ _
      constructor
      · rw [sub_eq_add_neg]
        exact hadd _ _ (hv _) (hneg _ (hsum j Finset.univ))
      · exact corrected_leakage_zero leak (fun i ↦ v (Sum.inl i))
          (v (Sum.inr j)) (fun i ↦ c i j) (hrel j)
  · intro j
    cases j with
    | inl j =>
      simp [w, U, Fintype.sum_sum_type, hret, Matrix.diagonal_apply,
        Matrix.fromBlocks, ite_smul, eq_comm]
    | inr j =>
      simp [w, U, Fintype.sum_sum_type, Matrix.fromBlocks,
        Matrix.one_apply, ite_smul, eq_comm, sub_eq_add_neg, Finset.sum_neg_distrib,
        add_comm]

/-- Passing from repaired retained columns to the determinant pairing.
The first family is untouched. -/
theorem pairing_matrix_repair {K Z I : Type} [Field K]
    [AddCommGroup Z] [Module K Z] [Fintype I] [DecidableEq I]
    (l : I → Module.Dual K Z) (v w : I → Z) (U : Matrix I I K)
    (h : ∀ j, w j = ∑ i, U i j • v i) :
    (Matrix.of fun i j ↦ l i (w j)) =
      (Matrix.of fun i j ↦ l i (v j)) * U := by
  ext i j
  simp [h j, Matrix.mul_apply, mul_comm]


/-- Select pivots in the span of the actual leakage columns and transport
the verified split construction back to the original index. -/
theorem family_rank_repair {K F V Y Z I : Type} [Field K] [NormedField F]
    [AddCommGroup V] [Module K V] [AddCommGroup Y] [Module K Y]
    [Module.Finite K Y] [AddCommGroup Z] [Module K Z]
    [Fintype I] [DecidableEq I]
    (φ : K →+* F) (good : V → Prop) (hzero : good 0)
    (hadd : ∀ x y, good x → good y → good (x+y))
    (hneg : ∀ x, good x → good (-x))
    (hsmul : ∀ (a : K) x, ‖φ a‖ ≤ 1 → good x → good (a • x))
    (retain : V →ₗ[K] Z) (leak : V →ₗ[K] Y)
    (E : V →ₗ[K] V) (a : K)
    (hE : ∀ x, good x → good (E x))
    (hret : ∀ x, retain (E x) = a • retain x)
    (hleak : ∀ x, leak (E x) = 0)
    (v : I → V) (hv : ∀ j, good (v j)) :
    ∃ (w : I → V) (U : Matrix I I K),
      (∀ j, good (w j) ∧ leak (w j) = 0) ∧
      (∀ j, retain (w j) = ∑ i, U i j • retain (v i)) ∧
      U.det = a ^ finrank K (Submodule.span K (Set.range (leak ∘ v))) := by
  let R := Submodule.span K (Set.range (leak ∘ v))
  let p : I → R := fun i ↦ ⟨leak (v i), Submodule.subset_span ⟨i, rfl⟩⟩
  have hp : Submodule.span K (Set.range p) = ⊤ := by
    exact (Submodule.span_range_subtype_eq_top_iff R
      (fun i ↦ Submodule.subset_span (⟨i, rfl⟩ : leak (v i) ∈ Set.range (leak ∘ v)))).2 rfl
  obtain ⟨s, c, hs, hc, hnorm⟩ :=
    exists_integral_pivots (Module.finBasis K R) p hp φ
  letI : DecidablePred (· ∈ Set.range s) := Classical.decPred _
  let N := (Set.range s)ᶜ
  letI : Fintype N := Fintype.ofFinite N
  let e : (Fin (finrank K R) ⊕ N) ≃ I :=
    ((Equiv.ofInjective s hs).sumCongr (Equiv.refl N)).trans
      (Equiv.Set.sumCompl (Set.range s))
  have el (i : Fin (finrank K R)) : e (Sum.inl i) = s i := by
    simp only [e, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl]
    change (↑(Equiv.ofInjective s hs i) : I) = s i
    exact congrArg Subtype.val (Equiv.ofInjective_apply s hs i)
  have er (j : N) : e (Sum.inr j) = j.1 := by
    simp only [e, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply]
    rfl
  let d : Matrix (Fin (finrank K R)) N K := fun i j ↦ c j.1 i
  have hrel (j : N) : leak (v (e (Sum.inr j))) =
      ∑ i, d i j • leak (v (e (Sum.inl i))) := by
    simpa [el, er, d, p] using congrArg (fun x : R ↦ (x : Y)) (hc j.1)
  obtain ⟨w, U, hw, hU, hdet⟩ :=
    split_family_repair φ good hzero hadd hneg hsmul retain leak E a hE hret hleak
      (v ∘ e) (fun j ↦ hv (e j)) d (fun i j ↦ hnorm j.1 i) hrel
  let M : Matrix I I K := U.submatrix e.symm e.symm
  refine ⟨w ∘ e.symm, M, fun j ↦ hw (e.symm j), ?_, ?_⟩
  · intro j
    calc
      retain (w (e.symm j)) = ∑ i, U i (e.symm j) • retain (v (e i)) :=
        hU (e.symm j)
      _ = ∑ i, M i j • retain (v i) := by
        simpa [M, Matrix.submatrix] using
          (Equiv.sum_comp e (fun i : I ↦ M i j • retain (v i)))
  · calc
      M.det = U.det := Matrix.det_submatrix_equiv_self e.symm U
      _ = a ^ finrank K R := by simpa using hdet

/-- Fixed first family: the exact determinant multiplier for the actual
leakage span, without choosing an ordering of the original index. -/
theorem family_rank_pairing_repair {K F V Y Z I : Type} [Field K] [NormedField F]
    [AddCommGroup V] [Module K V] [AddCommGroup Y] [Module K Y]
    [Module.Finite K Y] [AddCommGroup Z] [Module K Z]
    [Fintype I] [DecidableEq I]
    (φ : K →+* F) (good : V → Prop) (hzero : good 0)
    (hadd : ∀ x y, good x → good y → good (x+y))
    (hneg : ∀ x, good x → good (-x))
    (hsmul : ∀ (a : K) x, ‖φ a‖ ≤ 1 → good x → good (a • x))
    (retain : V →ₗ[K] Z) (leak : V →ₗ[K] Y)
    (E : V →ₗ[K] V) (a : K)
    (hE : ∀ x, good x → good (E x))
    (hret : ∀ x, retain (E x) = a • retain x)
    (hleak : ∀ x, leak (E x) = 0)
    (v : I → V) (hv : ∀ j, good (v j)) (l : I → Module.Dual K Z) :
    ∃ (w : I → V) (U : Matrix I I K),
      (∀ j, good (w j) ∧ leak (w j) = 0) ∧
      (Matrix.of fun i j ↦ l i (retain (w j))) =
        (Matrix.of fun i j ↦ l i (retain (v j))) * U ∧
      U.det = a ^ finrank K (Submodule.span K (Set.range (leak ∘ v))) := by
  obtain ⟨w, U, hw, hU, hdet⟩ :=
    family_rank_repair φ good hzero hadd hneg hsmul retain leak E a hE hret hleak v hv
  exact ⟨w, U, hw, pairing_matrix_repair l (retain ∘ v) (retain ∘ w) U hU, hdet⟩

open Submodule in
/-- Original full-space test plus removal of the complementary component
implies the cut test. The inclusion W ≤ M is supplied by the original
Hecke-test consumer. -/
theorem cut_test_of_full {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [Module.Finite ℂ V]
    (L W M : Submodule ℂ V) (hLW : L ≤ W) (hWM : W ≤ M)
    (y : V) (hy : y ∈ (M ⊓ Wᗮ)ᗮ) (hl : y ∈ (W ⊓ Lᗮ)ᗮ) :
    y ∈ (M ⊓ Lᗮ)ᗮ := by
  intro x hx
  obtain ⟨a, ha, b, hb, hab⟩ := W.exists_add_mem_mem_orthogonal x
  have hbL : b ∈ Lᗮ := Submodule.orthogonal_le hLW hb
  have haL : a ∈ Lᗮ := by
    have hh := Lᗮ.sub_mem hx.2 hbL
    simpa [hab] using hh
  have hbM : b ∈ M := by
    have hh := M.sub_mem hx.1 (hWM ha)
    simpa [hab] using hh
  have ha0 : inner ℂ a y = 0 := hl a ⟨ha, haL⟩
  have hb0 : inner ℂ b y = 0 := hy b ⟨hbM, hb⟩
  rw [hab, inner_add_left, ha0, hb0, add_zero]


end V017
#print axioms V017.exists_integral_pivots
#print axioms V017.pivot_block_det
#print axioms V017.corrected_leakage_zero
#print axioms V017.split_family_repair
#print axioms V017.pairing_matrix_repair

#print axioms V017.family_rank_repair
#print axioms V017.family_rank_pairing_repair
#print axioms V017.cut_test_of_full
