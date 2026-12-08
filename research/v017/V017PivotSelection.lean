import Lib.General.LinearAlgebra.CommonEigenvectors
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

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


end V017
#print axioms V017.exists_integral_pivots
#print axioms V017.pivot_block_det
#print axioms V017.corrected_leakage_zero
#print axioms V017.split_family_repair
#print axioms V017.pairing_matrix_repair
