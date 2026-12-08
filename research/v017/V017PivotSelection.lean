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
    simp [Module.Basis.coord_apply, eq_comm]
  refine ⟨a, fun i k ↦ z k (v i), ?_, ?_, hb⟩
  · intro i j h
    by_contra hn
    have h₁ := hδ i i
    have h₂ := hδ i j
    rw [h] at h₁
    simp [hn] at h₁ h₂
    exact zero_ne_one (h₂.symm.trans h₁)
  · intro i
    apply (Module.Dual.eval_apply_injective K)
    apply z.ext
    intro k
    change z k (v i) = z k (∑ j, z j (v i) • v (a j))
    simp [map_sum, map_smul, hδ, eq_comm]

/-- The selected pivot columns are scaled, and the remaining columns are
corrected by integral combinations of those pivots. The determinant cost
is exactly one factor per pivot, including the zero-pivot case. -/
theorem pivot_block_det {K P N : Type} [Field K]
    [Fintype P] [Fintype N] [DecidableEq P] [DecidableEq N]
    (a : K) (c : Matrix P N K) :
    (Matrix.fromBlocks (Matrix.diagonal (fun _ : P ↦ a)) (-c)
      (0 : Matrix N P K) (1 : Matrix N N K)).det =
      a ^ Fintype.card P := by
  rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_diagonal, Matrix.det_one, mul_one]
  simp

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

end V017
#print axioms V017.exists_integral_pivots
#print axioms V017.pivot_block_det
#print axioms V017.corrected_leakage_zero
