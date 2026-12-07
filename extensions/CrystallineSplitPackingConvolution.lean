import New.Selmer.CrystallineSplitBudgetDecoupling
import New.Curve.DepthPairs

/-! Two structural necessary conditions, independent of the Behrend
supplier. Capacity is a property of the original packing interface.
The convolution identity even permits signed weights. Neither is
a lower bound on primeError. -/
namespace SharpCrystalline
open Classical Finset Real Parameters

lemma packing_capacity_mass {V : Type*} [Fintype V]
    (p : ℕ) (n i y : V → ℕ) (target : V → V)
    (hi : ∀ t, y t ≠ 0 → 0 < i t)
    (hcap : ∀ t, p ^ i t * y t +
      (∑ σ ∈ (Finset.univ.filter (fun σ ↦ target σ = t)), y σ) ≤ n t) :
    (p + 1) * (∑ t, y t) ≤ ∑ t, n t := by
  classical
  have hsum : (∑ t : V, ∑ σ ∈ Finset.univ.filter (fun σ ↦ target σ = t), y σ) =
      ∑ σ : V, y σ := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    simp
  have hterm (t : V) : p * y t ≤ p ^ i t * y t := by
    by_cases h : y t = 0
    · simp [h]
    · exact Nat.mul_le_mul_right _ (Nat.le_self_pow (Nat.ne_of_gt (hi t h)) p)
  calc
    _ = (∑ t, p * y t) + ∑ t, y t := by rw [add_mul, one_mul, Finset.mul_sum]
    _ ≤ (∑ t, p ^ i t * y t) + ∑ t, y t :=
      add_le_add (Finset.sum_le_sum fun t _ ↦ hterm t) le_rfl
    _ = ∑ t, (p ^ i t * y t + ∑ σ ∈ Finset.univ.filter (fun σ ↦ target σ = t), y σ) := by
      rw [Finset.sum_add_distrib, hsum]
    _ ≤ _ := Finset.sum_le_sum fun t _ ↦ hcap t

theorem frobPacking_capacity_mass {P : Parameters} {s p : ℕ}
    {n i y : P.Φ s → ℕ} (h : IsFrobPacking p n i y) :
    (p+1) * (∑ t, y t) ≤ ∑ t, n t := by
  apply packing_capacity_mass p n i y (fun σ ↦ P.placeOfInt s (-p ^ i σ) * σ)
  · intro t ht
    obtain ⟨z, hz⟩ := (h.1 t ht).1
    omega
  · exact h.2.2

lemma geometric_packing_deficit (p N Y : ℝ) (hp : 1 < p)
    (hcap : (p + 1) * Y ≤ N) :
    N / (p^2-1) ≤ p / (p^2-1) * N - Y := by
  have hp1 : 0 < p+1 := by linarith
  have hd : 0 < p^2-1 := by nlinarith
  have hY : Y ≤ N/(p+1) := (le_div_iff₀ hp1).2 (by simpa [mul_comm] using hcap)
  have he : p/(p^2-1)*N - N/(p+1) = N/(p^2-1) := by
    field_simp [ne_of_gt hp1, ne_of_gt hd]
    ring
  linarith

section Convolution
variable {G : Type*} [Group G] [Fintype G]

lemma finite_convolution_mass (w h : G → ℝ) :
    (∑ g : G, ∑ t : G, w t * h (g*t)) = (∑ t, w t) * (∑ t, h t) := by
  classical
  have hshift (t : G) : (∑ g : G, h (g*t)) = ∑ g, h g := by
    rw [← (Equiv.divRight t).sum_comp]
    simp [div_eq_mul_inv, mul_assoc]
  calc
    _ = ∑ t : G, w t * (∑ g : G, h (g*t)) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by simp_rw [hshift, ← Finset.sum_mul]

theorem uniform_response_mass (w h : G → ℝ) (z : ℝ)
    (hu : ∀ g, (∑ t : G, w t * h (g*t)) = z) :
    (Fintype.card G : ℝ) * z = (∑ t, w t) * (∑ t, h t) := by
  classical
  simpa only [hu, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    finite_convolution_mass w h

theorem uniform_response_signed_cost (w h : G → ℝ) (z : ℝ)
    (hu : ∀ g, (∑ t : G, w t * h (g*t)) = z)
    (hh : 0 ≤ ∑ t, h t) :
    (Fintype.card G : ℝ) * z ≤ (∑ t, |w t|) * (∑ t, h t) := by
  rw [uniform_response_mass w h z hu]
  exact mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun t _ ↦ le_abs_self (w t)) hh

end Convolution
end SharpCrystalline
