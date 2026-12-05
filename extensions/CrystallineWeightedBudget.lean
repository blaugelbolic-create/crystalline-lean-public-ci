import New.Selmer.CrystallineEndToEnd
import New.Selmer.CrystallineOldRegression
import New.Selmer.CrystallineUniformCertificates

/-! Exact finite-prime budget transfer. No infinite-sum or asymptotic
statement is claimed here; the analytic full-budget audit is separate. -/
namespace SharpCrystalline

open Finset

private theorem finite_budget_subtract {old new : ℕ → ℝ} {cap : ℝ}
    (hOld : ∀ U : Finset ℕ, (∀ p ∈ U, Nat.Prime p) → U.sum old ≤ cap)
    (hn : ∀ p, Nat.Prime p → 0 ≤ new p)
    (hle : ∀ p, Nat.Prime p → new p ≤ old p)
    (A T : Finset ℕ) (hA : ∀ p ∈ A, Nat.Prime p)
    (hT : ∀ p ∈ T, Nat.Prime p) :
    T.sum new ≤ cap - A.sum (fun p ↦ old p - new p) := by
  classical
  let U := T ∪ A
  have hU : ∀ p ∈ U, Nat.Prime p := by
    intro p hp
    change p ∈ T ∪ A at hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact hT p hp
    · exact hA p hp
  have hTU : T ⊆ U := by
    intro p hp
    change p ∈ T ∪ A
    exact Finset.mem_union.mpr (Or.inl hp)
  have hAU : A ⊆ U := by
    intro p hp
    change p ∈ T ∪ A
    exact Finset.mem_union.mpr (Or.inr hp)
  have hnew : T.sum new ≤ U.sum new :=
    Finset.sum_le_sum_of_subset_of_nonneg hTU (fun p hp _ ↦ hn p (hU p hp))
  have hsave : A.sum (fun p ↦ old p - new p) ≤ U.sum (fun p ↦ old p - new p) :=
    Finset.sum_le_sum_of_subset_of_nonneg hAU
      (fun p hp _ ↦ sub_nonneg.mpr (hle p (hU p hp)))
  have hcap : U.sum old ≤ cap := hOld U hU
  simp only [Finset.sum_sub_distrib] at hsave ⊢
  linarith only [hnew, hsave, hcap]

/-- The nonlocal terms cancel exactly, after coercion to real numbers. -/
theorem certifiedRowBudget_weighted_gap {P} (D : Data P) (p : ℕ) :
    (rowBudget D p : ℝ) * Real.log (p : ℝ) -
        (certifiedRowBudget D p : ℝ) * Real.log (p : ℝ) =
      4 * (D.f : ℝ) * ((_root_.loss D p : ℝ) - (certifiedLoss D p : ℝ)) *
        Real.log (p : ℝ) := by
  unfold rowBudget certifiedRowBudget
  push_cast
  ring

/-- Savings at any finite set A of primes reduce the cap for every finite
set T, even when A is not a subset of T. No support or summability
hypothesis is needed. The lift index is the original budget consumer. -/
theorem certified_weighted_budget_subtract {P} (D : Data P) (j : D.LiftIndex)
    (A T : Finset ℕ) (hA : ∀ p ∈ A, Nat.Prime p)
    (hT : ∀ p ∈ T, Nat.Prime p) :
    T.sum (fun p ↦ (certifiedRowBudget D p : ℝ) * Real.log (p : ℝ)) ≤
      D.B₀ - A.sum (fun p ↦ 4 * (D.f : ℝ) *
        ((_root_.loss D p : ℝ) - (certifiedLoss D p : ℝ)) * Real.log (p : ℝ)) := by
  obtain ⟨θ, hθ⟩ := exists_fitFamily_original_budget D
  have h := finite_budget_subtract
    (old := fun p ↦ (rowBudget D p : ℝ) * Real.log (p : ℝ))
    (new := fun p ↦ (certifiedRowBudget D p : ℝ) * Real.log (p : ℝ))
    (cap := D.B₀) (hθ.denominator_le j).1
    (fun p hp ↦ mul_nonneg (by positivity)
      (Real.log_nonneg (by exact_mod_cast hp.one_lt.le)))
    (fun p hp ↦ mul_le_mul_of_nonneg_right
      (by exact_mod_cast certifiedRowBudget_le D p)
      (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))) A T hA hT
  simpa only [certifiedRowBudget_weighted_gap] using h

end SharpCrystalline
