import New.Selmer.CrystallineJointHeight

/-! Source replay candidate, not yet kernel checked.  No changes to the existing
  twist precision or to the already checked consumers. -/
namespace SharpCrystalline
open Data Finset Real

noncomputable def factRowCap {P} (D : Data P) : ℝ :=
  (D.h₂ : ℝ)^27 * (log⁺ D.chosenGroupOrder + 2 +
    log⁺ (exists_length_shaOdd_le _ D.t _ D.algebraMap_mem_cycloField).choose) +
  4 * (D.f : ℝ) * (10^6 * ((D.m : ℝ) / D.k) *
    ((D.b₁ : ℝ) * log⁺ D.gProd +
      log⁺ (((2 * D.b₁).factorial *
        (∏ k ∈ (Ioc (D.b₁ - 30 * D.h₂^3) (D.b₁ + 30 * D.h₂^3) : Finset ℕ), k)^D.h₂^3 : ℕ) : ℝ)))

-- Keep the prime-factorization and geometric-series steps of FitTwistsExist,
-- but do NOT replace their right hand sides by halves of B₀.
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
lemma factRowCap_le_sum_bound {P} (D : Data P) (T : Finset ℕ)
    (hT : ∀ l ∈ T, Nat.Prime l) :
    ∑ l ∈ T, (rowBudget D l : ℝ) * log l ≤ factRowCap D := by
  have L {a : ℕ} : ∑ l ∈ T, padicValNat l a * log l ≤ log⁺ a := by
    grw [log_of_nat_eq_posLog, log_nat_eq_sum_factorization,
      Finsupp.sum_of_support_subset _ subset_union_right, ← T.subset_union_left] <;>
      simp_all [Nat.factorization_def]
  -- Keep the cap folded until all casts on the left have been normalized.
  push_cast [rowBudget, _root_.loss, lambdaLoss, crudeUnit, add_mul, @mul_assoc ℝ,
      sum_add_distrib, ← mul_sum]
  have hgeo : (1 / 2 : ℝ) / (1 - 1 / 2)^2 = 2 := by norm_num
  have hg := hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
  rw [hgeo] at hg
  grw [L, sum_le_sum fun _ _ ↦ by grw [mul_comm, log_le_self (by simp)],
    sum_le_hasSum _ (by simp) hg, L, L, L]
  unfold factRowCap
  -- The factorization term is a symbolic real atom. Never normalize a
  -- gigantic natural factorial or exponent with ring or norm_num.
  generalize hfact : (log⁺ (((2 * D.b₁).factorial *
    ((∏ j ∈ (Ioc (D.b₁ - 30 * D.h₂^3) (D.b₁ + 30 * D.h₂^3) : Finset ℕ), j)^D.h₂^3 : ℕ) : ℕ) : ℝ)) = F
  generalize hgprod : (log⁺ (D.gProd : ℝ)) = G
  generalize hgroup : (log⁺ (D.chosenGroupOrder : ℝ)) = U
  generalize hsha : (log⁺ ((exists_length_shaOdd_le _ D.t _ D.algebraMap_mem_cycloField).choose : ℝ)) = S
  generalize hh : (D.h₂ : ℝ) = H
  generalize hf : (D.f : ℝ) = f
  generalize hm : (D.m : ℝ) = m
  generalize hk : (D.k : ℝ) = k
  generalize hb : (D.b₁ : ℝ) = B
  exact le_of_eq (by ring)

private theorem direct_finite_budget_subtract {old new : ℕ → ℝ} {cap : ℝ}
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

theorem certified_fact_budget_subtract {P} (D : Data P) 
    (A T : Finset ℕ) (hA : ∀ p ∈ A, Nat.Prime p)
    (hT : ∀ p ∈ T, Nat.Prime p) :
    T.sum (fun p ↦ (certifiedRowBudget D p : ℝ) * Real.log (p : ℝ)) ≤
      factRowCap D - A.sum (fun p ↦ 4 * (D.f : ℝ) *
        ((_root_.loss D p : ℝ) - (certifiedLoss D p : ℝ)) * Real.log (p : ℝ)) := by
  have h := direct_finite_budget_subtract
    (old := fun p ↦ (rowBudget D p : ℝ) * Real.log (p : ℝ))
    (new := fun p ↦ (certifiedRowBudget D p : ℝ) * Real.log (p : ℝ))
    (cap := factRowCap D) (factRowCap_le_sum_bound D)
    (fun p hp ↦ mul_nonneg (by positivity)
      (Real.log_nonneg (by exact_mod_cast hp.one_lt.le)))
    (fun p hp ↦ mul_le_mul_of_nonneg_right
      (by exact_mod_cast certifiedRowBudget_le D p)
      (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))) A T hA hT
  simpa only [certifiedRowBudget_weighted_gap] using h


end SharpCrystalline
