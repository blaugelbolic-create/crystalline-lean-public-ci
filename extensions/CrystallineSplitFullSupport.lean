import New.Selmer.CrystallineSplitSynthesis

/-! Full finite arithmetic support: no cancellation of the infinite
geometric crudeUnit contribution. The exact support identity is
proved separately from the global specialization. -/
namespace SharpCrystalline
open Data Finset Real

noncomputable def factorialLossInteger {P} (D : Data P) : ℕ :=
  (2*D.b₁).factorial *
    (∏ k ∈ (Ioc (D.b₁ - 30*D.h₂^3) (D.b₁ + 30*D.h₂^3) : Finset ℕ), k)^D.h₂^3

noncomputable def fullLossPrimes {P} (D : Data P) : Finset ℕ :=
  D.gProd.factorization.support ∪ (factorialLossInteger D).factorization.support

lemma fullLossPrimes_prime {P} (D : Data P) (p : ℕ)
    (hp : p ∈ fullLossPrimes D) : p.Prime := by
  unfold fullLossPrimes at hp
  rcases mem_union.mp hp with h | h <;> exact Nat.prime_of_mem_primeFactors (by simpa only [Nat.support_factorization] using h)

lemma factor_log_sum_on_support {n : ℕ} {S : Finset ℕ}
    (hS : n.factorization.support ⊆ S) (hPrime : ∀ p ∈ S, p.Prime) :
    ∑ p ∈ S, padicValNat p n * log (p:ℝ) = log⁺ (n:ℝ) := by
  classical
  rw [Real.log_of_nat_eq_posLog, Real.log_nat_eq_sum_factorization,
    Finsupp.sum_of_support_subset _ hS]
  · apply sum_congr rfl
    intro p hp
    rw [Nat.factorization_def n (hPrime p hp)]
  · simp

lemma full_old_loss_sum {P} (D : Data P) :
    ∑ p ∈ fullLossPrimes D, (_root_.loss D p:ℝ)*log (p:ℝ) =
      10^6 * ((D.m:ℝ)/D.k) *
        ((D.b₁:ℝ)*log⁺ (D.gProd:ℝ) + log⁺ (factorialLossInteger D:ℝ)) := by
  classical
  have hg := factor_log_sum_on_support (n := D.gProd)
    (S := fullLossPrimes D) (by unfold fullLossPrimes; exact subset_union_left)
    (fullLossPrimes_prime D)
  have hf := factor_log_sum_on_support (n := factorialLossInteger D)
    (S := fullLossPrimes D) (by unfold fullLossPrimes; exact subset_union_right)
    (fullLossPrimes_prime D)
  simp only [factorialLossInteger] at hf
  push_cast [_root_.loss, lambdaLoss,
    add_mul, @mul_assoc ℝ, sum_add_distrib, ← mul_sum]
  rw [hg, hf] <;> rfl

noncomputable def nonlocalRowCap {P} (D : Data P) : ℝ :=
  (D.h₂:ℝ)^27 * (log⁺ (D.chosenGroupOrder:ℝ) + 2 +
    log⁺ ((exists_length_shaOdd_le _ D.t _ D.algebraMap_mem_cycloField).choose:ℝ))

noncomputable def fullCertifiedRowCap {P} (D : Data P) : ℝ :=
  nonlocalRowCap D + 4*(D.f:ℝ) *
    ∑ p ∈ fullLossPrimes D, (certifiedLoss D p:ℝ)*log (p:ℝ)

lemma full_row_cap_identity {P} (D : Data P) :
    factRowCap D - (fullLossPrimes D).sum (fun p ↦ 4*(D.f:ℝ)*
        ((_root_.loss D p:ℝ)-(certifiedLoss D p:ℝ))*log (p:ℝ)) =
    fullCertifiedRowCap D := by
  classical
  have he := full_old_loss_sum D
  unfold factRowCap fullCertifiedRowCap nonlocalRowCap
  simp only [mul_sub, sub_mul, sum_sub_distrib]
  have hold : (∑ p ∈ fullLossPrimes D, 4*(D.f:ℝ)*(_root_.loss D p:ℝ)*log (p:ℝ)) =
      4*(D.f:ℝ) * (∑ p ∈ fullLossPrimes D, (_root_.loss D p:ℝ)*log (p:ℝ)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro p hp
    ring
  have hcert : (∑ p ∈ fullLossPrimes D, 4*(D.f:ℝ)*(certifiedLoss D p:ℝ)*log (p:ℝ)) =
      4*(D.f:ℝ) * (∑ p ∈ fullLossPrimes D, (certifiedLoss D p:ℝ)*log (p:ℝ)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro p hp
    ring
  rw [hold, hcert, he]
  simp only [factorialLossInteger]
  ring

theorem full_certified_row_bound {P} (D : Data P) (T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime) :
    T.sum (fun p ↦ (certifiedRowBudget D p:ℝ)*log (p:ℝ)) ≤
      fullCertifiedRowCap D := by
  simpa only [full_row_cap_identity] using
    certified_fact_budget_subtract D (fullLossPrimes D) T (fullLossPrimes_prime D) hT

theorem full_support_synthesis_star {P} (D : Data P) :
    D.m * D.remainder ≤
      linkedTheoremCCost D (fullCertifiedRowCap D)
        (D.comparisonGlueBudget + D.comparisonLineBudget) +
      200*D.f*D.a*D.logB + splitShortCost D + splitLevelCost D +
      5*D.x^99 + synthesisPairCap D := by
  have h := synthesis_star D (fullLossPrimes D) (fullLossPrimes_prime D)
  simpa only [synthesisGlobalCost, full_row_cap_identity] using h

end SharpCrystalline
