import New.Selmer.CrystallineMertensCore

/-! Independent second route to Mertens' second theorem. The previously
derived elementary bound R(N) <= 4 is retained in the research audit.
Here we exploit Mathlib's verified psi-theta square-root bound to avoid
reindexing prime powers. Only a uniform constant is needed downstream. -/
namespace SharpCrystalline

open Finset Nat

private noncomputable def partialMass (a : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ioc 0 N, a n

private noncomputable def partialHarmonic (a : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ioc 0 N, a n / (n : ℝ)

/-- The telescoping error is integrable; no PNT or prime-power reindexing. -/
theorem sqrt_reciprocal_step (n : ℕ) (hn : 0 < n) :
    Real.sqrt (n : ℝ) * (1/(n : ℝ)-1/((n : ℝ)+1)) ≤
      2*(1/Real.sqrt (n : ℝ)-1/Real.sqrt ((n : ℝ)+1)) := by
  let s := Real.sqrt (n : ℝ)
  let t := Real.sqrt ((n : ℝ)+1)
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hs : 0 < s := Real.sqrt_pos.2 hnR
  have ht : 0 < t := Real.sqrt_pos.2 (by linarith)
  have hst : s ≤ t := Real.sqrt_le_sqrt (by linarith)
  have hs2 : s^2 = (n : ℝ) := Real.sq_sqrt hnR.le
  have ht2 : t^2 = (n : ℝ)+1 := Real.sq_sqrt (by linarith)
  change s*(1/(n : ℝ)-1/((n : ℝ)+1)) ≤ 2*(1/s-1/t)
  have he : s*(1/(n : ℝ)-1/((n : ℝ)+1)) = (1/s-1/t)*(1+s/t) := by
    rw [← ht2, ← hs2]
    field_simp [hs.ne',ht.ne'] <;> ring
  have hdiv : s/t ≤ 1 := (div_le_iff₀ ht).2 (by simpa using hst)
  have hrec : 1/t ≤ 1/s := div_le_div_of_nonneg_left (by norm_num) hs hst
  rw [he]
  calc
    _ ≤ (1/s-1/t)*2 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    _ = _ := by ring

/-- Finite Abel summation with a square-root cumulative upper bound. -/
theorem harmonic_of_sqrt_mass (a : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hA : ∀ n : ℕ, partialMass a n ≤ K * Real.sqrt (n : ℝ))
    (N : ℕ) (hN : 0 < N) :
    partialHarmonic a N ≤ 2*K := by
  have hstrong (n : ℕ) (hn : 0 < n) :
      partialHarmonic a n - partialMass a n/(n : ℝ) ≤
        2*K*(1-1/Real.sqrt (n : ℝ)) := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases hz : n = 0
      · subst n
        have hI : Finset.Ioc (0 : ℕ) 1 = {1} := by decide
        simp [partialHarmonic,partialMass,hI]
      · have hn0 : 0 < n := by omega
        have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
        have hrec : 0 ≤ 1/(n : ℝ)-1/((n : ℝ)+1) := by
          have h := div_le_div_of_nonneg_left (show 0 ≤ (1 : ℝ) by norm_num) hnR
            (show (n : ℝ) ≤ (n : ℝ)+1 by linarith)
          linarith
        have ha := mul_le_mul_of_nonneg_right (hA n) hrec
        have hb := mul_le_mul_of_nonneg_left (sqrt_reciprocal_step n hn0) hK
        have hstep : partialMass a n*(1/(n : ℝ)-1/((n : ℝ)+1)) ≤
            2*K*(1/Real.sqrt (n : ℝ)-1/Real.sqrt ((n : ℝ)+1)) := by
          calc
            _ ≤ (K*Real.sqrt (n : ℝ))*(1/(n : ℝ)-1/((n : ℝ)+1)) := ha
            _ = K*(Real.sqrt (n : ℝ)*(1/(n : ℝ)-1/((n : ℝ)+1))) := by ring
            _ ≤ K*(2*(1/Real.sqrt (n : ℝ)-1/Real.sqrt ((n : ℝ)+1))) := hb
            _ = _ := by ring
        have he : partialHarmonic a (n+1)-partialMass a (n+1)/((n : ℝ)+1) =
            partialHarmonic a n-partialMass a n/(n : ℝ)+
              partialMass a n*(1/(n : ℝ)-1/((n : ℝ)+1)) := by
          unfold partialHarmonic partialMass
          rw [Finset.sum_Ioc_succ_top (Nat.zero_le n), Finset.sum_Ioc_succ_top (Nat.zero_le n)]
          push_cast
          ring
        push_cast
        rw [he]
        linarith only [ih hn0,hstep]
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hs : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 hNR
  have hsq : (Real.sqrt (N : ℝ))^2 = (N : ℝ) := Real.sq_sqrt hNR.le
  have hmass := div_le_div_of_nonneg_right (hA N) hNR.le
  have he : K*Real.sqrt (N : ℝ)/(N : ℝ) = K/Real.sqrt (N : ℝ) := by
    calc
      _ = K*Real.sqrt (N : ℝ)/(Real.sqrt (N : ℝ))^2 :=
        congrArg (fun z : ℝ ↦ K*Real.sqrt (N : ℝ)/z) hsq.symm
      _ = _ := by field_simp [hs.ne'] <;> ring
  rw [he] at hmass
  have hnon : 0 ≤ K/Real.sqrt (N : ℝ) := div_nonneg hK hs.le
  have hh : partialHarmonic a N - partialMass a N/(N : ℝ) ≤
      2*K-2*(K/Real.sqrt (N : ℝ)) := by
    calc
      _ ≤ 2*K*(1-1/Real.sqrt (N : ℝ)) := hstrong N hN
      _ = _ := by ring
  linarith only [hh,hmass,hnon]

/-- The nonprime Mangoldt remainder has a uniformly bounded harmonic sum.
The constant need not be optimal. -/
theorem higherPowerHarmonic_uniform :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, higherPowerHarmonic N ≤ C := by
  classical
  obtain ⟨K,hK⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let L : ℝ := max K 0
  have hL : 0 ≤ L := le_max_right _ _
  let a : ℕ → ℝ := fun n ↦ if n.Prime then 0 else ArithmeticFunction.vonMangoldt n
  have hA (n : ℕ) : partialMass a n ≤ L*Real.sqrt (n : ℝ) := by
    have he : partialMass a n =
        Chebyshev.psi (n : ℝ)-Chebyshev.theta (n : ℝ) := by
      rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
      simp only [Nat.floor_natCast,Finset.sum_filter,partialMass,a]
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hp : i.Prime <;> simp [hp]
    rw [he]
    exact (hK (n : ℝ)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  refine ⟨2*L,by positivity,?_⟩
  intro N
  by_cases hz : N = 0
  · subst N
    have hI : Finset.Ioc (0 : ℕ) 0 = ∅ := by decide
    simp only [higherPowerHarmonic,hI,Finset.filter_empty,Finset.sum_empty]
    exact mul_nonneg (by norm_num) hL
  · have he : higherPowerHarmonic N = partialHarmonic a N := by
      simp only [higherPowerHarmonic,partialHarmonic,Finset.sum_filter,a]
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hp : i.Prime <;> simp [hp]
    rw [he]
    exact harmonic_of_sqrt_mass a L hL hA N (by omega)

/-- Mertens' second theorem in uniform finite form. -/
theorem primeHarmonic_uniform :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 0 < N →
      Real.log (N : ℝ)-C ≤ primeHarmonic N ∧
        primeHarmonic N ≤ Real.log (N : ℝ)+C := by
  obtain ⟨C,hC,hR⟩ := higherPowerHarmonic_uniform
  have hlog : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  refine ⟨C+5+Real.log 4,by linarith,?_⟩
  intro N hN
  obtain ⟨hl,hu⟩ := primeHarmonic_bounds_with_power_error N hN
  have hr := hR N
  constructor <;> linarith only [hl,hu,hr,hC,hlog]

/-- Uniform interval form used by the transition regime. -/
theorem primeHarmonic_interval_uniform :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y Z : ℕ, 0 < Y → Y ≤ Z →
      |(∑ p ∈ (Finset.Ioc Y Z).filter Nat.Prime, Real.log (p : ℝ)/(p : ℝ)) -
        Real.log ((Z : ℝ)/Y)| ≤ C := by
  classical
  obtain ⟨C,hC,h⟩ := primeHarmonic_uniform
  refine ⟨2*C,by positivity,?_⟩
  intro Y Z hY hYZ
  have hZ : 0 < Z := lt_of_lt_of_le hY hYZ
  have hYR : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
  have hZR : (0 : ℝ) < (Z : ℝ) := by exact_mod_cast hZ
  have hsum : primeHarmonic Y +
      (∑ p ∈ (Finset.Ioc Y Z).filter Nat.Prime, Real.log (p : ℝ)/(p : ℝ)) =
        primeHarmonic Z := by
    unfold primeHarmonic
    simp only [Finset.sum_filter]
    exact Finset.sum_Ioc_consecutive _ (Nat.zero_le Y) hYZ
  rw [Real.log_div hZR.ne' hYR.ne',abs_le]
  obtain ⟨hyl,hyu⟩ := h Y hY
  obtain ⟨hzl,hzu⟩ := h Z hZ
  constructor <;> linarith only [hsum,hyl,hyu,hzl,hzu]

end SharpCrystalline
