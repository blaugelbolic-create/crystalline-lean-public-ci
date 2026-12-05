import New.Selmer.CrystallineExceptionCounting
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Sum

/-! Elementary first stage of Mertens' estimate, via the von Mangoldt
convolution, counting multiples, and the existing Chebyshev bound.
The subsequent removal of higher prime powers is a separate lemma. -/
namespace SharpCrystalline

open Finset Nat
open scoped ArithmeticFunction

noncomputable def mangoldtHarmonic (N : ℕ) : ℝ :=
  ∑ d ∈ Finset.Ioc 0 N, ArithmeticFunction.vonMangoldt d / (d : ℝ)

/-- The exact factorial identity, obtained by counting positive multiples. -/
theorem log_factorial_eq_mangoldt_floor (N : ℕ) :
    Real.log (N.factorial : ℝ) =
      ∑ d ∈ Finset.Ioc 0 N, (N/d : ℕ) * ArithmeticFunction.vonMangoldt d := by
  classical
  calc
    _ = ∑ m ∈ Finset.range N, Real.log ((m+1 : ℕ) : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (Real.sum_log_add_one_eq_log_factorial (N := N)).symm
    _ = ∑ m ∈ Finset.range N, ∑ d ∈ Finset.Ioc 0 N,
        if d ∣ m+1 then ArithmeticFunction.vonMangoldt d else 0 := by
      apply Finset.sum_congr rfl
      intro m hm
      have hmN : m+1 ≤ N := by
        have h := Finset.mem_range.mp hm
        omega
      rw [← ArithmeticFunction.vonMangoldt_sum (n := m+1), ← Finset.sum_filter]
      congr 1
      ext d
      constructor
      · intro hd
        have hdv := Nat.mem_divisors.mp hd
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
          ⟨Nat.pos_of_mem_divisors hd, (Nat.le_of_dvd (by omega) hdv.1).trans hmN⟩,
          hdv.1⟩
      · intro hd
        exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd).2, by omega⟩
    _ = ∑ d ∈ Finset.Ioc 0 N, ∑ m ∈ Finset.range N,
        if d ∣ m+1 then ArithmeticFunction.vonMangoldt d else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_multiples]

/-- Cast of natural quotient differs from the real quotient by less
than one; the weak inequalities suffice for the uniform error. -/
theorem nat_floor_real_bounds (N d : ℕ) (hd : 0 < d) :
    ((N/d : ℕ) : ℝ) ≤ (N : ℝ)/d ∧
      (N : ℝ)/d ≤ ((N/d : ℕ) : ℝ)+1 := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  constructor
  · apply (le_div_iff₀ hdR).2
    exact_mod_cast Nat.div_mul_le_self N d
  · apply (div_le_iff₀ hdR).2
    have h := Nat.div_add_mod N d
    have hr := Nat.mod_lt N hd
    have hu : N ≤ (N/d+1)*d := by
      rw [Nat.add_mul, one_mul, mul_comm (N/d) d]
      omega
    exact_mod_cast hu

/-- Exact finite-sum sandwich, before invoking any analytic bound. -/
theorem mangoldtHarmonic_factorial_sandwich (N : ℕ) :
    Real.log (N.factorial : ℝ) ≤ (N : ℝ)*mangoldtHarmonic N ∧
      (N : ℝ)*mangoldtHarmonic N ≤
        Real.log (N.factorial : ℝ)+Chebyshev.psi (N : ℝ) := by
  unfold mangoldtHarmonic
  rw [Finset.mul_sum, log_factorial_eq_mangoldt_floor]
  constructor
  · apply Finset.sum_le_sum
    intro d hd
    have hdp := (Finset.mem_Ioc.mp hd).1
    have hlo := (nat_floor_real_bounds N d hdp).1
    have h := mul_le_mul_of_nonneg_right hlo
      (ArithmeticFunction.vonMangoldt_nonneg (n := d))
    calc
      _ ≤ ((N : ℝ)/d)*ArithmeticFunction.vonMangoldt d := h
      _ = _ := by ring
  · have hpsi : Chebyshev.psi (N : ℝ) =
        ∑ d ∈ Finset.Ioc 0 N, ArithmeticFunction.vonMangoldt d := by
      simp [Chebyshev.psi]
    rw [hpsi, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro d hd
    have hdp := (Finset.mem_Ioc.mp hd).1
    have hup := (nat_floor_real_bounds N d hdp).2
    have h := mul_le_mul_of_nonneg_right hup
      (ArithmeticFunction.vonMangoldt_nonneg (n := d))
    calc
      _ = ((N : ℝ)/d)*ArithmeticFunction.vonMangoldt d := by ring
      _ ≤ (((N/d : ℕ) : ℝ)+1)*ArithmeticFunction.vonMangoldt d := h
      _ = _ := by ring

/-- Uniform two-sided Mertens bound for the von Mangoldt sum. This is
unconditional and uses Chebyshev, not the prime number theorem. -/
theorem mangoldtHarmonic_uniform (N : ℕ) (hN : 0 < N) :
    Real.log (N : ℝ)-1 ≤ mangoldtHarmonic N ∧
      mangoldtHarmonic N ≤ Real.log (N : ℝ)+(Real.log 4+4) := by
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hlo := Real.le_sum_log_nat (N := N)
  rw [Real.sum_log_eq_log_factorial] at hlo
  have hhi := Real.sum_log_le' hN1
  rw [Nat.floor_natCast, Real.sum_log_eq_log_factorial] at hhi
  have hpsi := Chebyshev.psi_le_const_mul_self (x := (N : ℝ)) hNR.le
  obtain ⟨ha,hb⟩ := mangoldtHarmonic_factorial_sandwich N
  constructor
  · apply le_of_mul_le_mul_left _ hNR
    linarith only [hlo,ha]
  · apply le_of_mul_le_mul_left _ hNR
    linarith only [hhi,hpsi,hb]

noncomputable def primeHarmonic (N : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Ioc 0 N).filter Nat.Prime, Real.log (p : ℝ)/(p : ℝ)

noncomputable def higherPowerHarmonic (N : ℕ) : ℝ :=
  ∑ d ∈ (Finset.Ioc 0 N).filter (fun d ↦ ¬ Nat.Prime d),
    ArithmeticFunction.vonMangoldt d/(d : ℝ)

/-- Retain the exact higher-power term instead of assuming it is zero. -/
theorem mangoldtHarmonic_prime_split (N : ℕ) :
    mangoldtHarmonic N = primeHarmonic N+higherPowerHarmonic N := by
  classical
  have he : primeHarmonic N =
      ∑ p ∈ (Finset.Ioc 0 N).filter Nat.Prime,
        ArithmeticFunction.vonMangoldt p/(p : ℝ) := by
    unfold primeHarmonic
    apply Finset.sum_congr rfl
    intro p hp
    rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
  rw [he]
  unfold mangoldtHarmonic higherPowerHarmonic
  exact (Finset.sum_filter_add_sum_filter_not (s := Finset.Ioc 0 N)
    (p := Nat.Prime) (f := fun d ↦ ArithmeticFunction.vonMangoldt d/(d : ℝ))).symm

/-- Prime harmonic estimate with the exact nonnegative higher-power error.
The remaining independent task is its uniform boundedness. -/
theorem primeHarmonic_bounds_with_power_error (N : ℕ) (hN : 0 < N) :
    Real.log (N : ℝ)-1-higherPowerHarmonic N ≤ primeHarmonic N ∧
      primeHarmonic N ≤ Real.log (N : ℝ)+(Real.log 4+4) := by
  have hnon : 0 ≤ higherPowerHarmonic N := by
    unfold higherPowerHarmonic
    apply Finset.sum_nonneg
    intro d hd
    exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
  obtain ⟨hl,hu⟩ := mangoldtHarmonic_uniform N hN
  rw [mangoldtHarmonic_prime_split] at hl hu
  constructor <;> linarith only [hl,hu,hnon]

end SharpCrystalline
