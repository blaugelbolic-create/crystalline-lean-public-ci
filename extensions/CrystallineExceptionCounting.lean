import New.Selmer.CrystallineWeightedUpper

/-! Counting large exceptional primes without a prime-distribution theorem.
All previous 32 audited declarations are unchanged. -/
namespace SharpCrystalline

open Finset Nat

/-- Each positive integer below (Y+1)^2 has at most one distinct
prime divisor greater than Y. -/
theorem large_prime_divisor_unique (Y j p q : ℕ)
    (hj : 0 < j) (hcut : j < (Y+1)^2)
    (hp : p.Prime) (hq : q.Prime)
    (hpY : Y < p) (hqY : Y < q)
    (hpd : p ∣ j) (hqd : q ∣ j) : p = q := by
  by_contra hne
  have hc : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 hne
  have hd : p*q ∣ j := hc.mul_dvd_of_dvd_of_dvd hpd hqd
  have hjpq : p*q ≤ j := Nat.le_of_dvd hj hd
  have hpp : Y+1 ≤ p := by omega
  have hqq : Y+1 ≤ q := by omega
  have hmul : (Y+1)^2 ≤ p*q := by
    rw [pow_two]
    exact Nat.mul_le_mul hpp hqq
  omega

/-- Every exceptional prime is at most the right endpoint of its witness interval. -/
theorem exceptional_prime_le_endpoint (B h p : ℕ)
    (he : exceptional B h p) : p ≤ B+40*h^3 := by
  obtain ⟨j,hj,hpos,hd⟩ := he
  exact (Nat.le_of_dvd hpos hd).trans (Finset.mem_Icc.mp hj).2

/-- Injection from any finite set of large exception primes into the
original witness interval. Multiple witnesses for a prime do not cause
overcounting. -/
theorem large_exception_card_le (B h Y : ℕ) (T : Finset ℕ)
    (hcut : B+40*h^3 < (Y+1)^2)
    (hT : ∀ p ∈ T, p.Prime ∧ Y < p ∧ exceptional B h p) :
    T.card ≤ 80*h^3+1 := by
  classical
  let w : ℕ → ℕ := fun p ↦
    if hp : p ∈ T then Classical.choose (hT p hp).2.2 else 0
  have hw (p : ℕ) (hp : p ∈ T) :
      w p ∈ Finset.Icc (B-40*h^3) (B+40*h^3) ∧
        0 < w p ∧ p ∣ w p := by
    dsimp only [w]
    rw [dif_pos hp]
    exact Classical.choose_spec (hT p hp).2.2
  have hc : T.card ≤ (Finset.Icc (B-40*h^3) (B+40*h^3)).card := by
    apply Finset.card_le_card_of_injOn w
    · intro p hp
      exact (hw p hp).1
    · intro p hp q hq he
      have hpw := hw p hp
      have hqw := hw q hq
      have hj : w p < (Y+1)^2 :=
        lt_of_le_of_lt (Finset.mem_Icc.mp hpw.1).2 hcut
      have hqd : q ∣ w p := he.symm ▸ hqw.2.2
      exact large_prime_divisor_unique Y (w p) p q hpw.2.1 hj
        (hT p hp).1 (hT q hq).1 (hT p hp).2.1 (hT q hq).2.1
        hpw.2.2 hqd
  rw [Nat.card_Icc] at hc
  omega

/-- The arithmetic cutoff supplies both floor-vanishing hypotheses
and the counting cutoff, using only the verified size hierarchy. -/
theorem large_cutoff_arithmetic (h B G p : ℕ)
    (hh : 2 ≤ h) (hg : 99*h^3 ≤ G)
    (hb : 99*(G*h^3+G) ≤ B) (hp : B/h^3 < p) :
    99*G < p ∧ 2*(G+(h^2+1)) < p ∧
      2*(B+(h^2+1)) < p^2 ∧ B+40*h^3 < p^2 := by
  let H := h^3
  have hH0 : 0 < H := by dsimp [H]; positivity
  have h2pos : 0 < h^2 := by positivity
  have h2 : 1 ≤ h^2 := by omega
  have hh2 : 2*h^2 ≤ H := by
    calc
      2*h^2 ≤ h*h^2 := Nat.mul_le_mul_right _ hh
      _ = H := by dsimp [H]; ring
  have heta : h^2+1 ≤ H := by omega
  have hBH : (99*G)*H ≤ B := by
    calc
      (99*G)*H ≤ 99*(G*H+G) := by
        rw [mul_add, ← mul_assoc]
        exact Nat.le_add_right _ _
      _ ≤ B := hb
  have hY : 99*G ≤ B/H := (Nat.le_div_iff_mul_le hH0).2 hBH
  have hpG : 99*G < p := lt_of_le_of_lt hY hp
  have hG : 99*H ≤ G := hg
  have hpH : 4*H ≤ p := by omega
  have hp40 : 40 ≤ p := by omega
  have hB : B < p*H := (Nat.div_lt_iff_lt_mul hH0).1 hp
  have hmul : 4*(p*H) ≤ p^2 := by
    calc
      4*(p*H) = p*(4*H) := by ring
      _ ≤ p*p := Nat.mul_le_mul_left p hpH
      _ = p^2 := by ring
  have hlow : H ≤ p*H := by
    calc
      H = 1*H := by simp
      _ ≤ p*H := Nat.mul_le_mul_right H (by omega)
  have hwide : 40*H ≤ p*H := Nat.mul_le_mul_right H hp40
  exact ⟨hpG, by omega, by omega, by omega⟩

/-- Uniform cutoff bounds specialized to actual admissible Data. -/
theorem data_large_cutoff {P} (D : Data P) (p : ℕ)
    (hp : D.b₁/D.h₂^3 < p) :
    D.k*D.t < p ∧ 2*(D.b₂+(D.h₂^2+1)) < p ∧
      2*(D.b₁+(D.h₂^2+1)) < p^2 ∧ D.b₁+40*D.h₂^3 < p^2 := by
  have hh : 2 ≤ D.h₂ := D.nat_le_of_hasLogBound
  have hg : 99*D.h₂^3 ≤ D.b₂ := D.nat_le_of_hasLogBound
  have hb : 99*(D.b₂*D.h₂^3+D.b₂) ≤ D.b₁ := D.nat_le_of_hasLogBound
  have hq : 99*((D.k*D.t)*(D.k*D.t)+(4*D.t+1)*(D.k*D.t)+D.k*D.t+4*D.t+D.m) ≤ D.h₂ :=
    D.nat_le_of_hasLogBound
  have hQ : D.k*D.t ≤ D.h₂ := by
    have haux : ∀ a b c d e : ℕ, 99*(a+b+c+d+e) ≤ D.h₂ → c ≤ D.h₂ := by
      intro a b c d e h
      omega
    exact haux _ _ _ _ _ hq
  obtain ⟨hpg,hl,hsq,hcut⟩ := large_cutoff_arithmetic D.h₂ D.b₁ D.b₂ p hh hg hb hp
  have h2pos : 0 < D.h₂^2 := by positivity
  have h2 : 1 ≤ D.h₂^2 := by omega
  have hcube : D.h₂ ≤ D.h₂^3 := by
    calc
      D.h₂ = D.h₂*1 := by simp
      _ ≤ D.h₂*(D.h₂^2) := Nat.mul_le_mul_left _ h2
      _ = D.h₂^3 := by ring
  exact ⟨by omega,hl,hsq,hcut⟩

/-- No additional numerical hypotheses are needed at the large cutoff
of the actual data. -/
theorem data_large_exception_card {P} (D : Data P) (T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime ∧ D.b₁/D.h₂^3 < p ∧ exceptional D.b₁ D.h₂ p) :
    T.card ≤ 80*D.h₂^3+1 := by
  have hcut := (data_large_cutoff D (D.b₁/D.h₂^3+1) (by omega)).2.2.2
  exact large_exception_card_le D.b₁ D.h₂ (D.b₁/D.h₂^3) T hcut hT

/-- The missing Mertens weight from removed exceptional primes. The
denominator Y+1 avoids an artificial positivity condition on Y. -/
theorem large_exception_reciprocal_weight (B h Y : ℕ) (T : Finset ℕ)
    (hcut : B+40*h^3 < (Y+1)^2)
    (hT : ∀ p ∈ T, p.Prime ∧ Y < p ∧ exceptional B h p) :
    (∑ p ∈ T, Real.log (p : ℝ)/(p : ℝ)) ≤
      ((80*h^3+1 : ℕ) : ℝ) *
        (Real.log ((B+40*h^3 : ℕ) : ℝ)/((Y+1 : ℕ) : ℝ)) := by
  let U := B+40*h^3
  let c : ℝ := Real.log (U : ℝ)/((Y+1 : ℕ) : ℝ)
  have hc : 0 ≤ c := by
    by_cases hU : U = 0
    · simp [c,hU]
    · have hU1 : (1 : ℝ) ≤ (U : ℝ) := by exact_mod_cast (show 1 ≤ U by omega)
      exact div_nonneg (Real.log_nonneg hU1) (by positivity)
  have hcard : (T.card : ℝ) ≤ ((80*h^3+1 : ℕ) : ℝ) := by
    exact_mod_cast large_exception_card_le B h Y T hcut hT
  have hpt (p : ℕ) (hp : p ∈ T) : Real.log (p : ℝ)/(p : ℝ) ≤ c := by
    obtain ⟨hpp,hpy,hex⟩ := hT p hp
    have hu : p ≤ U := exceptional_prime_le_endpoint B h p hex
    have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.one_lt.le
    have huR : (p : ℝ) ≤ (U : ℝ) := by exact_mod_cast hu
    have hyR : ((Y+1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show Y+1 ≤ p by omega)
    have hlog := Real.log_le_log hp0 huR
    have hlogU : 0 ≤ Real.log (U : ℝ) := (Real.log_nonneg hp1).trans hlog
    calc
      _ ≤ Real.log (U : ℝ)/(p : ℝ) := div_le_div_of_nonneg_right hlog hp0.le
      _ ≤ c := div_le_div_of_nonneg_left hlogU (by positivity) hyR
  calc
    _ ≤ ∑ p ∈ T, c := Finset.sum_le_sum hpt
    _ = (T.card : ℝ)*c := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard hc

/-- Weighted cost of the large exceptional crystalline branch, now with
the counting and floor hypotheses derived for the actual admissible data.
The tame contribution is separate, as in certified_weighted_upperEnvelope. -/
theorem data_large_exception_weighted_cost {P} (D : Data P) (T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime ∧ D.b₁/D.h₂^3 < p ∧ exceptional D.b₁ D.h₂ p) :
    (∑ p ∈ T, (crystallineLossCandidate D p : ℝ)*Real.log (p : ℝ)) ≤
      ((80*D.h₂^3+1 : ℕ) : ℝ) *
        (((2*D.t*10^4*(4*D.t+4*(D.h₂^2+1))*2 : ℕ) : ℝ) *
          Real.log ((D.b₁+40*D.h₂^3 : ℕ) : ℝ)) := by
  let U := D.b₁+40*D.h₂^3
  let C := 2*D.t*10^4*(4*D.t+4*(D.h₂^2+1))*2
  let c : ℝ := (C : ℝ)*Real.log (U : ℝ)
  have hc : 0 ≤ c := by
    by_cases hU : U = 0
    · simp [c,hU]
    · have hU1 : (1 : ℝ) ≤ (U : ℝ) := by exact_mod_cast (show 1 ≤ U by omega)
      exact mul_nonneg (by positivity) (Real.log_nonneg hU1)
  have hcard : (T.card : ℝ) ≤ ((80*D.h₂^3+1 : ℕ) : ℝ) := by
    exact_mod_cast data_large_exception_card D T hT
  have hpt (p : ℕ) (hp : p ∈ T) :
      (crystallineLossCandidate D p : ℝ)*Real.log (p : ℝ) ≤ c := by
    obtain ⟨hpp,hpy,hex⟩ := hT p hp
    obtain ⟨hQ,hl,hsq,_⟩ := data_large_cutoff D p hpy
    have hcost : (crystallineLossCandidate D p : ℝ) ≤ (C : ℝ) := by
      exact_mod_cast large_exception_crystalline_upper D p hQ (Or.inr hex) hsq hl
    have hu : p ≤ U := exceptional_prime_le_endpoint D.b₁ D.h₂ p hex
    have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.one_lt.le
    have huR : (p : ℝ) ≤ (U : ℝ) := by exact_mod_cast hu
    have hlog := Real.log_le_log hp0 huR
    calc
      _ ≤ (C : ℝ)*Real.log (p : ℝ) :=
        mul_le_mul_of_nonneg_right hcost (Real.log_nonneg hp1)
      _ ≤ c := mul_le_mul_of_nonneg_left hlog (by positivity)
  calc
    _ ≤ ∑ p ∈ T, c := Finset.sum_le_sum hpt
    _ = (T.card : ℝ)*c := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard hc

end SharpCrystalline
