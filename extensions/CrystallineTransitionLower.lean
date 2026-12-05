import New.Selmer.CrystallineWeightedBudget

/-! A finite-prime lower certificate for the leading transition term.
This is a proof candidate for the weighted summation, not an asymptotic
theorem. The old 18 audited declarations are not modified. -/
namespace SharpCrystalline

open Finset Nat

private theorem leading_ceil_lower (n d : ℕ) (hd : 0 < d) :
    n ≤ d * ceilDiv n d := by
  unfold ceilDiv
  have he := Nat.div_add_mod (n + d - 1) d
  have hr := Nat.mod_lt (n + d - 1) hd
  omega

/-- The factorial term in the original allowance alone supplies floor(2B/p). -/
theorem factorial_floor_le_lambdaLoss (h B p : ℕ) (hp : Nat.Prime p) :
    2*B/p ≤ lambdaLoss h B p := by
  letI : Fact p.Prime := ⟨hp⟩
  have hf := padicValNat_mul_div_factorial (p := p) (2*B)
  have hg := padicValNat_factorial_mul (p := p) (2*B/p)
  have hval : 2*B/p ≤ padicValNat p (2*B).factorial := by omega
  have hprod : (∏ j ∈ Finset.Ioc (B-30*h^3) (B+30*h^3), j) ≠ 0 := by
    simp [Finset.prod_eq_zero_iff]
  unfold lambdaLoss
  rw [padicValNat.mul (Nat.factorial_ne_zero _) (pow_ne_zero _ hprod)]
  omega

private theorem div_le_nat_floor_twice (B p : ℕ) (hp : 0 < p) (hB : p ≤ B) :
    (B : NNReal) / (p : NNReal) ≤ ((2*B/p : ℕ) : NNReal) := by
  have hmod := Nat.mod_lt (2*B) hp
  have he := Nat.div_add_mod (2*B) p
  have hnat : B ≤ p*(2*B/p) := by omega
  apply (div_le_iff₀ (by exact_mod_cast hp : (0 : NNReal) < (p : NNReal))).2
  rw [mul_comm]
  exact_mod_cast hnat

/-- Lower term is retained by the *old* allowance, so taking the minimum
cannot by itself destroy the leading contribution. -/
theorem transition_leading_le_oldLoss {P} (D : Data P) (p : ℕ)
    (hp : p.Prime) (hB : p ≤ D.b₁) :
    11 * ((D.m : NNReal)/D.k) * ((D.b₁ : NNReal)/p) ≤ _root_.loss D p := by
  let q : NNReal := (D.m : NNReal)/D.k
  let v : NNReal := lambdaLoss D.h₂ D.b₁ p
  have hv : (D.b₁ : NNReal)/p ≤ v :=
    (div_le_nat_floor_twice D.b₁ p hp.pos hB).trans
      (by dsimp only [v]; exact_mod_cast factorial_floor_le_lambdaLoss D.h₂ D.b₁ p hp)
  change 11*q*((D.b₁ : NNReal)/p) ≤ _root_.loss D p
  calc
    _ ≤ 11*q*v := _root_.mul_le_mul_right hv _
    _ = 11*(q*v) := by ring
    _ ≤ (10^6 : NNReal)*(q*v) := _root_.mul_le_mul_left (by norm_num) _
    _ ≤ _root_.loss D p := by
      unfold _root_.loss
      dsimp only [q, v]
      apply _root_.mul_le_mul_right
      apply _root_.mul_le_mul_right
      exact le_add_of_nonneg_left (by positivity)

/-- Lower term in the new transition branch, independently of the tame overlap. -/
theorem transition_leading_le_proposedLoss {P} (D : Data P) (p : ℕ)
    (hp7 : 7 ≤ p) (hQ : D.k*D.t < p)
    (hY : D.b₁/D.h₂^3 < p) (hEx : ¬ exceptional D.b₁ D.h₂ p)
    (hZ : p ≤ 8*D.b₁/D.h₂) :
    11 * ((D.m : NNReal)/D.k) * ((D.b₁ : NNReal)/p) ≤ proposedLoss D p := by
  classical
  let a := fewA D.b₁ (D.h₂^2+1) (4*D.t) p
  let q : NNReal := (D.m : NNReal)/D.k
  have hd : 0 < p-3 := by omega
  have ha : D.b₁+2*(D.h₂^2+1)+4*D.t ≤ (p-3)*a := by
    dsimp only [a, fewA]
    exact leading_ceil_lower _ _ hd
  have hm : (p-3)*a ≤ p*a := Nat.mul_le_mul_right a (Nat.sub_le p 3)
  have hnat : D.b₁ ≤ p*a := by omega
  have hreal : (D.b₁ : NNReal)/p ≤ (a : NNReal) := by
    apply (div_le_iff₀ (by exact_mod_cast (show 0 < p by omega) : (0 : NNReal) < (p : NNReal))).2
    rw [mul_comm]
    exact_mod_cast hnat
  have hmid : ¬ (p ≤ D.b₁/D.h₂^3 ∨ exceptional D.b₁ D.h₂ p) := by
    rintro (h | h)
    · omega
    · exact hEx h
  have hc : crystallineLossCandidate D p =
      11*(q*((a+1 : ℕ) : NNReal)+((4*D.t+1 : ℕ) : NNReal)) := by
    simp only [crystallineLossCandidate, if_neg (not_le_of_gt hQ), if_neg hmid, if_pos hZ, q, a, Nat.cast_add, Nat.cast_one]
  change 11*q*((D.b₁ : NNReal)/p) ≤ proposedLoss D p
  calc
    _ ≤ 11*q*(a : NNReal) := _root_.mul_le_mul_right hreal _
    _ ≤ 11*q*((a+1 : ℕ) : NNReal) := _root_.mul_le_mul_right (by exact_mod_cast (Nat.le_succ a)) _
    _ = 11*(q*((a+1 : ℕ) : NNReal)) := by ring
    _ ≤ crystallineLossCandidate D p := by
      rw [hc]
      exact _root_.mul_le_mul_right (le_add_of_nonneg_right (by positivity)) _
    _ ≤ proposedLoss D p := crystallineLossCandidate_le_proposedLoss D p

/-- Lower bound for the actual certified minimum, not only its proposed branch. -/
theorem transition_leading_le_certifiedLoss {P} (D : Data P) (p : ℕ)
    (hp : p.Prime) (hp7 : 7 ≤ p) (hQ : D.k*D.t < p)
    (hY : D.b₁/D.h₂^3 < p) (hEx : ¬ exceptional D.b₁ D.h₂ p)
    (hZ : p ≤ 8*D.b₁/D.h₂) (hB : p ≤ D.b₁) :
    11 * ((D.m : NNReal)/D.k) * ((D.b₁ : NNReal)/p) ≤ certifiedLoss D p := by
  rw [certifiedLoss_eq_min_of_ge_two D p hp.two_le, minLossCandidate]
  exact le_min (transition_leading_le_oldLoss D p hp hB)
    (transition_leading_le_proposedLoss D p hp7 hQ hY hEx hZ)

/-- Finite weighted lower bound on any set of admissible transition primes. -/
theorem transition_weighted_lower {P} (D : Data P) (T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime ∧ 7 ≤ p ∧ D.k*D.t < p ∧
      D.b₁/D.h₂^3 < p ∧ ¬ exceptional D.b₁ D.h₂ p ∧
      p ≤ 8*D.b₁/D.h₂ ∧ p ≤ D.b₁) :
    (11 * ((D.m : ℝ)/D.k) * (D.b₁ : ℝ)) *
      (∑ p ∈ T, Real.log (p : ℝ)/(p : ℝ)) ≤
      ∑ p ∈ T, (certifiedLoss D p : ℝ) * Real.log (p : ℝ) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hpT
  obtain ⟨hp, hp7, hQ, hY, hEx, hZ, hB⟩ := hT p hpT
  have h : 11*((D.m : ℝ)/D.k)*((D.b₁ : ℝ)/p) ≤ (certifiedLoss D p : ℝ) := by
    exact_mod_cast transition_leading_le_certifiedLoss D p hp hp7 hQ hY hEx hZ hB
  have hpReal : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hpReal
  have hh := mul_le_mul_of_nonneg_right h hlog
  calc
    _ = (11*((D.m : ℝ)/D.k)*((D.b₁ : ℝ)/p))*Real.log (p : ℝ) := by
      simp only [div_eq_mul_inv]
      ring
    _ ≤ _ := hh

end SharpCrystalline
