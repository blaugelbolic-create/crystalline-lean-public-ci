import New.Selmer.CrystallineMertensInterval

/-! Join the verified analytic and local arithmetic certificates.
Finite lower bound for the actual clipped loss; no asymptotic or new axiom.
The upper transition bound retains every correction explicitly. -/
namespace SharpCrystalline

open Finset Nat

/-- Natural division does not lose a factor at the lower transition endpoint. -/
theorem transition_floor_ratio (B h : ℕ) (hh : 0 < h) :
    (B/h^3)*h^2 ≤ B/h := by
  apply (Nat.le_div_iff_mul_le hh).2
  calc
    (B/h^3)*h^2*h = (B/h^3)*h^3 := by ring
    _ ≤ B := Nat.div_mul_le_self B (h^3)

/-- All endpoints needed for the nonexceptional lower window. -/
theorem data_transition_endpoints {P} (D : Data P) :
    0 < D.b₁/D.h₂^3 ∧
      D.b₁/D.h₂^3 ≤ D.b₁/D.h₂ ∧
      D.b₁/D.h₂ ≤ D.b₁ ∧ D.b₁/D.h₂ ≤ 8*D.b₁/D.h₂ := by
  have hh : 2 ≤ D.h₂ := D.nat_le_of_hasLogBound
  have hh0 : 0 < D.h₂ := by omega
  have hH : 0 < D.h₂^3 := by positivity
  have hg : 99*D.h₂^3 ≤ D.b₂ := D.nat_le_of_hasLogBound
  have hb : 99*(D.b₂*D.h₂^3+D.b₂) ≤ D.b₁ := D.nat_le_of_hasLogBound
  have hg1 : 1 ≤ D.b₂ := by omega
  have hbH : D.h₂^3 ≤ D.b₁ := by
    calc
      D.h₂^3 ≤ D.b₂*D.h₂^3 := by
        simpa using Nat.mul_le_mul_right (D.h₂^3) hg1
      _ ≤ 99*(D.b₂*D.h₂^3+D.b₂) := by omega
      _ ≤ D.b₁ := hb
  have hY : 1 ≤ D.b₁/D.h₂^3 := by
    apply (Nat.le_div_iff_mul_le hH).2
    simpa using hbH
  have hh2 : 1 ≤ D.h₂^2 := by
    have hpos : 0 < D.h₂^2 := by positivity
    omega
  have hYZ : D.b₁/D.h₂^3 ≤ D.b₁/D.h₂ := by
    calc
      D.b₁/D.h₂^3 ≤ (D.b₁/D.h₂^3)*D.h₂^2 := by
        simpa using Nat.mul_le_mul_left (D.b₁/D.h₂^3) hh2
      _ ≤ D.b₁/D.h₂ := transition_floor_ratio _ _ hh0
  refine ⟨by omega,hYZ,Nat.div_le_self _ _,?_⟩
  apply (Nat.le_div_iff_mul_le hh0).2
  exact (Nat.div_mul_le_self D.b₁ D.h₂).trans (by omega)

/-- Exact logarithmic lower bound for the actual integer endpoints. -/
theorem data_transition_log_lower {P} (D : Data P) :
    2*Real.log (D.h₂ : ℝ) ≤
      Real.log (((D.b₁/D.h₂ : ℕ) : ℝ)/((D.b₁/D.h₂^3 : ℕ) : ℝ)) := by
  have hh : 2 ≤ D.h₂ := D.nat_le_of_hasLogBound
  have hhR : (0 : ℝ) < (D.h₂ : ℝ) := by exact_mod_cast (show 0 < D.h₂ by omega)
  have hY := (data_transition_endpoints D).1
  have hYR : (0 : ℝ) < ((D.b₁/D.h₂^3 : ℕ) : ℝ) := by exact_mod_cast hY
  have hfloor := transition_floor_ratio D.b₁ D.h₂ (by omega)
  have hfloorR : ((D.b₁/D.h₂^3 : ℕ) : ℝ)*(D.h₂ : ℝ)^2 ≤
      ((D.b₁/D.h₂ : ℕ) : ℝ) := by exact_mod_cast hfloor
  have hratio : (D.h₂ : ℝ)^2 ≤
      ((D.b₁/D.h₂ : ℕ) : ℝ)/((D.b₁/D.h₂^3 : ℕ) : ℝ) := by
    apply (le_div_iff₀ hYR).2
    simpa only [mul_comm] using hfloorR
  calc
    _ = Real.log ((D.h₂ : ℝ)^2) := by rw [Real.log_pow]; norm_num
    _ ≤ _ := Real.log_le_log (by positivity) hratio

/-- Combine Mertens, deletion of exceptional primes and the certified
minimum (including its original-loss branch). The same constant works
for every admissible Data, with explicit exception error. -/
theorem certified_transition_log_lower :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {P} (D : Data P),
      (11*((D.m : ℝ)/D.k)*(D.b₁ : ℝ)) *
        (2*Real.log (D.h₂ : ℝ)-C-
          ((80*D.h₂^3+1 : ℕ) : ℝ)*
            (Real.log ((D.b₁+40*D.h₂^3 : ℕ) : ℝ)/
              ((D.b₁/D.h₂^3+1 : ℕ) : ℝ))) ≤
        ∑ p ∈ (Finset.Ioc (D.b₁/D.h₂^3) (D.b₁/D.h₂)).filter Nat.Prime,
          (certifiedLoss D p : ℝ)*Real.log (p : ℝ) := by
  classical
  obtain ⟨C,hC,hM⟩ := primeHarmonic_interval_uniform
  refine ⟨C,hC,?_⟩
  intro P D
  let Y := D.b₁/D.h₂^3
  let Z := D.b₁/D.h₂
  let T := (Finset.Ioc Y Z).filter Nat.Prime
  let E := T.filter (exceptional D.b₁ D.h₂)
  let A := T.filter (fun p ↦ ¬ exceptional D.b₁ D.h₂ p)
  let w : ℕ → ℝ := fun p ↦ Real.log (p : ℝ)/(p : ℝ)
  let c : ℝ := 11*((D.m : ℝ)/D.k)*(D.b₁ : ℝ)
  let v : ℕ → ℝ := fun p ↦ (certifiedLoss D p : ℝ)*Real.log (p : ℝ)
  obtain ⟨hY,hYZ,hZB,hZ8⟩ := data_transition_endpoints D
  have hM' := (abs_le.mp (hM Y Z hY hYZ)).1
  have hlog := data_transition_log_lower D
  have hcut := (data_large_cutoff D (Y+1) (by change Y < Y+1; omega)).2.2.2
  have hE (p : ℕ) (hp : p ∈ E) :
      p.Prime ∧ Y < p ∧ exceptional D.b₁ D.h₂ p := by
    have h := Finset.mem_filter.mp hp
    have hpT := Finset.mem_filter.mp h.1
    exact ⟨hpT.2,(Finset.mem_Ioc.mp hpT.1).1,h.2⟩
  have hEx := large_exception_reciprocal_weight D.b₁ D.h₂ Y E hcut hE
  have hsplit : (∑ p ∈ E,w p)+(∑ p ∈ A,w p) = ∑ p ∈ T,w p := by
    exact Finset.sum_filter_add_sum_filter_not T (exceptional D.b₁ D.h₂) w
  have hmass : 2*Real.log (D.h₂ : ℝ)-C-
      ((80*D.h₂^3+1 : ℕ) : ℝ)*
        (Real.log ((D.b₁+40*D.h₂^3 : ℕ) : ℝ)/((Y+1 : ℕ) : ℝ)) ≤
      ∑ p ∈ A,w p := by
    change -(C) ≤ (∑ p ∈ T,w p)-Real.log ((Z : ℝ)/Y) at hM'
    change 2*Real.log (D.h₂ : ℝ) ≤ Real.log ((Z : ℝ)/Y) at hlog
    change (∑ p ∈ E,w p) ≤ _ at hEx
    linarith only [hM',hlog,hEx,hsplit]
  have hA (p : ℕ) (hp : p ∈ A) :
      p.Prime ∧ 7 ≤ p ∧ D.k*D.t < p ∧
      D.b₁/D.h₂^3 < p ∧ ¬ exceptional D.b₁ D.h₂ p ∧
      p ≤ 8*D.b₁/D.h₂ ∧ p ≤ D.b₁ := by
    have ha := Finset.mem_filter.mp hp
    have ht := Finset.mem_filter.mp ha.1
    have hi := Finset.mem_Ioc.mp ht.1
    have hQ := (data_large_cutoff D p hi.1).1
    have ht6 : 6 ≤ D.t := by
      have H := D.r_add_six_le_t
      omega
    have hk : 1 ≤ D.k := D.k_pos
    have hQ6 : 6 ≤ D.k*D.t := by
      calc
        6 ≤ D.t := ht6
        _ = 1*D.t := by simp
        _ ≤ D.k*D.t := Nat.mul_le_mul_right _ hk
    exact ⟨ht.2,by omega,hQ,hi.1,ha.2,hi.2.trans hZ8,hi.2.trans hZB⟩
  have hLower := transition_weighted_lower D A hA
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hsub : A ⊆ T := Finset.filter_subset _ _
  have hnon (p : ℕ) (hp : p ∈ T) : 0 ≤ v p := by
    have hp' := (Finset.mem_filter.mp hp).2
    have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp'.one_lt.le
    exact mul_nonneg (by positivity) (Real.log_nonneg hpR)
  change c * _ ≤ ∑ p ∈ T,v p
  calc
    _ ≤ c*(∑ p ∈ A,w p) := mul_le_mul_of_nonneg_left hmass hc
    _ ≤ ∑ p ∈ A,v p := hLower
    _ ≤ ∑ p ∈ T,v p := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun p hp _ ↦ hnon p hp)

/-- Bound the complete finite support of the clipped loss.
This endpoint also retains both level primes. -/
noncomputable def certifiedSupportBound {P} (D : Data P) : ℕ :=
  max (max (D.k*D.t) (D.b₁+40*D.h₂^3))
    (max (8*D.b₁/D.h₂) (max (D.g 0) (D.g 1)))

theorem certifiedLoss_zero_outside_support {P} (D : Data P) (p : ℕ)
    (hp : p.Prime) (hcut : certifiedSupportBound D < p) :
    certifiedLoss D p = 0 := by
  unfold certifiedSupportBound at hcut
  simp only [max_lt_iff] at hcut
  obtain ⟨⟨hQ,hU⟩,hZ,hg0,hg1⟩ := hcut
  have hh : D.b₁/D.h₂^3 ≤ D.b₁ := Nat.div_le_self _ _
  have hY : D.b₁/D.h₂^3 < p := by omega
  have hEx : ¬ exceptional D.b₁ D.h₂ p := by
    intro he
    have hu := exceptional_prime_le_endpoint D.b₁ D.h₂ p he
    omega
  apply certifiedLoss_far_zero D p hp.two_le hQ hY hEx hZ
  rintro (he | he) <;> omega

end SharpCrystalline
