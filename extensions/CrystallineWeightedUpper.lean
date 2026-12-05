import New.Selmer.CrystallineTransitionLower

/-! Pointwise and finite-sum upper envelopes for every regime.
The lower bound and all earlier declarations are unchanged. The prime
distribution and exception counting estimates are a subsequent step. -/
namespace SharpCrystalline

open Finset Nat

private theorem floor_cast_le_real (n d : ℕ) (hd : 0 < d) :
    ((n/d : ℕ) : ℝ) ≤ (n : ℝ)/d := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  apply (le_div_iff₀ hdR).2
  exact_mod_cast Nat.div_mul_le_self n d

theorem ceilDiv_cast_le_real (n d : ℕ) (hd : 0 < d) :
    (ceilDiv n d : ℝ) ≤ (n : ℝ)/d+1 := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hn : ((n+d-1 : ℕ) : ℝ) ≤ (n : ℝ)+(d : ℝ) := by
    exact_mod_cast (Nat.sub_le (n+d) 1)
  unfold ceilDiv
  calc
    _ ≤ ((n+d-1 : ℕ) : ℝ)/d := floor_cast_le_real _ _ hd
    _ ≤ ((n : ℝ)+d)/d := div_le_div_of_nonneg_right hn hdR.le
    _ = _ := by rw [add_div, div_self (ne_of_gt hdR)]

/-- Bound for X in the small-prime branch. The logarithms are natural
number logarithms, not silently replaced by real logarithms. -/
theorem smallX_real_upper (B G h eta p : ℕ) (hp : 2 ≤ p) (hh : 0 < h) :
    (smallX B G h eta p : ℝ) ≤
      (2*(h : ℝ)*((B : ℝ)+eta))/(h : ℝ)^3+1+
      (36*G*(p.log (h^3)+1+(1+p.log h)+p.log (2*(B+eta))) : ℕ) := by
  let J := p.log (h^3)
  let n := 2*h*(B+eta)
  let d := p^(J+1)
  let L := 36*G*(J+1+(1+p.log h)+p.log (2*(B+eta)))
  have hp1 : 1 < p := by omega
  have hd : 0 < d := by dsimp [d]; positivity
  have hpow : h^3 < d := Nat.lt_pow_succ_log_self hp1 _
  have hH : (0 : ℝ) < (h : ℝ)^3 := by positivity
  have hpowR : (h : ℝ)^3 ≤ (d : ℝ) := by exact_mod_cast hpow.le
  have hc := ceilDiv_cast_le_real n d hd
  have hdv : (n : ℝ)/d ≤ (n : ℝ)/(h : ℝ)^3 :=
    div_le_div_of_nonneg_left (by positivity) hH hpowR
  have hmax : smallX B G h eta p ≤ ceilDiv n d + L := by
    change max (ceilDiv n d) L ≤ ceilDiv n d + L
    exact max_le (by omega) (by omega)
  have hmaxR : (smallX B G h eta p : ℝ) ≤
      (ceilDiv n d : ℝ)+(L : ℝ) := by exact_mod_cast hmax
  have hb : (n : ℝ) = 2*(h : ℝ)*((B : ℝ)+eta) := by
    dsimp [n]; push_cast; ring
  change (smallX B G h eta p : ℝ) ≤
    2*(h : ℝ)*((B : ℝ)+eta)/(h : ℝ)^3+1+(L : ℝ)
  rw [← hb]
  linarith only [hc, hdv, hmaxR]

/-- The middle branch: floor divisions and maximum bounded separately. -/
theorem twoK_real_upper (B G eta V p : ℕ) (hp : 0 < p) :
    (twoK B G eta V p : ℝ) ≤
      ((B : ℝ)+eta)/(p : ℝ)^2+2*((G : ℝ)+eta)/p+
      (V : ℝ)+4*(eta : ℝ)+2 := by
  let u := (B+eta)/p^2+1
  let v := 2*(G+eta)/p+1
  let w := V+4*eta
  have hsum (u v w : ℕ) : max (max u v) w ≤ u+v+w := by
    exact max_le (max_le (by omega) (by omega)) (by omega)
  have hm : twoK B G eta V p ≤ u+v+w := by
    change max (max u v) w ≤ u+v+w
    exact hsum u v w
  have hmR : (twoK B G eta V p : ℝ) ≤
      (u : ℝ)+(v : ℝ)+(w : ℝ) := by exact_mod_cast hm
  have hp2 : 0 < p^2 := by positivity
  have hu := floor_cast_le_real (B+eta) (p^2) hp2
  have hv := floor_cast_le_real (2*(G+eta)) p hp
  push_cast at hu hv
  dsimp only [u, v, w] at hmR
  push_cast at hmR
  linarith only [hmR, hu, hv]

private theorem reciprocal_shift_upper (B W p : ℝ)
    (hB : 0 ≤ B) (hW : 0 ≤ W) (hp : 7 ≤ p) :
    (B+W)/(p-3) ≤ B/p+6*B/p^2+2*W/p := by
  have hp0 : 0 < p := by linarith
  have hd : 0 < p-3 := by linarith
  have hinv : 1/(p-3) ≤ 2/p := by
    apply (div_le_div_iff₀ hd hp0).2
    linarith
  have h1 := mul_le_mul_of_nonneg_left hinv
    (show 0 ≤ 3*B/p by positivity)
  have h2 := mul_le_mul_of_nonneg_left hinv hW
  have he : (B+W)/(p-3) =
      B/p+(3*B/p)*(1/(p-3))+W*(1/(p-3)) := by
    field_simp [ne_of_gt hp0, ne_of_gt hd] <;> ring
  have he1 : (3*B/p)*(2/p) = 6*B/p^2 := by
    field_simp [ne_of_gt hp0] <;> ring
  have he2 : W*(2/p) = 2*W/p := by ring
  rw [he1] at h1
  rw [he2] at h2
  rw [he]
  linarith only [h1,h2]

/-- The coefficient of B/p is exactly one, with explicit lower-order errors. -/
theorem fewA_real_upper (B eta V p : ℕ) (hp : 7 ≤ p) :
    (fewA B eta V p : ℝ) ≤ (B : ℝ)/p+
      6*(B : ℝ)/(p : ℝ)^2+2*(2*(eta : ℝ)+V)/p+1 := by
  have hd : 0 < p-3 := by omega
  have h3 : 3 ≤ p := by omega
  have hpR : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have ha := ceilDiv_cast_le_real (B+2*eta+V) (p-3) hd
  have hb := reciprocal_shift_upper (B : ℝ) (2*(eta : ℝ)+V) (p : ℝ)
    (by positivity) (by positivity) hpR
  rw [Nat.cast_sub h3] at ha
  push_cast at ha
  unfold fewA
  rw [← add_assoc] at hb
  linarith only [ha,hb]

/-- Explicit majorant, keeping the genuine branch partition. -/
noncomputable def crystallineUpperEnvelope {P} (D : Data P) (p : ℕ) : ℝ := by
  classical
  let h := D.h₂
  let B := D.b₁
  let G := D.b₂
  let eta := h^2+1
  let V := 4*D.t
  let q : ℝ := (D.m : ℝ)/D.k
  exact if p ≤ D.k*D.t then
    2*(D.t : ℝ)*10^4*
      (2*(h : ℝ)*((B : ℝ)+eta)/(h : ℝ)^3+1+
        (36*G*(p.log (h^3)+1+(1+p.log h)+p.log (2*(B+eta))) : ℕ))*
      (p.log (h^3)+1 : ℕ)
    else if p ≤ B/h^3 ∨ exceptional B h p then
      2*(D.t : ℝ)*10^4*
        (((B : ℝ)+eta)/(p : ℝ)^2+2*((G : ℝ)+eta)/p+
          (V : ℝ)+4*(eta : ℝ)+2)*
        (p.log (2*(B+eta))+1 : ℕ)
    else if p ≤ 8*B/h then
      11*(q*((B : ℝ)/p+6*(B : ℝ)/(p : ℝ)^2+
        2*(2*(eta : ℝ)+V)/p+2)+((V : ℝ)+1))
    else 0

/-- All four crystalline branches, with the original factor t preserved. -/
theorem crystallineLoss_le_upperEnvelope {P} (D : Data P) (p : ℕ)
    (hp : 2 ≤ p) :
    (crystallineLossCandidate D p : ℝ) ≤ crystallineUpperEnvelope D p := by
  classical
  have hh : 0 < D.h₂ := by
    have H := D.k_add_t_add_one_le_h₂
    omega
  have hp0 : 0 < p := by omega
  have ht6 : 6 ≤ D.t := by
    have H := D.r_add_six_le_t
    omega
  have hQ6 : 6 ≤ D.k*D.t := by
    calc
      6 ≤ D.t := ht6
      _ = 1*D.t := by simp
      _ ≤ D.k*D.t := by gcongr <;> exact D.k_pos
  by_cases hs : p ≤ D.k*D.t
  · simp only [crystallineLossCandidate, crystallineUpperEnvelope, if_pos hs]
    have hx := smallX_real_upper D.b₁ D.b₂ D.h₂ (D.h₂^2+1) p hp hh
    push_cast at hx ⊢
    gcongr <;> norm_num
  · have hp7 : 7 ≤ p := by omega
    by_cases hm : p ≤ D.b₁/D.h₂^3 ∨ exceptional D.b₁ D.h₂ p
    · simp only [crystallineLossCandidate, crystallineUpperEnvelope, if_neg hs, if_pos hm]
      have hk := twoK_real_upper D.b₁ D.b₂ (D.h₂^2+1) (4*D.t) p hp0
      push_cast at hk ⊢
      gcongr <;> norm_num
    · by_cases hf : p ≤ 8*D.b₁/D.h₂
      · simp only [crystallineLossCandidate, crystallineUpperEnvelope,
          if_neg hs, if_neg hm, if_pos hf]
        have ha := fewA_real_upper D.b₁ (D.h₂^2+1) (4*D.t) p hp7
        have ha' : (fewA D.b₁ (D.h₂^2+1) (4*D.t) p : ℝ)+1 ≤
            (D.b₁ : ℝ)/p+6*(D.b₁ : ℝ)/(p : ℝ)^2+
              2*(2*((D.h₂^2+1 : ℕ) : ℝ)+(4*D.t : ℕ))/p+2 := by
          linarith only [ha]
        push_cast at ha' ⊢
        have hmul := mul_le_mul_of_nonneg_left ha'
          (by positivity : 0 ≤ (D.m : ℝ)/D.k)
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith only [hmul]
      · simp [crystallineLossCandidate, crystallineUpperEnvelope,
          if_neg hs, if_neg hm, if_neg hf]

/-- Uniform arithmetic guard removes the fallback for every prime. The
maximum is bounded by the sum, never by a choice of one local type. -/
theorem certifiedLoss_le_crystalline_add_tame {P} (D : Data P) (p : ℕ)
    (hp : 2 ≤ p) :
    certifiedLoss D p ≤ crystallineLossCandidate D p+tameLossCandidate D p := by
  rw [certifiedLoss_eq_min_of_ge_two D p hp, minLossCandidate]
  apply (min_le_right _ _).trans
  unfold proposedLoss
  exact max_le (le_add_of_nonneg_right (by positivity))
    (le_add_of_nonneg_left (by positivity))

/-- The large middle/exceptional branch is cheap once both floor terms
vanish. Retain the exact hypotheses for later admissible-scale discharge. -/
theorem large_exception_crystalline_upper {P} (D : Data P) (p : ℕ)
    (hQ : D.k*D.t < p)
    (hmid : p ≤ D.b₁/D.h₂^3 ∨ exceptional D.b₁ D.h₂ p)
    (hsq : 2*(D.b₁+(D.h₂^2+1)) < p^2)
    (hl : 2*(D.b₂+(D.h₂^2+1)) < p) :
    crystallineLossCandidate D p ≤
      ((2*D.t*10^4*(4*D.t+4*(D.h₂^2+1))*2 : ℕ) : NNReal) := by
  classical
  have h1 : (D.b₁+(D.h₂^2+1))/p^2 = 0 :=
    Nat.div_eq_of_lt (by omega)
  have h2 : 2*(D.b₂+(D.h₂^2+1))/p = 0 :=
    Nat.div_eq_of_lt hl
  have hK : twoK D.b₁ D.b₂ (D.h₂^2+1) (4*D.t) p =
      4*D.t+4*(D.h₂^2+1) := by
    unfold twoK
    rw [h1,h2]
    simp only [zero_add, max_self]
    exact max_eq_right (by omega)
  have hn : 2*(D.b₁+(D.h₂^2+1)) ≠ 0 := by positivity
  have hlog : p.log (2*(D.b₁+(D.h₂^2+1))) < 2 :=
    Nat.log_lt_of_lt_pow hn hsq
  have hlog' : p.log (2*(D.b₁+(D.h₂^2+1)))+1 ≤ 2 := by omega
  simp only [crystallineLossCandidate, if_neg (not_le_of_gt hQ), if_pos hmid, hK]
  exact_mod_cast (Nat.mul_le_mul_left (2*D.t*10^4*(4*D.t+4*(D.h₂^2+1))) hlog')

/-- Outside every crystalline regime and both level primes the certified
loss vanishes. No tame-overlap assumption is made elsewhere. -/
theorem certifiedLoss_far_zero {P} (D : Data P) (p : ℕ)
    (hp : 2 ≤ p) (hQ : D.k*D.t < p) (hY : D.b₁/D.h₂^3 < p)
    (hEx : ¬ exceptional D.b₁ D.h₂ p) (hZ : 8*D.b₁/D.h₂ < p)
    (hg : ¬ (p = D.g 0 ∨ p = D.g 1)) :
    certifiedLoss D p = 0 := by
  classical
  have hm : ¬ (p ≤ D.b₁/D.h₂^3 ∨ exceptional D.b₁ D.h₂ p) := by
    rintro (h | h)
    · omega
    · exact hEx h
  have hu := certifiedLoss_le_crystalline_add_tame D p hp
  simp only [crystallineLossCandidate, tameLossCandidate, if_neg (not_le_of_gt hQ),
    if_neg hm, if_neg (not_le_of_gt hZ), if_neg hg, zero_add] at hu
  exact le_antisymm hu (by positivity)

/-- Finite weighted upper sum with every branch and tame contribution retained. -/
theorem certified_weighted_upperEnvelope {P} (D : Data P) (T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime) :
    (∑ p ∈ T, (certifiedLoss D p : ℝ)*Real.log (p : ℝ)) ≤
      (∑ p ∈ T, crystallineUpperEnvelope D p*Real.log (p : ℝ))+
      (∑ p ∈ T, (tameLossCandidate D p : ℝ)*Real.log (p : ℝ)) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p hpT
  have hp := hT p hpT
  have h1 : (certifiedLoss D p : ℝ) ≤
      (crystallineLossCandidate D p : ℝ)+(tameLossCandidate D p : ℝ) := by
    exact_mod_cast certifiedLoss_le_crystalline_add_tame D p hp.two_le
  have h2 := crystallineLoss_le_upperEnvelope D p hp.two_le
  have h3 : (certifiedLoss D p : ℝ) ≤
      crystallineUpperEnvelope D p+(tameLossCandidate D p : ℝ) := by
    linarith only [h1,h2]
  have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
  have hlog := Real.log_nonneg hpR
  calc
    _ ≤ (crystallineUpperEnvelope D p+(tameLossCandidate D p : ℝ))*
        Real.log (p : ℝ) := mul_le_mul_of_nonneg_right h3 hlog
    _ = _ := by ring

end SharpCrystalline
