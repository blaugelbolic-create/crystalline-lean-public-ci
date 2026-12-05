import New.Selmer.CrystallineCertificates
import New.Data.Magnitudes

/-! Uniform numerical certificates. Independent of local representations.
The checked v4 package and its end-to-end theorem are not modified. -/
open Classical

namespace SharpCrystalline

private lemma uniform_ceil_lower (n d : ℕ) (hd : 0 < d) :
    n ≤ d * ceilDiv n d := by
  unfold ceilDiv
  have he := Nat.div_add_mod (n + d - 1) d
  have hr := Nat.mod_lt (n + d - 1) hd
  omega

private lemma uniform_ceil_upper (n d u : ℕ) (hd : 0 < d)
    (hu : n ≤ u * d) : ceilDiv n d ≤ u := by
  unfold ceilDiv
  have hm : (u + 1) * d = u * d + d := by ring
  have ht : n + d - 1 < (u + 1) * d := by omega
  have hv := (Nat.div_lt_iff_lt_mul hd).2 ht
  omega

set_option maxHeartbeats 4000000 in
theorem uniform_arithmetic_certificates (h B G Q V m p : ℕ)
    (hp : 2 ≤ p) (hQ6 : 6 ≤ Q)
    (hq : 99 * (Q*Q+(V+1)*Q+Q+V+m) ≤ h)
    (hg : 99 * h^3 ≤ G) (hb : 99 * (G*h^3+G) ≤ B) :
    let eta := h^2+1
    let J := p.log (h^3)
    let X := smallX B G h eta p
    let K := twoK B G eta V p
    let a := fewA B eta V p
    let radius := 6*(a+eta+V)
    if p ≤ Q then
      2*h*(B+eta) ≤ p^(J+1)*X ∧ 8*h ≤ p^(J+1) ∧
      V+8*G ≤ 9*G ∧ G+eta+V ≤ 2*G ∧
      11*(p^J+1)*9*G ≤ B ∧
      36*G*(J+1+(1+p.log h)+p.log (2*(B+eta))) ≤ X
    else if p ≤ B/h^3 ∨ exceptional B h p then
      7 ≤ p ∧ B+eta < K*p^2 ∧ 2*(G+eta) < K*p ∧
      V+4*eta ≤ K ∧ 5*(V+4*eta) ≤ G ∧ G ≤ B
    else
      7 ≤ p ∧ B+2*eta+V ≤ (p-3)*a ∧ radius < G ∧
      radius < p ∧ G+eta+radius < p ∧ radius+eta ≤ 40*h^3 ∧
      40*h^3 < B ∧ (8*B/h < p → 2*a < h) := by
  let H := h^3
  let eta := h^2+1
  let J := p.log H
  let X := smallX B G h eta p
  let K := twoK B G eta V p
  let a := fewA B eta V p
  let radius := 6*(a+eta+V)
  change (if p ≤ Q then
      2*h*(B+eta) ≤ p^(J+1)*X ∧ 8*h ≤ p^(J+1) ∧
      V+8*G ≤ 9*G ∧ G+eta+V ≤ 2*G ∧
      11*(p^J+1)*9*G ≤ B ∧
      36*G*(J+1+(1+p.log h)+p.log (2*(B+eta))) ≤ X
    else if p ≤ B/H ∨ exceptional B h p then
      7 ≤ p ∧ B+eta < K*p^2 ∧ 2*(G+eta) < K*p ∧
      V+4*eta ≤ K ∧ 5*(V+4*eta) ≤ G ∧ G ≤ B
    else
      7 ≤ p ∧ B+2*eta+V ≤ (p-3)*a ∧ radius < G ∧
      radius < p ∧ G+eta+radius < p ∧ radius+eta ≤ 40*H ∧
      40*H < B ∧ (8*B/h < p → 2*a < h))
  have hh : 297 ≤ h := by omega
  have hV : V ≤ h := by omega
  have hh0 : 0 < h := by omega
  have hH0 : 0 < H := by dsimp [H]; positivity
  have hsquare : 8*h ≤ h^2 := by
    calc
      8*h ≤ h*h := by gcongr <;> omega
      _ = h^2 := by ring
  have hcubic : 4*h^2 ≤ H := by
    calc
      4*h^2 ≤ h*h^2 := by gcongr <;> omega
      _ = H := by dsimp [H]; ring
  have hEta : 2*eta+V ≤ H := by
    dsimp only [eta]
    omega
  have h8 : 8*h ≤ H := by omega
  have hG : 99*H ≤ G := hg
  have hB : 99*(G*H+G) ≤ B := hb
  have hB' : 99*G*(H+1) ≤ B := by
    calc
      99*G*(H+1) = 99*(G*H+G) := by ring
      _ ≤ B := hB
  have hGB : G ≤ B := by omega
  have hBH : 99*G*H ≤ B := by
    calc
      99*G*H ≤ 99*G*(H+1) := by gcongr <;> omega
      _ ≤ B := hB'
  have h40 : 40*H < B := by omega
  by_cases hsmall : p ≤ Q
  · rw [if_pos hsmall]
    have hp1 : 1 < p := by omega
    have hpow : H < p^(J+1) := Nat.lt_pow_succ_log_self hp1 H
    have hpow0 : 0 < p^(J+1) := by omega
    have hlog : p^J ≤ H := Nat.pow_log_le_self p (by omega : H ≠ 0)
    have hX1 : ceilDiv (2*h*(B+eta)) (p^(J+1)) ≤ X := by
      exact le_max_left _ _
    have hX2 : 36*G*(J+1+(1+p.log h)+p.log (2*(B+eta))) ≤ X := by
      exact le_max_right _ _
    refine ⟨?_, by omega, by omega, by omega, ?_, hX2⟩
    · calc
        2*h*(B+eta) ≤ p^(J+1)*ceilDiv (2*h*(B+eta)) (p^(J+1)) :=
          uniform_ceil_lower _ _ hpow0
        _ ≤ p^(J+1)*X := by gcongr
    · calc
        11*(p^J+1)*9*G = 99*G*(p^J+1) := by ring
        _ ≤ 99*G*(H+1) := by gcongr
        _ ≤ B := hB'
  · rw [if_neg hsmall]
    have hp7 : 7 ≤ p := by omega
    have hp0 : 0 < p := by omega
    by_cases hmid : p ≤ B/H ∨ exceptional B h p
    · rw [if_pos hmid]
      have hK1 : (B+eta)/p^2+1 ≤ K :=
        (le_max_left _ _).trans (le_max_left _ _)
      have hK2 : 2*(G+eta)/p+1 ≤ K :=
        (le_max_right _ _).trans (le_max_left _ _)
      have hK3 : V+4*eta ≤ K := le_max_right _ _
      have hpsq : 0 < p^2 := by positivity
      have h1 : B+eta < ((B+eta)/p^2+1)*p^2 :=
        (Nat.div_lt_iff_lt_mul hpsq).1 (by omega)
      have h2 : 2*(G+eta) < (2*(G+eta)/p+1)*p :=
        (Nat.div_lt_iff_lt_mul hp0).1 (by omega)
      refine ⟨hp7, ?_, ?_, hK3, by omega, hGB⟩
      · exact h1.trans_le (by gcongr)
      · exact h2.trans_le (by gcongr)
    · rw [if_neg hmid]
      have hfar : B/H < p := by
        have hn : ¬ p ≤ B/H := fun ht => hmid (Or.inl ht)
        omega
      have hBp : B < p*H := (Nat.div_lt_iff_lt_mul hH0).1 hfar
      have hpG : 99*G < p := by
        by_contra hn
        have hm : p ≤ 99*G := by omega
        have hx : p*H ≤ 99*G*H := by gcongr
        omega
      have hd : 0 < p-3 := by omega
      have haDef : a = ceilDiv (B+2*eta+V) (p-3) := rfl
      have haUpper : a ≤ 2*H := by
        rw [haDef]
        apply uniform_ceil_upper _ _ _ hd
        calc
          B+2*eta+V ≤ (p+1)*H := by rw [Nat.add_mul]; omega
          _ ≤ (2*(p-3))*H := by gcongr <;> omega
          _ = (2*H)*(p-3) := by ring
      have haLower : B+2*eta+V ≤ (p-3)*a := by
        rw [haDef]
        exact uniform_ceil_lower _ _ hd
      have hr : radius = 6*(a+eta+V) := rfl
      refine ⟨hp7, haLower, by omega, by omega, by omega, by omega, h40, ?_⟩
      intro hEnd
      have hpH : 8*B < p*h := (Nat.div_lt_iff_lt_mul hh0).1 hEnd
      let u := (h-1)/2
      have hu1 : h ≤ 3*u := by dsimp [u]; omega
      have hu2 : 2*u < h := by dsimp [u]; omega
      have hp12 : 12 ≤ p := by omega
      have hfactor : 3*p ≤ 4*(p-3) := by
        clear * - hp12
        omega
      have hprod : p*h ≤ 4*((p-3)*u) := by
        calc
          p*h ≤ p*(3*u) := Nat.mul_le_mul_left p hu1
          _ = (3*p)*u := by ring
          _ ≤ (4*(p-3))*u := Nat.mul_le_mul_right u hfactor
          _ = 4*((p-3)*u) := by ring
      have hau : a ≤ u := by
        rw [haDef]
        apply uniform_ceil_upper _ _ _ hd
        rw [Nat.mul_comm u (p-3)]
        omega
      omega

set_option maxHeartbeats 12000000 in
theorem arithmeticReady_of_data_ge_two {P} (D : Data P) (p : ℕ)
    (hp : 2 ≤ p) : arithmeticReady D p := by
  classical
  have ht6 : 6 ≤ D.t := by
    have ht := D.r_add_six_le_t
    omega
  have hQ6 : 6 ≤ D.k*D.t := by
    calc
      6 ≤ D.t := ht6
      _ = 1*D.t := by simp
      _ ≤ D.k*D.t := by gcongr <;> exact D.k_pos
  have hq : 99 * ((D.k*D.t)*(D.k*D.t)+(4*D.t+1)*(D.k*D.t)+D.k*D.t+4*D.t+D.m) ≤ D.h₂ :=
    D.nat_le_of_hasLogBound
  have hg : 99 * D.h₂^3 ≤ D.b₂ := D.nat_le_of_hasLogBound
  have hb : 99 * (D.b₂*D.h₂^3+D.b₂) ≤ D.b₁ := D.nat_le_of_hasLogBound
  unfold arithmeticReady
  exact ⟨hp, D.t_odd.pos,
    uniform_arithmetic_certificates D.h₂ D.b₁ D.b₂ (D.k*D.t) (4*D.t) D.m p hp hQ6 hq hg hb⟩

theorem arithmeticReady_of_data {P} (D : Data P) (p : ℕ) [hp : ThePrime p] :
    arithmeticReady D p := arithmeticReady_of_data_ge_two D p hp.out.two_le

theorem certifiedLoss_eq_min_of_ge_two {P} (D : Data P) (p : ℕ)
    (hp : 2 ≤ p) : certifiedLoss D p = minLossCandidate D p := by
  classical
  simp only [certifiedLoss, if_pos (arithmeticReady_of_data_ge_two D p hp)]

theorem certifiedRowBudget_eq_candidate_of_ge_two {P} (D : Data P) (p : ℕ)
    (hp : 2 ≤ p) : certifiedRowBudget D p = rowBudgetCandidate D p := by
  unfold certifiedRowBudget rowBudgetCandidate
  rw [certifiedLoss_eq_min_of_ge_two D p hp]

end SharpCrystalline
