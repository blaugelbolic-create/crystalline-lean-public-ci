import New.Selmer.CrystallineSplitReducedSpacing
import New.Selmer.CrystallineSplitDataSuppliers
import New.Selmer.CrystallineSplitFullExactWindow

/-! A bridge on the relaxed source tree. Its hypotheses are exclusively
scalar order/cut bounds, not a local representation or global theorem.
The original source is patched only by the separately audited replay. -/
namespace SharpCrystalline
open Finset Real Filter Set Parameters NumberField

lemma reduce_placeClass {P : Parameters} {s q : ℕ}
    (hd : q ∣ 2 ^ (s + 1)) (σ : P.Φ s) :
    ZMod.unitsMap hd (P.placeClass P.two_pow_dvd_N₁ σ) =
      P.placeClass (dvd_trans hd P.two_pow_dvd_N₁) σ := by
  change ((ZMod.unitsMap hd).comp (P.placeClass P.two_pow_dvd_N₁)) σ = _
  unfold Parameters.placeClass
  rw [← MonoidHom.comp_assoc, ZMod.unitsMap_comp]

lemma reduced_ratio_small {P : Parameters} {s n M h B : ℕ}
    (T : ReducedThickSupply P s n M h B) (hd : 2 ^ (h + 1) ∣ 2 ^ (s + 1))
    (hc : 2 ^ (h + 1) ∣ P.N₀ * 3 ^ (Nat.log 3 s + 5) * 2 ^ h)
    (σ τ : P.Φ s) (hσ : σ ∈ T.thick) (hτ : τ ∈ T.thick) :
    ZMod.castHom hd (ZMod (2 ^ (h + 1)))
      (P.placeClass P.two_pow_dvd_N₁ (τ / σ)).val = 1 := by
  change (ZMod.unitsMap hd (P.placeClass P.two_pow_dvd_N₁ (τ / σ))).val = 1
  rw [reduce_placeClass hd, map_div, T.congruence _ hc τ hτ, T.congruence _ hc σ hσ]
  simp

/-- Two return indices factor through the same actual order. -/
lemma order_cut_factor {G : Type*} [Monoid G] (z : G) {i j : ℕ}
    (hi : 0 < i) (hij : i < j) (h1 : z ^ i = 1) (h2 : z ^ j = 1) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ i = orderOf z * a ∧ j = orderOf z * b ∧
      b = j / orderOf z := by
  have hd1 := orderOf_dvd_of_pow_eq_one h1
  have hd2 := orderOf_dvd_of_pow_eq_one h2
  obtain ⟨a, ha⟩ := hd1
  obtain ⟨b, hb⟩ := hd2
  have hd : 0 < orderOf z := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at ha
    omega
  have ha0 : 0 < a := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at ha
    omega
  have hab : a < b := by
    by_contra! h
    have := Nat.mul_le_mul_left (orderOf z) h
    rw [← ha, ← hb] at this
    omega
  exact ⟨a,b,ha0,hab,ha,hb,by rw [hb, Nat.mul_comm, Nat.mul_div_cancel _ hd]⟩

/-- The arithmetic obligations remaining after factoring actual orders.
The short-return hypotheses are used only on returns, not all primes. -/
structure ReducedOrderCuts (P : Parameters) (s m r h B : ℕ) : Prop where
  small_dvd : 2 ^ (h + 1) ∣ 2 ^ (s + 1)
  congruence_dvd : 2 ^ (h + 1) ∣ P.N₀ * 3 ^ (Nat.log 3 s + 5) * 2 ^ h
  selmer : ∀ (p j : ℕ), p.Prime → 0 < j → j ≤ 4 * p.log ((r ^ 8) ^ 3) →
    ((p : ZMod (2 ^ (h + 1))) ^ 2) ^ j = 1 →
    2 * (j / orderOf ((p : ZMod (2 ^ (h + 1))) ^ 2)) ≤ B
  depth : ∀ p : ℕ, p.Prime → chiK P.d p ≠ 1 → p ≤ r + 1 - m →
    ∃ cut : ℕ, cut ≤ s ∧
      (∀ e : ℕ, cut ≤ e → ((r + 1 - m : ℕ) : ℝ) * (p : ℝ) *
        (2 : ℝ) ^ (e + 1) ≤ 4 * (p : ℝ) ^ e) ∧
      ∀ i j : ℕ, 0 < i → i < j → j ≤ 2 * cut →
        ((-(p : ℤ)) : ZMod (2 ^ (h + 1))) ^ j = 1 →
        j / orderOf ((-(p : ℤ)) : ZMod (2 ^ (h + 1))) ≤ B ∧
        ((-(p : ℤ)) : ZMod (2 ^ (s + 1))) ^ i ≠ 1

set_option maxHeartbeats 12000000 in
theorem reduced_supply_localSpacing {P : Parameters} {s m r n M h B : ℕ}
    (T : ReducedThickSupply P s n M h B) (C : ReducedOrderCuts P s m r h B) :
    LocalSpacing P s m r T.thick := by
  classical
  let proj := ZMod.castHom C.small_dvd (ZMod (2 ^ (h + 1)))
  let φ := P.placeClass (s := s) P.two_pow_dvd_N₁
  constructor
  · intro p i j hp hi hij hj σ hσ τ hτ ρ hρ hu hv
    have h1 : ((p : ZMod (2 ^ (h + 1))) ^ 2) ^ i = 1 := by
      have hh := congrArg proj hu
      change proj ((φ (τ / σ)).val ^ 2) = proj ((p : ZMod (2 ^ (s + 1))) ^ (2 * i)) at hh
      rw [map_pow, reduced_ratio_small T C.small_dvd C.congruence_dvd σ τ hσ hτ,
        one_pow, map_pow, map_natCast, pow_mul] at hh
      exact hh.symm
    have h2 : ((p : ZMod (2 ^ (h + 1))) ^ 2) ^ j = 1 := by
      have hh := congrArg proj hv
      change proj ((φ (ρ / σ)).val ^ 2) = proj ((p : ZMod (2 ^ (s + 1))) ^ (2 * j)) at hh
      rw [map_pow, reduced_ratio_small T C.small_dvd C.congruence_dvd σ ρ hσ hρ,
        one_pow, map_pow, map_natCast, pow_mul] at hh
      exact hh.symm
    obtain ⟨a,b,ha,hab,hai,hbj,hdiv⟩ := order_cut_factor _ hi hij h1 h2
    have hB := C.selmer p j hp (by omega) hj h2
    rw [← hdiv] at hB
    apply T.three_term (2*a) (2*b) (by omega) (by omega) hB σ hσ τ hτ ρ hρ
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val]
    exact primitive_arc_relation _ _ (p : ZMod (2 ^ (s + 1))) _ a b
      (by rw [← hai]; exact hu) (by rw [← hbj]; exact hv)
  · intro p hp hn hk
    obtain ⟨cut,hcut,htail,hB⟩ := C.depth p hp hn hk
    refine ⟨cut,hcut,htail,?_⟩
    intro σ i j hi hij hj hσ hτ hρ
    letI : Fact p.Prime := ⟨hp⟩
    let z := P.placeOfInt s (-(p : ℤ))
    have hz : (φ z).val = (-(p : ℤ) : ZMod (2 ^ (s + 1))) := by
      change (P.placeClass P.two_pow_dvd_N₁ (P.placeOfInt s (-(p : ℤ)))).val =
        -(p : ZMod (2 ^ (s + 1)))
      rw [P.placeClass_placeOfInt
        (isCoprime_N₀_of_not_dvd (hn ∘ @chiK_eq_one_of_dvd P p 0 hp)).neg_left]
      push_cast
    have hval (e : ℕ) : (φ (z^e*σ / σ)).val =
        ((-(p : ℤ)) : ZMod (2 ^ (s + 1))) ^ e := by
      simp [map_div, map_mul, map_pow, hz]
    have hret (e : ℕ) (he : z^e*σ ∈ T.thick) :
        ((-(p : ℤ)) : ZMod (2 ^ (h + 1))) ^ e = 1 := by
      have hh := reduced_ratio_small T C.small_dvd C.congruence_dvd σ (z^e*σ) hσ he
      change proj (φ (z^e*σ / σ)).val = 1 at hh
      rw [hval, map_pow] at hh
      have hh' : proj (-(p : ZMod (2 ^ (s + 1)))) ^ e = 1 := by
        simpa only [Int.cast_neg, Int.cast_natCast] using hh
      rw [map_neg, map_natCast] at hh'
      simpa only [Int.cast_neg, Int.cast_natCast] using hh'
    have h1 := hret i hτ
    have h2 := hret j hρ
    obtain ⟨a,b,ha,hab,hai,hbj,hdiv⟩ := order_cut_factor _ hi hij h1 h2
    obtain ⟨hb,hno⟩ := hB i j hi hij hj h2
    rw [← hdiv] at hb
    have hrel : (φ (z^i*σ / σ))^b = (φ (z^j*σ / σ))^a := by
      simp only [map_div, map_mul, map_pow, mul_div_cancel_right]
      rw [← pow_mul, ← pow_mul, hai, hbj]
      congr 1 <;> ring
    have htr := T.three_term a b ha hab hb σ hσ (z^i*σ) hτ (z^j*σ) hρ hrel
    apply hno
    rw [← hval i, htr]
    rfl

/-- The actual new Data constructor, not an original universal-spacing
record in disguise. The density lower bound is retained verbatim. -/
theorem data_from_reduced_supplier (P : Parameters) (y L u : ℝ) (s m r n M h B : ℕ)
    (hs : s ≤ 32 * y)
    (hscale : 1e12 * P.c ≤ log L ∧ 100 * log L ≤ y ∧
      1e6 * y ≤ u ∧ 1e6 * u ≤ L ∧ 6 * log u ≤ log L)
    (hm : (m : ℝ) ∈ Icc (exp (y / 2)) (2 * exp (y / 2)))
    (hr : (r : ℝ) ∈ Icc (exp (5 * y)) (3 * exp (5 * y)))
    (hmp : ∃ e, m = 2 ^ (e + 1) ∧ s = (e + 1) * 22)
    (hrp : ∃ e, r = 3 ^ (e + 1))
    (T : ReducedThickSupply P s n M h B) (C : ReducedOrderCuts P s m r h B)
    (G : AuxiliaryPrimeSupply P s L)
    (hwin : ∀ U ∈ Icc (100 * L) (2 ^ s), ∃ p : ℕ, p.Prime ∧
      p ≡ 1 [MOD P.Mω s ^ 2] ∧ log (p : ℝ) ∈ Icc U (U + √L)) :
    ∃ D : Data P, D.logX = y ∧ D.logB = L ∧ D.logX₁ = u ∧
      D.s = s ∧ D.m = m ∧ D.r = r ∧
      (∃ hDs : D.s = s, hDs ▸ D.thick = T.thick) ∧
      (M ^ n / (n * M ^ 2) : ℝ) ≤ #D.thick := by
  let D : Data P := {
    logX := y
    logB := L
    logX₁ := u
    s := s
    m := m
    r := r
    s_le := hs
    thick := T.thick
    g := G.g
    piG := G.piG
    scale := hscale
    m_mem := hm
    r_mem := hr
    m_pow := hmp
    r_pow := hrp
    thick_eq_neg_one_mod := fun d k σ hσ ↦ T.congruence d
      (dvd_trans k (dvd_mul_right _ _)) σ hσ
    three_term := Or.inr (reduced_supply_localSpacing T C)
    g_prime := G.g_prime
    g_modEq_one := G.g_modEq_one
    dvd_g_sub_one := G.dvd_g_sub_one
    g_injective := G.g_injective
    g_mem := G.g_mem
    norm_piG := G.norm_piG
    exists_prime_window := hwin
  }
  exact ⟨D,rfl,rfl,rfl,rfl,rfl,rfl,⟨rfl,rfl⟩,T.size⟩

end SharpCrystalline
