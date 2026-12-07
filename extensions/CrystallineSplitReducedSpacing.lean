import New.Data.DataExist

/-! Variable coefficient and congruence Behrend supplier. This does not
construct original Data at reduced B: the two actual local consumers
must be replayed with their more precise cutoffs. -/
namespace SharpCrystalline
open Finset Behrend Real NumberField ClassGroup NeZero QuadField Parameters

structure ReducedThickSupply (P : Parameters) (s n M h B : ℕ) where
  thick : Finset (P.Φ s)
  size : (M ^ n / (n * M ^ 2) : ℝ) ≤ #thick
  congruence : ∀ {q} (d : q ∣ P.N₁ s), q ∣ (P.N₀ * 3 ^ (Nat.log 3 s + 5)) * 2 ^ h →
    ∀ σ ∈ thick, P.placeClass d σ = -1
  three_term : let φ := P.placeClass P.two_pow_dvd_N₁
    ∀ i j, 0 < i → i < j → j ≤ B →
      ∀ σ ∈ thick, ∀ τ ∈ thick, ∀ ρ ∈ thick,
        φ (τ / σ) ^ j = φ (ρ / σ) ^ i → φ (τ / σ) = 1

theorem reduced_thick_supply (P : Parameters) (s n M h B : ℕ) (hB : 0 < B)
    (hcap : ((P.N₀ * 3 ^ (Nat.log 3 s + 5)) * 2 ^ h + 2) * (B * M) ^ n ≤ 2 ^ s) :
    Nonempty (ReducedThickSupply P s n M h B) := by
  let A := (P.N₀ * 3 ^ (Nat.log 3 s + 5)) * 2 ^ h
  let φ := P.placeClass (s := s) P.two_pow_dvd_N₁
  let g := P.placeOfInt s (A + 1)
  have he := @Parameters.placeClass_placeOfInt P s (A + 1) (mod_cast by simp [A, Nat.mul_assoc])
  have ho : 2 ^ s ≤ (A + 2) * orderOf (φ g) := by
    have hn : ((A : ℤ) + 1).natAbs = A + 1 := by omega
    simpa only [hn, Nat.add_assoc] using
      (@two_pow_le_of_pow_eq_one (A + 1) (mod_cast by simp [A]) _ s (orderOf_pos _)
        (he ▸ Units.ext_iff.1 (pow_orderOf_eq_one (φ g))))
  have hpow : (B * M) ^ n ≤ orderOf (φ g) := by
    apply le_of_mul_le_mul_left (a := (A + 2 : ℕ)) _ (by omega)
    exact (show (A + 2) * (B * M) ^ n ≤ 2 ^ s from hcap).trans ho
  obtain ⟨T, t1, t2, t3⟩ := exists_three_term_free φ (P.placeOfInt s (-1)) g n M
    B hB hpow
  refine ⟨⟨T, t2, ?_, t3⟩⟩
  intro q d k
  intro σ hσ
  obtain ⟨e, rfl⟩ := t1 σ hσ
  have hk : (A : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff A q).2 k
  have hgq : P.placeClass d g = 1 := by
    apply Units.ext
    change (P.placeClass d (P.placeOfInt s ((A : ℤ) + 1))).val = 1
    rw [he]
    push_cast
    simp [hk]
  simp [map_mul, map_pow, hgq, Units.ext_iff, P.placeClass_placeOfInt isCoprime_one_left.neg_left]


/-- Small primes cannot have a short power returning to the congruence
coset. The same source order bound used in DataExist supplies this. -/
lemma small_prime_power_exclusion (p h i : ℕ) (hp : 1 < p) (hi : 0 < i)
    (hbound : (p + 1) * i < 2 ^ h) :
    (p : ZMod (2 ^ (h + 1))) ^ i ≠ 1 := by
  intro he
  have H := @two_pow_le_of_pow_eq_one (p : ℤ) (by simpa using hp) i h hi
    (by simpa using he)
  exact (not_le_of_gt hbound) (by simpa using H)

lemma reduced_supply_arc_conflict {P : Parameters} {s n M h B : ℕ}
    (T : ReducedThickSupply P s n M h B)
    (σ τ ρ : P.Φ s) (hσ : σ ∈ T.thick) (hτ : τ ∈ T.thick) (hρ : ρ ∈ T.thick)
    {i j : ℕ} (hi : 0 < i) (hij : i < j) (hj : j ≤ B)
    (z : (ZMod (2 ^ (s + 1)))ˣ)
    (h1 : P.placeClass P.two_pow_dvd_N₁ (τ / σ) = z ^ i)
    (h2 : P.placeClass P.two_pow_dvd_N₁ (ρ / σ) = z ^ j) :
    z ^ i = 1 := by
  have he : (P.placeClass P.two_pow_dvd_N₁ (τ / σ)) ^ j =
      (P.placeClass P.two_pow_dvd_N₁ (ρ / σ)) ^ i := by
    rw [h1, h2, ← pow_mul, ← pow_mul, Nat.mul_comm i j]
  exact h1.symm.trans (T.three_term i j hi hij hj σ hσ τ hτ ρ hρ he)

/-- Scalar tail bound for DepthPairs. The source's original e >= s
is sufficient, but a much smaller prime-dependent threshold works. -/
lemma reduced_packing_tail (p n c : ℝ) (e : ℕ) (hp : 0 < p)
    (hc : 0 ≤ c) (hscale : 2 * n ≤ c * (p / 2) ^ e / p) :
    n / p ^ e ≤ c / p / 2 ^ (e+1) := by
  have hpe : 0 < p ^ e := pow_pos hp _
  apply (div_le_iff₀ hpe).2
  rw [pow_succ]
  rw [div_pow] at hscale
  have hh : 0 < (2 : ℝ) ^ e := by positivity
  calc
    n ≤ c * (p ^ e / 2 ^ e) / p / 2 := by linarith
    _ = c / p / (2 ^ e * 2) * p ^ e := by
      field_simp [ne_of_gt hp, ne_of_gt hh] <;> ring

/-! A primitive relation uses the order in the *smaller* congruence
quotient. The two source consumers must still be replayed. -/

lemma primitive_arc_order_divides {G H : Type*} [Monoid G] [Monoid H]
    (proj : G →* H) (u v z : G) (i j : ℕ)
    (huproj : proj u = 1) (hvproj : proj v = 1)
    (hu : u ^ 2 = z ^ (2 * i)) (hv : v ^ 2 = z ^ (2 * j)) :
    orderOf (proj (z ^ 2)) ∣ i ∧ orderOf (proj (z ^ 2)) ∣ j := by
  constructor
  · apply orderOf_dvd_of_pow_eq_one
    simpa [pow_mul, huproj] using (congrArg proj hu).symm
  · apply orderOf_dvd_of_pow_eq_one
    simpa [pow_mul, hvproj] using (congrArg proj hv).symm

lemma primitive_arc_relation {G : Type*} [Monoid G]
    (u v z : G) (d a b : ℕ)
    (hu : u ^ 2 = z ^ (2 * (d * a)))
    (hv : v ^ 2 = z ^ (2 * (d * b))) :
    u ^ (2 * b) = v ^ (2 * a) := by
  calc
    u ^ (2 * b) = (u ^ 2) ^ b := pow_mul u 2 b
    _ = (z ^ (2 * (d * a))) ^ b := by rw [hu]
    _ = (z ^ (2 * (d * b))) ^ a := by
      simp only [← pow_mul]
      congr 1 <;> ring
    _ = (v ^ 2) ^ a := by rw [hv]
    _ = v ^ (2 * a) := (pow_mul v 2 a).symm

lemma reduced_primitive_arc_conflict {P : Parameters} {s n M h B : ℕ}
    (T : ReducedThickSupply P s n M h B)
    (σ τ ρ : P.Φ s) (hσ : σ ∈ T.thick) (hτ : τ ∈ T.thick) (hρ : ρ ∈ T.thick)
    (d a b : ℕ) (ha : 0 < a) (hab : a < b) (hb : 2 * b ≤ B)
    (z : (ZMod (2 ^ (s + 1)))ˣ)
    (hu : P.placeClass P.two_pow_dvd_N₁ (τ / σ) ^ 2 = z ^ (2 * (d * a)))
    (hv : P.placeClass P.two_pow_dvd_N₁ (ρ / σ) ^ 2 = z ^ (2 * (d * b))) :
    P.placeClass P.two_pow_dvd_N₁ (τ / σ) = 1 := by
  exact T.three_term (2 * a) (2 * b) (by omega) (by omega) hb
    σ hσ τ hτ ρ hρ (primitive_arc_relation _ _ z d a b hu hv)

end SharpCrystalline
