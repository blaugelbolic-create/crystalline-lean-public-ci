import New.Data.DataExist

/-! Variable-dimension Behrend adapter, using only the already verified
finite sphere theorem and the original source's coarse 2-adic order
bound. The logarithm of the lost polynomial factor is lower order. -/
namespace SharpCrystalline
open Finset Behrend Real NumberField ClassGroup NeZero QuadField Parameters

structure ThickSupply (P : Parameters) (s n M : ℕ) where
  thick : Finset (P.Φ s)
  size : (M ^ n / (n * M ^ 2) : ℝ) ≤ #thick
  congruence : ∀ {q} (d : q ∣ P.N₁ s), q ∣ P.N₀ * 3 ^ (Nat.log 3 s + 5) →
    ∀ σ ∈ thick, P.placeClass d σ = -1
  three_term : let φ := P.placeClass P.two_pow_dvd_N₁
    ∀ i j, 0 < i → i < j → j ≤ 324 * s →
      ∀ σ ∈ thick, ∀ τ ∈ thick, ∀ ρ ∈ thick,
        φ (τ / σ) ^ j = φ (ρ / σ) ^ i → φ (τ / σ) = 1

theorem dynamic_thick_supply (P : Parameters) (s n M : ℕ) (hs : 0 < s)
    (hcap : (P.N₀ * 3 ^ (Nat.log 3 s + 5) + 2) * (324 * s * M) ^ n ≤ 2 ^ s) :
    Nonempty (ThickSupply P s n M) := by
  let A := P.N₀ * 3 ^ (Nat.log 3 s + 5)
  let φ := P.placeClass (s := s) P.two_pow_dvd_N₁
  let g := P.placeOfInt s (A + 1)
  have he := @Parameters.placeClass_placeOfInt P s (A + 1) (mod_cast by simp [A])
  have ho : 2 ^ s ≤ (A + 2) * orderOf (φ g) := by
    have hn : ((A : ℤ) + 1).natAbs = A + 1 := by omega
    simpa only [hn, Nat.add_assoc] using
      (@two_pow_le_of_pow_eq_one (A + 1) (mod_cast by simp [A]) _ s (orderOf_pos _)
        (he ▸ Units.ext_iff.1 (pow_orderOf_eq_one (φ g))))
  have hpow : (324 * s * M) ^ n ≤ orderOf (φ g) := by
    apply le_of_mul_le_mul_left (a := (A + 2 : ℕ)) _ (by omega)
    exact (show (A + 2) * (324 * s * M) ^ n ≤ 2 ^ s from hcap).trans ho
  obtain ⟨T, t1, t2, t3⟩ := exists_three_term_free φ (P.placeOfInt s (-1)) g n M
    (324 * s) (by omega) hpow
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

end SharpCrystalline
