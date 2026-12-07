import New.Selmer.CrystallineSplitReducedSpacing
import New.Selmer.CrystallineBound
import New.Curve.DepthPairs

/-! Projected-order resonance and actual local alternative. This is an
experimental source-level integration gate, not a global new theorem. -/
namespace SharpCrystalline
open Nat Finset Real Lift Module Parameters

lemma dyadic_factor_cancel {a e A J : ℕ} (he : e ≠ 0) (hle : e ≤ 2 ^ J)
    (h : 2 ^ (A + J) ∣ a * e) : 2 ^ A ∣ a := by
  by_cases ha : a = 0
  · simp [ha]
  have hef : e.factorization 2 ≤ J := by
    by_contra! hgt
    have hd : 2 ^ (J + 1) ∣ e :=
      (Nat.prime_two.pow_dvd_iff_le_factorization he).2 (by omega)
    have hge := Nat.le_of_dvd (Nat.pos_of_ne_zero he) hd
    rw [pow_succ] at hge
    have hp : 0 < (2 : ℕ) ^ J := by positivity
    omega
  have hs := (Nat.prime_two.pow_dvd_iff_le_factorization
    (Nat.mul_ne_zero ha he)).1 h
  rw [Nat.factorization_mul ha he] at hs
  simp only [Finsupp.add_apply] at hs
  exact (Nat.prime_two.pow_dvd_iff_le_factorization ha).2 (by omega)

lemma dyadic_factor_cancel_int {a : ℤ} {e A J : ℕ}
    (he : e ≠ 0) (hle : e ≤ 2 ^ J)
    (h : (2 : ℤ) ^ (A + J) ∣ a * (e : ℤ)) : (2 : ℤ) ^ A ∣ a := by
  have htwo : (2 : ℤ).natAbs = 2 := rfl
  have hn : 2 ^ (A + J) ∣ a.natAbs * e := by
    simpa only [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_natCast, htwo] using
      (Int.natAbs_dvd_natAbs.mpr h)
  apply Int.natAbs_dvd_natAbs.mp
  simpa only [Int.natAbs_pow, Int.natAbs_natCast, htwo] using
    (dyadic_factor_cancel he hle hn)

theorem projected_return_resonance (z : ℤ) (e A J : ℕ)
    (he : 0 < e) (hle : e ≤ 2 ^ J)
    (h : (z : ZMod (2 ^ (A + J + 1))) ^ e = 1) :
    (2 : ℤ) ^ A ∣ z - 1 ∨ (2 : ℤ) ^ A ∣ z + 1 := by
  rcases two_pow_dvd_or_of_pow_eq_one (s := A + J) he h with h | h
  · exact Or.inl (dyadic_factor_cancel_int (ne_of_gt he) hle h)
  · exact Or.inr (dyadic_factor_cancel_int (ne_of_gt he) hle h)

set_option maxHeartbeats 12000000 in
/-- The actual local two-size theorem, independently of the small-prime
sparsity test, provided the exact unramified letter windows are supplied. -/
lemma resonant_two_size_defect {ℓ} [hp : ThePrime ℓ]
    [Γ : GroupOverGp ℓ] [TopologicalSpace Γ]
    {O : CoeffRing ℓ} {L : GalLattice O Γ}
    (k : KummerChart Γ) (ζ : k.LetterRoot O)
    {U U'} {T : k.Letter → Prop} [DecidablePred T] {ε : k.Letter → ℤˣ}
    {η V B G K : ℕ}
    (hL : InClass ⊤ ⊥ U' L)
    (hj : Topology.IsOpenEmbedding Γ.overGp.toGp)
    (hk : k.IsUnramified) (hp7 : 7 ≤ ℓ) (hη : 1 ≤ η)
    (hv : ∀ i,
      IsInJumpWindow η (-ε i) (ite (T i) B G) V (k.letterJumps ζ U i) ∧
      IsInJumpWindow η (ε i) (ite (T i) B G) V (k.letterJumps ζ U' i))
    (hG : 5 * (V + 4 * η) ≤ G) (hGB : G ≤ B)
    (hK : B < K * ℓ ^ 2 ∧ 2 * G < K * ℓ ∧ V + 4 * η ≤ K)
    {y : NNReal}
    (hy : (finrank O L * (2 * (10 ^ 4 * (K * (ℓ.log (2 * B) + 1)))) : ℕ) ≤ y) :
    O.normLength (relLength (crysCocycles L.ρ)
      (cupOrthogonal (InClass ⊤ ⊥ U) L)) ≤ Γ.overGp.toGp.range.index * y := by
  refine normLength_defect_le (k := 10 ^ 4 * (K * (ℓ.log (2 * B) + 1))) hL.isPotCrys (by exact_mod_cast hy) ?_
  intro c hc
  refine k.mem_cupOrthogonal_of_scaledCupBounds ζ hj le_top le_rfl hL
    (U := U) _ ⟨c, hc⟩ ?_
  intro Y a P v
  exact P.scaledCupBounds_two_sizes (W := V + 4 * η)
    le_rfl hv hη rfl hk hp7 hG hGB hK v _

/-- Zero selected mass is a valid original packing. An added factorial
reserve can therefore pay a finite exceptional class without changing
the packing witness type. -/
lemma resonance_zero_packing {P : Parameters} {s p : ℕ}
    (n : P.Φ s → ℕ) : IsFrobPacking p n (fun _ ↦ 0) (fun _ ↦ 0) := by
  simp [IsFrobPacking]

/-- Local capacity at exponent one. The predecessor quote is bounded
by the incoming capacity, before integer rounding. -/
lemma resonance_chain_capacity (p n q : ℕ) (hq : q ≤ n) :
    p * ((n - q) / p) + q ≤ n := by
  have h := Nat.mul_div_le (n - q) p
  omega

/-- Rounding and the predecessor charge are paid separately; no loss
proportional to the whole first quotient is necessary. -/
lemma resonance_chain_rounding (p n q : ℕ) (hp : 0 < p) (hq : q ≤ n) :
    n ≤ p * ((n - q) / p) + q + (p - 1) := by
  have h := Nat.div_add_mod (n - q) p
  have hrem := Nat.mod_lt (n - q) hp
  omega

end SharpCrystalline
