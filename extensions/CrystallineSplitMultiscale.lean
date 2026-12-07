import New.Selmer.CrystallineSplitReducedSpacing
import New.Selmer.CrystallineSplitPackingConvolution
import New.Selmer.CrystallineSplitDataSuppliers
import New.Selmer.CrystallineSplitFullExactWindow

/-! A common multiscale support certificate on the actual relaxed source.
The finite adapter checks both local consumers, not a new loss provider.
The quantitative simultaneous sphere supplier is a separate theorem. -/
namespace SharpCrystalline
open Finset Real Filter Set Parameters NumberField

/-! The previous convolution audit supplies the exact averaging step.
This statement uses an arbitrary map from the common support, so neither
independence nor injectivity of the projected quotient is required. -/

section CommonIntersection
variable {X G : Type*} [DecidableEq X] [Group G] [Fintype G]

theorem common_pullback_translate (S : Finset X) (project : X → G) (A : Finset G) :
    ∃ g : G, (S.card : ℝ) * A.card ≤
      (Fintype.card G : ℝ) * (S.filter (fun x ↦ g * project x ∈ A)).card := by
  classical
  let h : G → ℝ := fun t ↦ if t ∈ A then 1 else 0
  let w : G → ℝ := fun t ↦ ∑ x ∈ S, if project x = t then 1 else 0
  let R : G → ℝ := fun g ↦ ∑ t : G, w t * h (g*t)
  have hw : (∑ t : G, w t) = S.card := by
    simp only [w]
    rw [Finset.sum_comm]
    simp
  have hh : (∑ t : G, h t) = A.card := by
    simp [h, ← Finset.sum_filter]
  have hR (g : G) : R g = (S.filter (fun x ↦ g * project x ∈ A)).card := by
    calc
      R g = ∑ x ∈ S, h (g * project x) := by
        simp only [R, w, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x hx
        rw [Finset.sum_eq_single (project x)]
        · simp
        · intro a ha hne
          simp [Ne.symm hne]
        · simp
      _ = (S.filter (fun x ↦ g * project x ∈ A)).card := by
        simp [h, ← Finset.sum_filter]
  obtain ⟨g, hg, hmax⟩ := Finset.exists_max_image Finset.univ R
    Finset.univ_nonempty
  have hsum : (∑ a : G, R a) = (S.card : ℝ) * A.card := by
    unfold R
    rw [finite_convolution_mass, hw, hh]
  refine ⟨g, ?_⟩
  rw [← hR, ← hsum]
  calc
    (∑ a : G, R a) ≤ ∑ _a : G, R g :=
      Finset.sum_le_sum fun a ha ↦ hmax a ha
    _ = (Fintype.card G : ℝ) * R g := by simp

end CommonIntersection

def RingArcFree (P : Parameters) (s : ℕ) (H : Finset (P.Φ s))
    (q B : ℕ) (f : ZMod (2 ^ (s + 1)) →+* ZMod q) : Prop :=
  let φ := P.placeClass (s := s) P.two_pow_dvd_N₁
  ∀ a b : ℕ, 0 < a → a < b → b ≤ B →
    ∀ σ ∈ H, ∀ τ ∈ H, ∀ ρ ∈ H,
      f (φ (τ / σ)).val ^ b = f (φ (ρ / σ)).val ^ a →
      f (φ (τ / σ)).val = 1

/-- Prime bands can choose different quotient maps. The actual thick support
is common to all bands and both clauses. Non-return hypotheses are explicit. -/
structure MultiscaleLocalSupply (P : Parameters) (s m r : ℕ)
    (H : Finset (P.Φ s)) : Prop where
  selmer : ∀ p i j : ℕ, p.Prime → p ≤ (r + 1 - m) * (5 * r) → 0 < i → i < j →
    j ≤ 4 * p.log ((r ^ 8) ^ 3) →
    RingArcFree P s H (2 ^ (s + 1)) (2*j) (RingHom.id _) ∨
    ∃ h : ℕ, ∃ hd : 2 ^ (h + 1) ∣ 2 ^ (s + 1),
      RingArcFree P s H (2 ^ (h + 1)) (2*j) (ZMod.castHom hd _) ∧
      (p : ZMod (2 ^ (h + 1))) ^ (2*i) ≠ 1
  depth : ∀ p : ℕ, p.Prime → chiK P.d p ≠ 1 → p ≤ r + 1 - m →
    ∃ cut : ℕ, cut ≤ s ∧
      (∀ e : ℕ, cut ≤ e → ((r + 1 - m : ℕ) : ℝ) * (p : ℝ) *
        (2 : ℝ) ^ (e + 1) ≤ 4 * (p : ℝ) ^ e) ∧
      ∀ i j : ℕ, 0 < i → i < j → j ≤ 2*cut →
        ∃ h : ℕ, ∃ hd : 2 ^ (h + 1) ∣ 2 ^ (s + 1),
          RingArcFree P s H (2 ^ (h + 1)) j (ZMod.castHom hd _) ∧
          ((-(p : ℤ)) : ZMod (2 ^ (h + 1))) ^ i ≠ 1

set_option maxHeartbeats 12000000 in
theorem multiscale_localSpacing {P : Parameters} {s m r : ℕ}
    {H : Finset (P.Φ s)} (C : MultiscaleLocalSupply P s m r H) :
    LocalSpacing P s m r H := by
  classical
  let φ := P.placeClass (s := s) P.two_pow_dvd_N₁
  constructor
  · intro p i j hp hpbound hi hij hj σ hσ τ hτ ρ hρ hu hv
    have hrel : (φ (τ / σ)).val ^ (2*j) = (φ (ρ / σ)).val ^ (2*i) :=
      primitive_arc_relation _ _ (p : ZMod (2 ^ (s + 1))) 1 i j
        (by simpa only [one_mul] using hu) (by simpa only [one_mul] using hv)
    rcases C.selmer p i j hp hpbound hi hij hj with hfull | ⟨h, hd, hfree, hno⟩
    · apply Units.ext
      change (φ (τ / σ)).val = 1
      exact hfull (2*i) (2*j) (by omega) (by omega) le_rfl
        σ hσ τ hτ ρ hρ hrel
    · let f := ZMod.castHom hd (ZMod (2 ^ (h + 1)))
      have hr : f (φ (τ / σ)).val ^ (2*j) =
          f (φ (ρ / σ)).val ^ (2*i) := by
        simpa only [map_pow] using congrArg f hrel
      have hh : f (φ (τ / σ)).val = 1 :=
        hfree (2*i) (2*j) (by omega) (by omega) le_rfl σ hσ τ hτ ρ hρ hr
      have hp' := congrArg f hu
      change f ((φ (τ / σ)).val ^ 2) =
        f ((p : ZMod (2 ^ (s + 1))) ^ (2*i)) at hp'
      rw [map_pow, hh, one_pow, map_pow, map_natCast] at hp'
      have hc : (p : ZMod (2 ^ (h + 1))) ^ (2*i) = 1 := hp'.symm
      exact False.elim (hno hc)
  · intro p hp hn hk
    letI : Fact p.Prime := ⟨hp⟩
    obtain ⟨cut,hcut,htail,hband⟩ := C.depth p hp hn hk
    refine ⟨cut,hcut,htail,?_⟩
    intro σ i j hi hij hj hσ hτ hρ
    obtain ⟨h,hd,hfree,hno⟩ := hband i j hi hij hj
    let f := ZMod.castHom hd (ZMod (2 ^ (h + 1)))
    let z := P.placeOfInt s (-(p : ℤ))
    have hz : (φ z).val = (-(p : ℤ) : ZMod (2 ^ (s + 1))) := by
      have hraw : (P.placeClass (s := s) P.two_pow_dvd_N₁
          (P.placeOfInt s (-(p : ℤ)))).val =
          Int.cast (R := ZMod (2 ^ (s + 1))) (-(p : ℤ)) := by
        exact P.placeClass_placeOfInt
          (isCoprime_N₀_of_not_dvd (hn ∘ @chiK_eq_one_of_dvd P p 0 hp)).neg_left
      simpa only [φ, z, Int.cast_neg, Int.cast_natCast] using hraw
    have hval (e : ℕ) : (φ (z^e*σ / σ)).val =
        ((-(p : ℤ)) : ZMod (2 ^ (s + 1))) ^ e := by
      simp [map_div, map_mul, map_pow, hz]
    have hrel : (φ (z^i*σ / σ)).val ^ j =
        (φ (z^j*σ / σ)).val ^ i := by
      rw [hval i, hval j, ← pow_mul, ← pow_mul, Nat.mul_comm i j]
    have hr : f (φ (z^i*σ / σ)).val ^ j =
        f (φ (z^j*σ / σ)).val ^ i := by
      simpa only [map_pow] using congrArg f hrel
    have hh : f (φ (z^i*σ / σ)).val = 1 :=
      hfree i j hi hij le_rfl σ hσ (z^i*σ) hτ (z^j*σ) hρ hr
    apply hno
    have hc := congrArg f (hval i)
    change f (φ (z^i*σ / σ)).val = f ((-(p : ℤ) : ZMod (2 ^ (s + 1))) ^ i) at hc
    rw [hh, map_pow] at hc
    have hc' : f (-(p : ZMod (2 ^ (s + 1)))) ^ i = 1 := by
      simpa only [Int.cast_neg, Int.cast_natCast] using hc.symm
    rw [map_neg, map_natCast] at hc'
    simpa only [Int.cast_neg, Int.cast_natCast] using hc'

/-- The actual Data constructor is independent of any single-sphere witness.
Its density threshold is an arbitrary real bound on the same support. -/
theorem data_from_multiscale_supplier (P : Parameters) (y L u density : ℝ)
    (s m r : ℕ) (hs : s ≤ 32 * y)
    (hscale : 1e12 * P.c ≤ log L ∧ 100 * log L ≤ y ∧
      1e6 * y ≤ u ∧ 1e6 * u ≤ L ∧ 6 * log u ≤ log L)
    (hm : (m : ℝ) ∈ Icc (exp (y / 2)) (2 * exp (y / 2)))
    (hr : (r : ℝ) ∈ Icc (exp (5 * y)) (3 * exp (5 * y)))
    (hmp : ∃ e, m = 2 ^ (e + 1) ∧ s = (e + 1) * 22)
    (hrp : ∃ e, r = 3 ^ (e + 1))
    (H : Finset (P.Φ s)) (hsize : density ≤ #H)
    (hcong : ∀ {q} (d : q ∣ P.N₁ s), q ∣ P.N₀ * 3 ^ (Nat.log 3 s + 5) →
      ∀ σ ∈ H, P.placeClass d σ = -1)
    (C : MultiscaleLocalSupply P s m r H)
    (G : AuxiliaryPrimeSupply P s L)
    (hwin : ∀ U ∈ Icc (100 * L) (2 ^ s), ∃ p : ℕ, p.Prime ∧
      p ≡ 1 [MOD P.Mω s ^ 2] ∧ log (p : ℝ) ∈ Icc U (U + √L)) :
    ∃ D : Data P, D.logX = y ∧ D.logB = L ∧ D.logX₁ = u ∧
      D.s = s ∧ D.m = m ∧ D.r = r ∧
      (∃ hDs : D.s = s, hDs ▸ D.thick = H) ∧ density ≤ #D.thick := by
  let D : Data P := {
    logX := y
    logB := L
    logX₁ := u
    s := s
    m := m
    r := r
    s_le := hs
    thick := H
    g := G.g
    piG := G.piG
    scale := hscale
    m_mem := hm
    r_mem := hr
    m_pow := hmp
    r_pow := hrp
    thick_eq_neg_one_mod := hcong
    three_term := Or.inr (multiscale_localSpacing C)
    g_prime := G.g_prime
    g_modEq_one := G.g_modEq_one
    dvd_g_sub_one := G.dvd_g_sub_one
    g_injective := G.g_injective
    g_mem := G.g_mem
    norm_piG := G.norm_piG
    exists_prime_window := hwin
  }
  exact ⟨D,rfl,rfl,rfl,rfl,rfl,rfl,⟨rfl,rfl⟩,hsize⟩

end SharpCrystalline
