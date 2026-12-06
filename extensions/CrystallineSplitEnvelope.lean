import New.Selmer.CrystallineSplitProvider

/-! Primewise selection of complete joint witnesses. Gauge and index
cannot be minimized independently: each selected pair has its own common
lattice witness, uniformly in the twists. The global rescaling can use
different choices at different primes. No change to admissible data,
comparison maps, or the filling theorem. -/

namespace SharpCrystalline

open Data Finset Real Parameters Module Submodule LevelPlaces.LevelForm

theorem select_joint_provider {P} (D : Data P) {ι : Type*}
    (A I : ι → ℕ → ℝ) (H : ∀ i, JointLocalProvider D (A i) (I i))
    (s : ℕ → ι) :
    JointLocalProvider D (fun p ↦ A (s p) p) (fun p ↦ I (s p) p) where
  witness := by
    intro p hp hpad β hc
    exact (H (s p)).witness hc
  index_zero_off_support := by
    intro p hp
    exact (H (s p)).index_zero_off_support p hp

noncomputable def envelopeWeight {P} (D : Data P) : ℝ :=
  10 * log (1 + D.b^2)

noncomputable def envelopeLocal {P} (D : Data P) (A I : ℕ → ℝ) (p : ℕ) : ℝ :=
  (2 * A p + envelopeWeight D * I p) * log p

noncomputable def envelopeChoice {P} (D : Data P) (A I : Bool → ℕ → ℝ) (p : ℕ) : Bool := by
  classical
  exact if envelopeLocal D (A false) (I false) p ≤
    envelopeLocal D (A true) (I true) p then false else true

lemma envelope_local_eq_min {P} (D : Data P) (A I : Bool → ℕ → ℝ) (p : ℕ) :
    envelopeLocal D (A (envelopeChoice D A I p))
      (I (envelopeChoice D A I p)) p =
      min (envelopeLocal D (A false) (I false) p)
          (envelopeLocal D (A true) (I true) p) := by
  classical
  unfold envelopeChoice
  split_ifs with h
  · rw [min_eq_left h]
  · rw [min_eq_right (le_of_lt (lt_of_not_ge h))]

lemma envelope_sum_eq {P} (D : Data P) (A I : Bool → ℕ → ℝ) (S : Finset ℕ) :
    2 * (∑ p ∈ S, A (envelopeChoice D A I p) p * log p) +
    envelopeWeight D * (∑ p ∈ S, I (envelopeChoice D A I p) p * log p) =
      ∑ p ∈ S, min (envelopeLocal D (A false) (I false) p)
                    (envelopeLocal D (A true) (I true) p) := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  calc
    _ = envelopeLocal D (A (envelopeChoice D A I p))
        (I (envelopeChoice D A I p)) p := by unfold envelopeLocal; ring
    _ = _ := envelope_local_eq_min D A I p

private lemma finite_weighted_cap (F : ℕ → ℝ) (S U : Finset ℕ)
    (hzero : ∀ p ∉ S, F p = 0) (hnon : ∀ p ∈ S, 0 ≤ F p) :
    U.sum F ≤ S.sum F := by
  classical
  calc
    _ ≤ (U ∪ S).sum F := sum_le_sum_of_subset_of_nonneg subset_union_left (by
      intro p hp hpu
      exact hnon p ((mem_union.mp hp).resolve_left hpu))
    _ = S.sum F := (sum_subset subset_union_right (by
      intro p hp hps
      exact hzero p hps)).symm

set_option maxHeartbeats 12000000 in
theorem provider_explicit_star_envelope {P} (D : Data P) (E : Finset ℕ)
    (hE : ∀ p ∈ E, p.Prime) (A I : Bool → ℕ → ℝ)
    (H : ∀ i, JointLocalProvider D (A i) (I i))
    (hA0 : ∀ i p, p ∉ D.nonsplitPrimes ∪ {D.N} → A i p = 0)
    (hA : ∀ i p, 0 ≤ A i p) (hI : ∀ i p, 0 ≤ I i p)
    {C Ls Ll AG : ℝ} (hC : 0 ≤ C) (normCap : ChainNormAt D C)
    (comparison : ∀ j : D.LiftIndex, JointComparisonAt j AG)
    (shortCap : span ℂ {φ : D.ramifiedColumns | IsShort (exp Ls) φ.1.1} = ⊤)
    (levelCap : D.heightPerRow ≤ D.mainHeight - D.m * D.remainder + Ll)
    (hLs : 0 ≤ Ls) (hLl : 0 ≤ Ll) :
    D.m * D.remainder ≤
      linkedTheoremCCost D
        (factRowCap D - E.sum (fun p ↦ 4*(D.f : ℝ)*
          ((_root_.loss D p : ℝ)-(certifiedLoss D p : ℝ))*log (p : ℝ))) AG +
      C + Ls + Ll + 5*D.x^99 +
      ∑ p ∈ D.nonsplitPrimes ∪ {D.N},
        min (envelopeLocal D (A false) (I false) p)
            (envelopeLocal D (A true) (I true) p) := by
  classical
  let S := D.nonsplitPrimes ∪ {D.N}
  let s := envelopeChoice D A I
  let a := fun p ↦ A (s p) p
  let i := fun p ↦ I (s p) p
  have Hs : JointLocalProvider D a i := select_joint_provider D A I H s
  have ha0 : ∀ p, p ∉ S → a p = 0 := fun p hp ↦ hA0 (s p) p hp
  have ha (U : Finset ℕ) : ∑ p ∈ U, a p * log p ≤ ∑ p ∈ S, a p * log p :=
    finite_weighted_cap _ S U
      (fun p hp ↦ by rw [ha0 p hp, zero_mul])
      (fun p _ ↦ mul_nonneg (hA (s p) p) (log_natCast_nonneg p))
  have hi (U : Finset ℕ) : ∑ p ∈ U, i p * log p ≤ ∑ p ∈ S, i p * log p :=
    finite_weighted_cap _ S U
      (fun p hp ↦ by rw [Hs.index_zero_off_support p hp, zero_mul])
      (fun p _ ↦ mul_nonneg (hI (s p) p) (log_natCast_nonneg p))
  have hglobal := provider_explicit_star D E hE Hs ha0 hC normCap comparison
    ha hi shortCap levelCap hLs hLl
  have heq : 2 * (∑ p ∈ S, a p * log p) +
      10 * log (1 + D.b^2) * (∑ p ∈ S, i p * log p) =
      ∑ p ∈ S, min (envelopeLocal D (A false) (I false) p)
        (envelopeLocal D (A true) (I true) p) := by
    simpa only [a, i, s, envelopeWeight] using envelope_sum_eq D A I S
  unfold combinedLengthCost at hglobal
  dsimp only [S] at hglobal heq
  linarith only [hglobal, heq]

end SharpCrystalline
