import New.Columns.JetExponentBound

/-! Candidate source replay of the marked low-column reserve.
The separate `deltaP` charge is not included in this estimate.
This module has not yet been checked by Lean. -/

noncomputable section

open Finset Nat Parameters Real

attribute [local grind] Data.IsMarked Data.IsServed Data.p_mem_inducedPlace
  Data.inducedPlace_mul Nat.Prime.dvd_mul
  Nat.prime_dvd_prime_iff_eq not_dvd_N₁_mul_d_of_inert smul_eq_star_iff_inert star_star

namespace Data

variable {P} {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p]
  {Λ : Finset (FinPlace D.E)} {j : ℕ}

lemma IsMarked.evenPlaces_subset_tops_of_m_le (H : D.IsMarked Λ) (hpm : D.m ≤ p) :
    D.evenPlaces Λ ⊆ D.tops := by
  intro σ hσ
  have hσ' : inducedPlace σ ∈ Λ := by simpa [evenPlaces] using hσ
  obtain ⟨_, _, _, e⟩ := H.2 ⟨_, hσ'⟩
  rw [ceilLogM, clog_eq_one D.nat_le_of_hasLogBound hpm] at e
  grind [inducedPlace_eq_or_star_iff, H.3, tops, one_pow, o₀, orderOf_eq_one_iff]

set_option maxHeartbeats 12000000 in
lemma IsMarked.sum_lowColumns_reserve (H : D.IsMarked Λ) (hj : j < D.m) :
    (D.ceilLogM p : ℝ) * (∑ σ ∈ D.evenPlaces Λ, (D.lowColumns j σ : ℝ)) -
        (#(D.tops ∩ D.evenPlaces Λ) : ℝ) * (D.a / D.x₁) ≤
      (D.ceilLogM p : ℝ) * D.f * D.x^60 +
        (if p < D.m then (D.ceilLogM p : ℝ) * D.f * (D.a / D.x₁) else 0) := by
  classical
  have hsum : (∑ σ ∈ D.evenPlaces Λ, (D.lowColumns j σ : ℝ)) ≤
      (#(D.evenPlaces Λ) : ℝ) * (D.a / D.x₁ + D.x^60) := by
    calc
      _ ≤ ∑ σ ∈ D.evenPlaces Λ, (D.a / D.x₁ + D.x^60) := by
        apply sum_le_sum
        intro σ hσ
        have hσ' : inducedPlace σ ∈ Λ := by simpa [evenPlaces] using hσ
        have ht := H.notMem_thick σ (.inl hσ')
        simpa [nominalWeight, ht] using (D.lowColumns_lowBoxes_bounds hj σ).2.1
      _ = _ := by simp [mul_add]
  have hcard : (#(D.evenPlaces Λ) : ℝ) ≤ D.f := by
    exact_mod_cast (card_le_univ (D.evenPlaces Λ))
  have hdepth : (0 : ℝ) ≤ D.ceilLogM p := by positivity
  have ha : (0 : ℝ) ≤ D.a / D.x₁ := by positivity
  have hx : (0 : ℝ) ≤ D.x^60 := by positivity
  by_cases hp : p < D.m
  · rw [if_pos hp]
    have hbound := mul_le_mul_of_nonneg_left hsum hdepth
    have hcard' := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hcard (add_nonneg ha hx)) hdepth
    have htop : (0 : ℝ) ≤ (#(D.tops ∩ D.evenPlaces Λ) : ℝ) * (D.a / D.x₁) := by
      positivity
    nlinarith
  · have hpm : D.m ≤ p := le_of_not_gt hp
    have hs : D.ceilLogM p = 1 := by
      rw [ceilLogM, clog_eq_one D.nat_le_of_hasLogBound hpm]
    have htop : #(D.tops ∩ D.evenPlaces Λ) = #(D.evenPlaces Λ) := by
      rw [Finset.inter_eq_right.mpr (H.evenPlaces_subset_tops_of_m_le hpm)]
    rw [if_neg hp, hs, htop]
    have hcard' := mul_le_mul_of_nonneg_right hcard hx
    norm_num
    nlinarith

/-- The transfer cost retains the actual mark count at every lift. -/
lemma IsMarked.sum_lowColumns_reserve_with_transfer (H : D.IsMarked Λ) :
    (∑ i ∈ range D.m, ((#Λ : ℝ) * (D.deltaP p : ℝ) +
        ((D.ceilLogM p : ℝ) * (∑ σ ∈ D.evenPlaces Λ, (D.lowColumns i σ : ℝ)) -
          (#(D.tops ∩ D.evenPlaces Λ) : ℝ) * (D.a / D.x₁)))) ≤
      (D.m : ℝ) * ((#Λ : ℝ) * (D.deltaP p : ℝ) +
        ((D.ceilLogM p : ℝ) * D.f * D.x^60 +
          (if p < D.m then (D.ceilLogM p : ℝ) * D.f * (D.a / D.x₁) else 0))) := by
  calc
    _ ≤ ∑ _i ∈ range D.m, ((#Λ : ℝ) * (D.deltaP p : ℝ) +
        ((D.ceilLogM p : ℝ) * D.f * D.x^60 +
          (if p < D.m then (D.ceilLogM p : ℝ) * D.f * (D.a / D.x₁) else 0))) := by
      apply sum_le_sum
      intro i hi
      simpa [add_comm] using add_le_add_left (H.sum_lowColumns_reserve (mem_range.mp hi))
        ((#Λ : ℝ) * (D.deltaP p : ℝ))
    _ = _ := by simp [mul_add]

end Data
