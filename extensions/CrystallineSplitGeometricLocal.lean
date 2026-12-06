import New.Selmer.CrystallineSplitJetBridge
import New.Selmer.CrystallineSplitMarkReserve
import New.Selmer.CrystallineSplitDepthLocal

/-! Finite geometric gauge budgets on the exact marked operator and
empty-mark lattice branches. The level, Fourier and off-support branches
are left to the common-witness adapter. No asymptotic estimate is asserted. -/

noncomputable section

open Classical Polynomial Finset Gf Kernel Module Parameters Real Submodule

namespace Data

noncomputable def splitGeometricJetSum {P} (D : Data P) (p : ℕ) : ℝ :=
  ∑ j ∈ range D.m, D.geometricJetError p j

noncomputable def splitGeometricMarkReserve {P} (D : Data P) (p : ℕ) : ℝ :=
  (D.ceilLogM p : ℝ) * D.f * D.x^60 +
    (if p < D.m then (D.ceilLogM p : ℝ) * D.f * (D.a / D.x₁) else 0)

noncomputable def splitGeometricMarkedCost {P} (D : Data P) (p : ℕ) : ℝ :=
  D.splitGeometricJetSum p + D.m *
    ((D.f : ℝ) * D.deltaP p + D.splitGeometricMarkReserve p)

noncomputable def splitGeometricEmptyCost {P} (D : Data P) (p : ℕ) : ℝ :=
  D.splitGeometricJetSum p + D.m * D.collisionSum p ∅

variable {P} {D : Data P} {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]

lemma splitGeometricMarkReserve_nonneg : 0 ≤ D.splitGeometricMarkReserve p := by
  unfold splitGeometricMarkReserve
  split_ifs <;> positivity

lemma splitGeometric_collision_nonneg (ev : Finset D.Φ) :
    0 ≤ D.collisionSum p ev := by
  unfold collisionSum
  positivity

lemma splitGeometric_marked_exponent {Λ : Finset (FinPlace D.E)}
    (hΛ : D.IsFullMark Λ) (hs : D.IsServed p) :
    (∑ j ∈ range D.m, ((#Λ : ℝ) * D.deltaP p + D.liftLoss Λ j)) ≤
      D.splitGeometricMarkedCost p - D.gain p := by
  classical
  have hm : (0 : ℝ) < D.m := by exact_mod_cast (show 0 < D.m by have hm : 1 ≤ D.m := D.nat_le_of_hasLogBound; omega)
  have hc : chiK P.d p = -1 := hs.1
  have hcol : D.collisionSum p (D.evenPlaces Λ) = 0 :=
    hΛ.collisionSum_evenPlaces_eq_zero
  have hjet (j : ℕ) (hj : j ∈ range D.m) :
      D.gain p / D.m + (#(D.tops ∩ D.evenPlaces Λ) : ℝ) *
        (D.a / D.x₁) - D.geometricJetError p j ≤
          D.jetExponent p j (D.evenPlaces Λ) := by
    have h := le_jetExponent_geometric (D := D) (mem_range.mp hj) hΛ.nonsplit
      (D.evenPlaces Λ)
    simpa [hc, hcol] using h
  have hsum : (∑ j ∈ range D.m, (D.gain p / D.m +
      (#(D.tops ∩ D.evenPlaces Λ) : ℝ) * (D.a / D.x₁) -
      D.geometricJetError p j)) ≤
      ∑ j ∈ range D.m, D.jetExponent p j (D.evenPlaces Λ) :=
    sum_le_sum hjet
  have hgain : (D.m : ℝ) * (D.gain p / D.m) = D.gain p := by
    field_simp
  have hsum' : D.gain p + D.m * ((#(D.tops ∩ D.evenPlaces Λ) : ℝ) *
      (D.a / D.x₁)) - D.splitGeometricJetSum p ≤
      ∑ j ∈ range D.m, D.jetExponent p j (D.evenPlaces Λ) := by
    simpa [sum_add_distrib, sum_sub_distrib, hgain, splitGeometricJetSum,
      nsmul_eq_mul] using hsum
  have hreserve := hΛ.1.sum_lowColumns_reserve_with_transfer
  have hcard : (#Λ : ℝ) ≤ D.f := by exact_mod_cast hΛ.1.card_le
  have htransfer := mul_le_mul_of_nonneg_right hcard
    (show (0 : ℝ) ≤ D.deltaP p by positivity)
  have htransfer' := mul_le_mul_of_nonneg_left htransfer
    (show (0 : ℝ) ≤ D.m by positivity)
  unfold splitGeometricMarkedCost
  unfold splitGeometricMarkReserve at *
  simp only [liftLoss, sum_add_distrib, sum_sub_distrib, sum_const,
    card_range, nsmul_eq_mul, ← mul_sum] at hreserve ⊢
  -- The source liftLoss sums natural lowColumns before coercion, whereas
  -- the reserve sums their real casts. Normalize the exact same sum.
  simp only [Nat.cast_sum] at ⊢
  ring_nf at hreserve htransfer' hsum' ⊢
  linarith only [hsum', hreserve, htransfer']

lemma splitGeometric_empty_exponent (H : D.IsSmallNonsplit p) :
    (∑ j ∈ range D.m, ((#(∅ : Finset (FinPlace D.E)) : ℝ) * D.deltaP p +
      D.liftLoss (∅ : Finset (FinPlace D.E)) j)) ≤
      D.splitGeometricEmptyCost p - D.gain p := by
  classical
  have hm : (0 : ℝ) < D.m := by exact_mod_cast (show 0 < D.m by have hm : 1 ≤ D.m := D.nat_le_of_hasLogBound; omega)
  have hw : (1 - (chiK P.d p : ℝ)) / 2 ≤ 1 := by
    obtain ⟨_, h⟩ | ⟨_, h | h⟩ := chiK_cases P.d p <;> norm_num [h]
  have hcol := mul_le_mul_of_nonneg_right hw
    (splitGeometric_collision_nonneg (D := D) (p := p) ∅)
  have hjet (j : ℕ) (hj : j ∈ range D.m) :
      D.gain p / D.m - D.collisionSum p ∅ - D.geometricJetError p j ≤
        D.jetExponent p j ∅ := by
    have h := le_jetExponent_geometric (D := D) (mem_range.mp hj) H ∅
    simp at h
    linarith only [h, hcol]
  have hsum : (∑ j ∈ range D.m, (D.gain p / D.m -
      D.collisionSum p ∅ - D.geometricJetError p j)) ≤
      ∑ j ∈ range D.m, D.jetExponent p j ∅ := sum_le_sum hjet
  have hgain : (D.m : ℝ) * (D.gain p / D.m) = D.gain p := by
    field_simp
  have hsum' : D.gain p - D.m * D.collisionSum p ∅ -
      D.splitGeometricJetSum p ≤ ∑ j ∈ range D.m, D.jetExponent p j ∅ := by
    simpa [sum_sub_distrib, hgain, splitGeometricJetSum, nsmul_eq_mul] using hsum
  simp [splitGeometricEmptyCost, liftLoss, evenPlaces, sum_neg_distrib] <;>
    linarith only [hsum']

end Data
