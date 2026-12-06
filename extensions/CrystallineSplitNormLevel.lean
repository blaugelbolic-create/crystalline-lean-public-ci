import New.Selmer.CrystallineSplitSynthesis
import New.Columns.LocalStatement

/-! Replay the compact source's actual norm proof, retaining its exact
diagram/gain cancellation, with the exact remaining signed cost instead of a uniform logarithmic
majorant. Source replay from successful diagnostic 47694572648.
Candidate until kernel checked. -/
open Polynomial Finset Gf Kernel Module Parameters Real Submodule
noncomputable def Data.normResidualRaw {P} (D : Data P) : ℝ :=
  let f : ℝ := Fintype.card D.Φ
  Real.exp (D.logX * 70) +
    (D.a : ℝ) * f * D.m * √D.b * (1 + (D.a : ℝ))⁻¹ * 2 +
    f * D.b * log D.N * 2 +
    f * (D.m : ℝ)^2 * √D.b * (D.h₂ : ℝ)^2 +
    f * (D.m : ℝ)^2 * D.b₁ +
    f * (D.m : ℝ)^2 * D.b₂ +
    D.b * D.m * 2 +
    D.m * Real.exp (D.logX * 30) * 2 -
    D.m * (∑ x : D.Φ, log (D.w 0 x).factorial) +
    D.m * (∑ x : D.Φ, log (P.bigOmega D.s * (D.gProd : ℝ)⁻¹) * D.w 0 x) +
    Real.exp (D.logX * 60) * 2

noncomputable def Data.normResidualCap {P} (D : Data P) : ℝ :=
  max 0 D.normResidualRaw

variable {P} {D : Data P} {Ψ}

set_option maxHeartbeats 12000000 in
lemma Data.weylNormSq_Bmu_le_residual (H : IsGoodDatum 1 Ψ) {σ : ℂ ≃+* ℂ} {φ B} (hB : ∀ g,
  weylNormSq (σ ∘ φ.1.1 g) ≤ exp B) h : weylNormSq (σ ∘ (D.Bμ .one Ψ φ).1 h) ≤
  exp (B + D.heightPerRow + 2 * ∑ p ∈ D.nonsplitPrimes, D.gain p * log p + D.normResidualCap) :=
  (D.weylNormSq_restrictToY_le σ ..).trans ((exists_chain_eq_sum H.joint_invariant (fun _ _
  y ↦ √(weylNormSq (σ ∘ y))) (by bound) (fun _ _ _ _ _ _ ↦ (P.norm_jet_le_of_isAdmissibleComb
  (.single _ ⟨⟩) ..).2 D.a.succPNat (isLiftWeight_kappa ..)) (by bound) _).elim fun f e ↦ by
  erw [← sq_sqrt (weylNormSq_nonneg (σ ∘ _)), ← e.2]
  grw [← le_branchExp, sqrt_weylNormSq_sum_le, sqrt_weylNormSq_sum_le]; simp
  grw [e.1 _ _ ‹_›, ← sum_mul, Fin.sum_const, nsmul_eq_mul, (id (H.size_le rfl σ) : Ψ.1.sum _ ≤ _),
    Nat.cast_prod, prod_range, prod_range,
    D.card_stdClasses_le_exp (principalLevel_le_columnLevel ..) (by simp [↓card_X, n])]
  simp [-sum_add_distrib, ← exp_sum, ← exp_half, ← exp_add,
    ← exp_nsmul, ↓card_X, ↓norm_map_star_piG_sq,
    ← inv_div (P.bigOmega _), -inv_div, ← sub_eq_add_neg, ← add_sub, ← jetSize.eq_1, n]
  grw [nonsplitPrimes, ← filter_filter, sum_filter_of_ne fun _ _ ↦
    mt fun h ↦ by simp [gain, forcedPart, localAsk, h],
    ← tsub_le_iff_left, sum_le_sum fun (j : Fin D.m) _ ↦ have := D.hasLogUpper_of_le j.2.le; by
    grewrite [jetSize_le_add _ (D.diagramWeight_le_by_index j.2 ..),
      D.diagramWeight_le_by_index j.2, show ite .. + _ ≤ 2 * D.a by grind [κ,
      (D.nat_le_of_hasLogBound : D.b₁ + D.b₂ + D.h₂ + D.h₂ ^ 2 ≤ D.a)], (?_ : _ - _ ≤ ↑D.m)]
    simp [← mul_sum, ↓apply_ite D.jetSize, jetSize, sum_ite, filter_ne', ← Nat.Ico_zero_eq_range]
    grw [(?_ : _ * _ + _ ≤ D.b), (?_ : D.k + _ ≤ √D.b)]
    repeat use D.le_of_hasLogBound]
  simp [heightPerRow, dirCost, jetSize, (D.le_of_hasLogBound : D.nominalWeight _ ≤ D.a), gain,
    forcedPart, κ, apply_ite, ← mul_sum, sum_mul, add_mul, mul_assoc, (filter ..).sum_comm,
    D.primeSum_eq_sum_localAsk .refl, -tsub_le_iff_right]; ring
  refine le_trans ?_ (le_max_right (0 : ℝ) D.normResidualRaw)
  unfold Data.normResidualRaw
  ring_nf <;> rfl)


namespace SharpCrystalline
theorem chainNorm_residual (D : Data P) :
    ChainNormAt D D.normResidualCap := by
  intro Ψ H σ φ B hB h
  exact D.weylNormSq_Bmu_le_residual H hB h
end SharpCrystalline

namespace SharpCrystalline

open Data Finset Real Parameters

noncomputable def refinedNormCap {P} (D : Data P) : ℝ :=
  min (200 * D.f * D.a * D.logB) D.normResidualCap

theorem chainNorm_refined {P} (D : Data P) : ChainNormAt D (refinedNormCap D) := by
  rcases le_total (200 * D.f * D.a * D.logB) D.normResidualCap with h | h
  · simpa only [refinedNormCap, min_eq_left h] using chainNorm_linear_candidate D
  · simpa only [refinedNormCap, min_eq_right h] using chainNorm_residual D

lemma refinedNormCap_nonneg {P} (D : Data P) : 0 ≤ refinedNormCap D := by
  have hlog : 0 ≤ D.logB := (HasLogBound.pos D).le
  unfold refinedNormCap Data.normResidualCap
  exact le_min (by positivity) (le_max_left _ _)

noncomputable def exactLevelResidual {P} (D : Data P) : ℝ :=
  max 0 (D.heightPerRow - D.mainHeight + D.m * D.remainder)

lemma exactLevelResidual_bound {P} (D : Data P) :
    D.heightPerRow ≤ D.mainHeight - D.m * D.remainder + exactLevelResidual D := by
  unfold exactLevelResidual
  linarith [le_max_right (0 : ℝ) (D.heightPerRow - D.mainHeight + D.m * D.remainder)]

lemma exactLevelResidual_le_old {P} (D : Data P) :
    exactLevelResidual D ≤ splitLevelCost D := by
  unfold exactLevelResidual
  apply max_le
  · unfold splitLevelCost
    exact le_max_left _ _
  · linarith [heightPerRow_split_le D]

lemma level_not_nonsplit {P} (D : Data P) : D.N ∉ D.nonsplitPrimes := by
  intro hn
  have h : D.IsSmallNonsplit D.N := by
    simpa [Data.nonsplitPrimes, Nat.lt_ceil, D.N_prime] using hn
  exact (not_lt_of_ge (D.le_of_hasLogBound : D.x₁ ≤ D.N)) h.1

noncomputable def tightLevelGauge {P} (D : Data P) (i : Bool) (p : ℕ) : ℝ :=
  if p = D.N then 3 * D.m * D.f * D.b + 1 else synthesisGauge D i p

lemma tightLevelGauge_le {P} (D : Data P) (i : Bool) (p : ℕ) :
    tightLevelGauge D i p ≤ synthesisGauge D i p := by
  by_cases hp : p = D.N
  · subst p
    have hn := level_not_nonsplit D
    have h : 1 ≤ D.m * D.f * D.b := D.le_of_hasLogBound
    cases i <;>
      simp [tightLevelGauge, synthesisGauge, depthGaugeEnvelope,
        Data.splitGeometricGaugeLoss, Data.allowedLoss, hn] <;> linarith
  · simp [tightLevelGauge, hp]

lemma tightLevelGauge_zero {P} (D : Data P) (i : Bool) (p : ℕ)
    (hp : p ∉ D.nonsplitPrimes ∪ {D.N}) : tightLevelGauge D i p = 0 := by
  have hn : p ≠ D.N := by grind
  simp [tightLevelGauge, hn, synthesisGauge_zero D i p hp]

lemma tightLevelGauge_nonneg {P} (D : Data P) (i : Bool) (p : ℕ) :
    0 ≤ tightLevelGauge D i p := by
  by_cases hp : p = D.N
  · simp only [tightLevelGauge, hp, if_true]
    positivity
  · simpa [tightLevelGauge, hp] using synthesisGauge_nonneg D i p

set_option maxHeartbeats 12000000 in
theorem tightLevel_provider {P} (D : Data P) (i : Bool) :
    JointLocalProvider D (tightLevelGauge D i) (synthesisIndex D i) where
  index_zero_off_support := (synthesis_provider D i).index_zero_off_support
  witness := by
    intro p hp hpad β hc
    by_cases hN : p = D.N
    · subst p
      have hn := level_not_nonsplit D
      simp only [tightLevelGauge, if_pos rfl, hn, if_false] at hc
      obtain ⟨e, he, heI⟩ := D.exists_indexDvd_fourierOp_pow_depth
      have hk : (0 : ℝ) < D.k := by exact_mod_cast D.k_pos
      have heR : (D.k : ℝ) * e ≤
          ((D.ϱ : ℝ) + 1 + 1) * D.f * D.a * finrank ℂ D.Column := by exact_mod_cast he
      have heB : (e : ℝ) ≤
          (((D.ϱ : ℝ) + 1 + 1) * D.f * D.a / D.k) * finrank ℂ D.Column := by
        rw [div_mul_eq_mul_div]
        apply (le_div_iff₀ hk).2
        nlinarith [heR]
      have k {ϑ Ψ φ} {c : ℝ} (h : GaugeLe 1 (D.N ^ c) (D.Bμ ϑ Ψ φ))
          (e : c ≤ -β) :
          (D.N : ℂ) ^ (-β) • Bμ ϑ Ψ φ ∈ integralFormsAt ⊤ 1 := ⟨⟨⟩, fun g ↦ by
        erw [weylGauge_smul]; grw [h g, e] <;> simp [norm_p_eq_inv, rpow_neg, NeZero.one_le, NeZero.ne]⟩
      refine ⟨e, ?_, _, heI.comap _ le_rfl (fun _ _ ↦ mem_comap.2), fun _ _ G _ _ c r ↦
        k (D.gaugeLe_Bmu_at_N _ G r c) (by linarith)⟩
      cases i <;> simpa [synthesisIndex, Data.splitExactIndexLoss, Data.splitDepthIndexLoss] using heB
    · exact (synthesis_provider D i).witness (by simpa [tightLevelGauge, hN] using hc)

noncomputable def refinedPairCap {P} (D : Data P) : ℝ :=
  ∑ p ∈ D.nonsplitPrimes ∪ {D.N},
    min (envelopeLocal D (tightLevelGauge D false) (synthesisIndex D false) p)
        (envelopeLocal D (tightLevelGauge D true) (synthesisIndex D true) p)

lemma refinedPairCap_le_old {P} (D : Data P) :
    refinedPairCap D ≤ synthesisPairCap D := by
  classical
  unfold refinedPairCap synthesisPairCap
  apply sum_le_sum
  intro p hp
  apply min_le_min
  all_goals
    unfold envelopeLocal
    gcongr
    exact tightLevelGauge_le D _ p

noncomputable def refinedGlobalCost {P} (D : Data P) (E : Finset ℕ) : ℝ :=
  linkedTheoremCCost D
    (factRowCap D - E.sum (fun p ↦ 4*(D.f:ℝ)*
      ((_root_.loss D p:ℝ)-(certifiedLoss D p:ℝ))*log (p:ℝ)))
    (D.comparisonGlueBudget + D.comparisonLineBudget) +
  refinedNormCap D + splitShortCost D + exactLevelResidual D +
  5*D.x^99 + refinedPairCap D

lemma refinedGlobalCost_le_old {P} (D : Data P) (E : Finset ℕ) :
    refinedGlobalCost D E ≤ synthesisGlobalCost D E := by
  unfold refinedGlobalCost synthesisGlobalCost
  have hnorm := min_le_left (200 * D.f * D.a * D.logB) D.normResidualCap
  have hlevel := exactLevelResidual_le_old D
  have hpair := refinedPairCap_le_old D
  unfold refinedNormCap
  linarith only [hnorm, hlevel, hpair]

set_option maxHeartbeats 12000000 in
theorem refined_global_star {P} (D : Data P) (E : Finset ℕ)
    (hE : ∀ p ∈ E, p.Prime) :
    D.m * D.remainder ≤ refinedGlobalCost D E := by
  exact provider_explicit_star_envelope D E hE (tightLevelGauge D) (synthesisIndex D)
    (tightLevel_provider D) (tightLevelGauge_zero D) (tightLevelGauge_nonneg D)
    (synthesisIndex_nonneg D) (refinedNormCap_nonneg D) (chainNorm_refined D)
    (fun j ↦ comparison_factors j) (span_short_ramifiedColumns_split D)
    (exactLevelResidual_bound D) (splitShortCost_nonneg D)
    (by unfold exactLevelResidual; exact le_max_left _ _)

end SharpCrystalline
