import New.Endgame.ShortAndEnough

/-! Uncompiled replay of the exact last step of the original level and
short-column estimates, without replacing them by the common budget. -/
namespace SharpCrystalline
open Data Finset Module Parameters Real Stirling Submodule LevelPlaces.LevelForm Space NumberField
variable {P} (D : Data P)

noncomputable def splitLevelCost : ℝ :=
  max 0 (#D.tops * (D.m * (1 + log D.a / 2) + D.a *
    ((D.gProd * D.rootDisc / (2 * π)).log + 15 / 2 * D.logB)))

set_option maxHeartbeats 12000000 in
lemma heightPerRow_split_le :
    D.heightPerRow ≤ D.mainHeight - D.m * D.remainder + splitLevelCost D := by
  set w := (∑ τ, (D.nominalWeight τ).log) / D.f
  set G := (D.gProd * D.rootDisc / (2 * π)).log with hG
  have stirling : log D.a.factorial ≤ D.a * log D.a - D.a + (1 + log D.a / 2) := by
    have S := log_stirlingSeq'_antitone D.a.pred.zero_le
    simp [log_stirlingSeq_formula, log_div, log_mul, log_sqrt, (HasLogBound.pos D).ne',
      (D.nat_le_of_hasLogBound : 1 ≤ D.a)] at S
    bound
  have excess : D.jetSize D.a - D.mainAsk ≤ D.a * (w + G) + (1 + log D.a / 2) := by
    simp [jetSize, mainAsk, hG, bigOmega, log_div, log_mul, (HasLogBound.pos D).ne']
    bound
  have level : D.m * (w + G) - (G + 15 / 2 * D.logB) ≤
    log D.N := by grind [D.log_N_mem_window.1, logLevelTarget]
  calc D.heightPerRow = D.mainHeight - D.m * D.remainder + #_ *
      (D.m * (D.jetSize D.a - D.mainAsk) - D.a * log D.N) := by
        simp [heightPerRow, mainHeight, remainder]
        ring
    _ ≤ D.mainHeight - D.m * D.remainder + #D.tops * (D.m * (_ + (1 + log D.a / 2)) -
        D.a * (_ - (G + _))) := by bound
    _ = D.mainHeight - D.m * D.remainder + #D.tops * (D.m * (1 + log D.a / 2) + D.a * (G + 15 / 2 * D.logB)) := by ring
    _ ≤ _ := by
      unfold splitLevelCost
      exact add_le_add_right (le_max_right 0 _) _

-- Keep the rank and box-count majorant supplied in the original proof.
noncomputable def splitShortSize : ℝ :=
  4 ^ D.f * (shortBasisConst D.E (D.X 0) D.cycloConductor : ℝ) ^
    (6 * (Fintype.card (D.X 0) * D.f + D.f * D.a))

noncomputable def splitShortCost : ℝ := log (1 + splitShortSize D)

lemma splitShortCost_nonneg : 0 ≤ splitShortCost D := by
  unfold splitShortCost
  apply log_nonneg
  have hs : 0 ≤ splitShortSize D := by unfold splitShortSize; positivity
  linarith

set_option maxHeartbeats 12000000 in
lemma span_short_ramifiedColumns_split :
    span ℂ {φ : D.ramifiedColumns | IsShort (exp (splitShortCost D)) φ.1.1} = ⊤ :=
  comap_injective_of_surjective (D.ramifyingOp _).surjective_rangeRestrict (eq_top_mono
  (span_le.2 fun φ h ↦ subset_span (by simpa [card_piPlaces, mul_div_cancel₀] using!
  (D.ramifyingOp_finrank_comap_and_short univ ⊥).2 _ φ h))
  (span_isShort_eq_top D.classAut_columnLevel_eq_bot P.cycloConductor_mem_different
  (M := Fintype.card (D.X 0) * D.f + D.f * D.a)
  (by
    grw [boxes, sum_height_mul_kappa_le]
    change Fintype.card (D.X 0) * D.f + (∑ τ : InfinitePlace D.E, D.a) ≤
      Fintype.card (D.X 0) * D.f + D.f * D.a
    simp [Finset.sum_const, nsmul_eq_mul, Data.f, numInfPlaces]) (B := _ / 4 ^ D.f)
  (by
    rw [le_div_iff₀' (by positivity), splitShortCost, exp_log (by unfold splitShortSize; positivity)]
    unfold splitShortSize
    ring_nf <;> linarith)))

end SharpCrystalline
