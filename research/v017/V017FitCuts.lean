import New.Selmer.FitTwistsExist

/-! A source-level strengthening of the original existence argument:
retain the row witnesses long enough to apply DenominatorLe to actual
label cuts. The same choice of twists certifies the old and new endpoints.
Pinned source: 72fead102f663d5c7a407964a13dc0cf9d977207,
New/Selmer/FitTwistsExist.lean. -/
open Submodule Data Polynomial Multiset Finset Real LinearMap Module

namespace V017

/-- Q is any linear map acting as identity or zero on each good label
space. No assertion is made for arbitrary cuts of an isotypic component. -/
def CutDenominatorSupply {P} (D : Data P) (θ : PrimePadicIso → D.MFoldTwist) : Prop :=
  (∀ T : Finset ℕ, (∀ l ∈ T, l.Prime) →
    ∑ l ∈ T, rowBudget D l * Real.log l ≤ D.B₀) ∧
  ∀ (j : D.LiftIndex) (κ : PrimePadicIso),
    let ϑ := (θ κ).powTwist j
    let O := D.auxPair ϑ j
    ∀ (Q : O.FormV →ₗ[ℂ] O.FormV),
      (∀ c ∈ D.goodTupleFamilies, ∀ z ∈ (O.groupAlgAction (tupleIdem _ c)).range,
        Q z = z ∨ Q z = 0) →
      DenominatorLe κ.2 O D.e₀ ((D.goodLift ϑ j).range.map Q)
        (rowBudget D κ.1 * Real.log κ.1)

/-- Retain the auxiliary-place condition of the SAME twist family, needed
for the label lattice clearing map. -/
def CutAuxiliarySupply {P} (D : Data P) (θ : PrimePadicIso → D.MFoldTwist) : Prop :=
  ∀ (j : D.LiftIndex) (κ : PrimePadicIso),
    IsAuxiliary (@badPlaces _ D κ.1 ⟨⟩) ((θ κ).powTwist j).Q

set_option maxHeartbeats 16000000 in
/-- The original choice of row and twist witnesses works simultaneously
for the full space and every binary label cut, at every embedding. -/
lemma exists_isFitFamily_with_cut_auxiliary {P} (D : Data P) :
    ∃ θ, D.IsFitFamily θ ∧ CutDenominatorSupply D θ ∧ CutAuxiliarySupply D θ := by
  choose R' F' using fun {ℓ} {_ : ThePrime ℓ} {ι : PadicIso ℓ} (p : {p : D.Pair × D.LiftIndex //
    p.1.IsRankOne p.2}) ↦ exists_row_for_all_twists ι (isApt_rank_one 1 p.2) 1 (fun _ ↦ {0}) 1 (by
    have := (@isFiniteTypeAt_char ℓ _ _ D.E _ _ · 1 Unit _ _ continuous_one (by simp))
    simp_rw [← C_1]
    use! continuous_one <;> simp_all [IsTraceNondeg, Matrix.trace, ← Matrix.ext_iff, IsLabelledAt,
      ↓aroots_X_sub_C, isGoodAt_iff]) (by simp) (by use ?_, ?_, ⟨p.1.2, ?_⟩ <;> simp [← cons_zero,
         countP_cons] <;> grind [Pair.IsRankOne,
    Int.units_natAbs, !(D.nat_lt_of_hasLogBound : 2 * D.h₂ ^ 2 + D.t < D.w _ _)])
  choose R F using fun {ℓ} {_ : ThePrime ℓ} {ι} (a : _ × (D.finite_eigenPart _
    (D.goodForms _)).toFinset) ↦ exists_hasRow_auxPair ι ((Set.Finite.mem_toFinset _).1 a.2.2) a.1
  choose τ H using fun κ : PrimePadicIso ↦ @exists_mFoldTwist_selmerLengthLe _ D κ.1 ⟨⟩ ⟨κ.2⟩ _ _
    (·.getRight?.map 0 |> @RowBlockIndex _ 1) _
    (Sum.rec _ _) (Sum.rec (⟨_, F · |>.1⟩) (⟨_, F' · |>.1⟩)) ⌊D.r * rowBudget D κ.1⌋₊.succ
  choose s s' using fun T (hT : ∀ l ∈ T, Nat.Prime l) ↦ show ∑ l ∈ T, rowBudget D l * log l ≤ D.B₀ ∧
      ∑ l ∈ T, 9 * crudeUnit l D * log l ≤ D.x ^ 999 by -- the budgets, summed over the primes
    clear * - hT
    have L {a} : ∑ l ∈ T, padicValNat l a * log l ≤ log⁺ a := by grw [log_of_nat_eq_posLog,
      log_nat_eq_sum_factorization, Finsupp.sum_of_support_subset _ subset_union_right,
      ← T.subset_union_left] <;> simp_all [Nat.factorization_def]
    push_cast [rowBudget, _root_.loss, lambdaLoss, crudeUnit, add_mul, @mul_assoc ℝ,
      sum_add_distrib, ← mul_sum]
    grw [L, sum_le_sum fun _ _ ↦ by grw [mul_comm, log_le_self (by simp)], sum_le_hasSum _ (by simp)
      (hasSum_coe_mul_geometric_of_norm_lt_one (by bound)), L, (exists_length_shaOdd_le
      ..).choose_spec.2.1, classNumber_le, L, L, prod_le_prod' (by simp; tauto), prod_const,
      Nat.card_Ioc, tsub_tsub_le_tsub_add, add_tsub_cancel_left]
    push_cast [↓log_of_nat_eq_posLog, sub_half, Nat.cast_natAbs, abs_discr_eq_rootDiscr_pow,
      finrank_eq_two_mul_card_infinitePlace]
    any_goals exact neg_one_lt_zero.le.trans (Nat.cast_nonneg _)
    exacts [⟨add_halves D.B₀ ▸ add_le_add D.le_of_hasLogBound D.le_of_hasLogBound,
      D.le_of_hasLogBound⟩, D.nat_le_of_hasLogBound, D.algebraMap_mem_cycloField]

  refine ⟨τ, ?_, ?_, ?_⟩
  ·
    exact ⟨fun κ ↦ (@coprime_q_of_isAuxiliary _ _ _ ⟨⟩ _ (H κ ⟨1, .refl,
      D.nat_le_of_hasLogBound⟩).1.1).1, fun j ↦ ⟨_, s, fun κ ↦
      have := ThePrime.mk; ⟨denominatorLe_rowBudget _ _ (H ..).1 (D.range_goodLift_le fun q y a c k
        m ↦ dite (y = 0) (by simp [·]) (subset_span ⟨⟨⟨y, a.1⟩, rfl⟩,
        ⟨c, m, isApt_auxPair D _ j k, D.range_tupleIdem_le k⟩, _, D.lifts_auxLift _ a.2, _, _,
        F ⟨j, q, by simpa using mt (D.goodForms_inf_eigenPart_eq_bot (D.hasRigidLabels_spaceW j)
        (D.hasRigidLabels_spaceW ⟨_, D.nat_le_of_hasLogBound, .refl⟩) · |>.le a) ·⟩, by simp [auxPair,
        liftChar, twist_one_spec], (H ..).2.1 (.inl _)⟩)), fun p h ↦ denominatorLe_rowBudget _ _
        (H ..).1 (span_mono (forall_eq.2 ⟨by simp, ⟨_, trivialLift_mem_range_tupleProj_rank_one _ h,
        isApt_rank_one _ h, le_rfl⟩, _, LValueData.auxPair_lifts_trivialLift _, _, _, F' ⟨(p, j),
        h⟩, by simp [twist_one_spec], (H ..).2.1 (.inr _)⟩))⟩⟩, (.of_le s' fun _ ↦ H _ · |>.2.2 · · ·)⟩
  · refine ⟨s, ?_⟩
    intro j κ
    dsimp only
    intro Q hQ
    letI : ThePrime κ.1 := ⟨⟩
    letI : PadicIso κ.1 := ⟨κ.2⟩
    let ϑ := (τ κ).powTwist j
    let O := D.auxPair ϑ j
    let Z := (D.goodLift ϑ j).range.map Q
    have hq : IsAuxTwist (badPlaces D κ.1) ϑ.Q ϑ.invAvatar (crudeUnit κ.1 D) :=
      (H κ j).1
    change DenominatorLe κ.2 O D.e₀ Z (rowBudget D κ.1 * Real.log κ.1)
    refine @denominatorLe_rowBudget _ D κ.1 ⟨⟩ ⟨κ.2⟩ ϑ hq _ _ _ _ O D.e₀ Z ?_
    apply Submodule.map_le_iff_le_comap.2
    apply D.range_goodLift_le
    intro q y a c k m
    rw [Submodule.mem_comap]
    by_cases hy : y = 0
    · simp [hy]
    rcases hQ c k _ m with hfix | hzero
    · rw [hfix]
      apply subset_span
      exact ⟨⟨_, ⟨⟨y, a.1⟩, rfl⟩, hfix⟩,
        ⟨c, m, isApt_auxPair D _ j k, D.range_tupleIdem_le k⟩, _, D.lifts_auxLift _ a.2, _, _,
        F ⟨j, q, by simpa using mt (D.goodForms_inf_eigenPart_eq_bot (D.hasRigidLabels_spaceW j)
        (D.hasRigidLabels_spaceW ⟨_, D.nat_le_of_hasLogBound, .refl⟩) · |>.le a) hy⟩,
        by simp [O, auxPair, liftChar, twist_one_spec], (H κ j).2.1 (.inl _)⟩
    · rw [hzero]
      exact zero_mem _
  · intro j κ
    exact (H κ j).1.1

/-- Preserve the previously verified interface verbatim. -/
lemma exists_isFitFamily_with_cut_denominators {P} (D : Data P) :
    ∃ θ, D.IsFitFamily θ ∧ CutDenominatorSupply D θ := by
  obtain ⟨θ,hf,hd,ha⟩ := exists_isFitFamily_with_cut_auxiliary D
  exact ⟨θ,hf,hd⟩

end V017

#print axioms V017.CutDenominatorSupply
#print axioms V017.exists_isFitFamily_with_cut_denominators

#print axioms V017.CutAuxiliarySupply
#print axioms V017.exists_isFitFamily_with_cut_auxiliary
