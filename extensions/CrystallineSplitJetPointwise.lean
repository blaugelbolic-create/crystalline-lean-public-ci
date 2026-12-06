import New.Selmer.CrystallineSplitJetSummation

/-! Source-specific pointwise replay candidate. The finite cutoff is handled
by monotonicity of the nonnegative coupling term, not by an additional
tail hypothesis. No change to the original jet exponent or witness. -/

noncomputable section

open Nat Finset Parameters Real

namespace SharpCrystalline

lemma jet_active_scale (a x x₁ q w Δ : ℝ)
    (ha : 0 ≤ a) (hx : 0 < x) (hx₁ : 0 < x₁) (hq : 0 < q)
    (hw : a / x₁ ≤ w) (hΔ : Δ ≤ a / (x * x₁)) (h : w < a / q) :
    Δ ≤ a / (x * q) := by
  have hqx : q ≤ x₁ := by
    by_contra! hqx
    exact (not_lt_of_ge ((div_le_div_of_nonneg_left ha hx₁ hqx.le).trans hw)) h
  exact hΔ.trans (div_le_div_of_nonneg_left ha (mul_pos hx hq)
    (mul_le_mul_of_nonneg_left hqx hx.le))

/-- All top, mark, and collision cases in a single estimate. The target
may be a top, but its height-one contribution is absent if marked. -/
lemma jet_top_budget (T M T' M' R : Prop)
    [Decidable T] [Decidable M] [Decidable T'] [Decidable M'] [Decidable R]
    (a q w r v Δ E : ℝ)
    (ha : 0 ≤ a) (hq : 0 < q) (hw : 0 ≤ w) (hr : 0 ≤ r)
    (hv : 0 ≤ v) (hvw : v ≤ w) (hrw : r ≤ w + Δ)
    (hΔ : 0 ≤ Δ) (hE : 0 ≤ E)
    (hscale : w < a / q → Δ ≤ E) (hreserve : R → v ≤ a / q) :
    min ((if T ∧ ¬M then a else 0) / q) (r + if T' ∧ ¬M' then a else 0) +
      (if T then max (a / q - w) 0 else 0) +
      (if R ∧ T ∧ M then v else 0) ≤
      (if T then a else 0) / q +
      (if T ∧ ¬M ∧ T' ∧ ¬M' then a / q else 0) + E := by
  have haq : 0 ≤ a / q := div_nonneg ha hq.le
  have hcap : 0 ≤ r + (if T' ∧ ¬M' then a else 0) := by
    split_ifs <;> linarith
  by_cases ht : T
  · by_cases hm : M
    · have hmark : max (a / q - w) 0 + (if R then v else 0) ≤ a / q := by
        by_cases hR : R
        · have hb := hreserve hR
          have hh : max (a / q - w) 0 ≤ a / q - v := max_le (by linarith) (by linarith)
          simp only [if_pos hR]
          linarith
        · simp only [if_neg hR, add_zero]
          exact max_le (by linarith) haq
      simp [ht, hm, min_eq_left hcap] <;> linarith [hmark]
    · by_cases ht' : T' ∧ ¬M'
      · have hb := finite_coupling_collision_top a q a (r + a) w hq ha hw le_rfl
        simp [ht, hm, ht'] <;> ring_nf at hb ⊢ <;> linarith
      · have hb := finite_top_min_ask a q a r w Δ E hq le_rfl hrw hΔ hE hscale
        simpa [ht, hm, ht'] using hb
  · simp [ht, min_eq_left hcap, hE]

private lemma jet_posPart_max (y : ℝ) : y⁺ = max y 0 := by
  grind [posPart_eq_ite, max_def]

end SharpCrystalline

namespace Data

open SharpCrystalline

set_option maxHeartbeats 12000000 in
lemma refinedJetPointwise_positive {P} {D : Data P} {p j e : ℕ}
    [Fact p.Prime] (H : D.IsSmallNonsplit p) (hj : j < D.m)
    (ev : Finset D.Φ) (σ : D.Φ) (he : 0 < e) (hs : Odd e ∨ p = P.d) :
    D.refinedJetCouplingTerm p j ev σ e
      + (if σ ∈ D.tops then D.refinedJetAskTerm p D.a σ e else 0)
      + D.k * D.refinedJetAskTerm p (D.nominalWeight σ) σ e
      + D.refinedJetMarkTerm ev σ e
      ≤ D.refinedJetSourceTerm p j σ e
        + D.refinedJetCollisionTerm p ev σ e
        + D.refinedJetPenalty p (D.a / p / D.m) (3 * D.a / D.x + D.x^60) e := by
  classical
  let τ := D.placeOfInt (-p ^ e) * σ
  let Q : ℝ := (p : ℝ)^e
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hQ : 1 ≤ Q := by dsimp [Q]; exact one_le_pow₀ hp
  have hQp : 0 < Q := zero_lt_one.trans_le hQ
  have ha : (0 : ℝ) ≤ D.a := by positivity
  have hx : 0 < D.x := by positivity
  have hx₁ : 0 < D.x₁ := by positivity
  have hk : (0 : ℝ) ≤ D.k := by positivity
  have hw := D.nominalWeight_mem_Icc σ
  have hw' := D.nominalWeight_mem_Icc τ
  have hσ := D.lowColumns_lowBoxes_bounds hj σ
  have hτ := D.lowColumns_lowBoxes_bounds hj τ
  have hscale : D.x^60 ≤ D.a / (D.x * D.x₁) := D.le_of_hasLogBound
  have htopscale : D.nominalWeight τ < D.a / Q → D.x^60 ≤ D.a / (D.x * Q) :=
    jet_active_scale _ _ _ _ _ _ ha hx hx₁ hQp hw'.1 hscale
  have hwA : D.nominalWeight σ ≤ D.a := D.le_of_hasLogBound
  have hforcedscale : D.nominalWeight σ / Q > D.nominalWeight τ →
      D.x^60 ≤ D.a / (D.x * Q) := fun h =>
    htopscale (h.trans_le (div_le_div_of_nonneg_right hwA hQp.le))
  have hmark : e = 1 → D.a / D.x₁ ≤ D.a / Q := by
    intro h
    simpa [Q, h] using div_le_div_of_nonneg_left ha
      (show (0 : ℝ) < p from by positivity) H.1.le
  have htop := jet_top_budget (σ ∈ D.tops) (σ ∈ ev) (τ ∈ D.tops) (τ ∈ ev) (e = 1)
    D.a Q (D.nominalWeight τ) (D.lowColumns j τ) (D.a / D.x₁) (D.x^60)
    (D.a / (D.x * Q)) ha hQp (D.nominalWeight_nonneg τ) (by positivity)
    (by positivity) hw'.1 hτ.2.1 (by positivity) (by positivity) htopscale hmark
  have hother := finite_other_column_error (D.lowColumns j σ) (D.nominalWeight σ) Q
    (D.x^60) D.a D.x hσ.2.1 hw.2 hQp hx
  have hbox := finite_box_min_forced_ask (D.lowBoxes j σ) (D.lowBoxes j τ)
    (D.nominalWeight σ) (D.nominalWeight τ) D.k Q (D.x^60) D.a D.x
    hσ.2.2 hτ.2.2 hσ.1 hk hQ ha hx (by positivity) hforcedscale
  have hn : 1 < D.n (j + 1) := by grind [n]
  have hc : couplingCount p D.κ (D.n (j + 1)) ev σ τ e =
      min ((if σ ∈ D.tops ∧ σ ∉ ev then (D.a : ℝ) else 0) / Q)
        ((D.lowColumns j τ : ℝ) + if τ ∈ D.tops ∧ τ ∉ ev then (D.a : ℝ) else 0) +
      (D.lowColumns j σ : ℝ) / Q +
      min ((D.lowBoxes j σ : ℝ) / Q) (D.lowBoxes j τ) := by
    simp [couplingCount, ↓← lowColumns.eq_1, ↓← lowBoxes.eq_1, κ, add_div, ite_div,
      ite_and, Q, hn, and_comm, Nat.cast_add]
  have hnon : 0 ≤ couplingCount p D.κ (D.n (j + 1)) ev σ τ e := by
    rw [hc]
    positivity
  have hcut : D.refinedJetCouplingTerm p j ev σ e ≤
      couplingCount p D.κ (D.n (j + 1)) ev σ τ e := by
    by_cases h : e ≤ p.log (boxes D.κ (D.n (j + 1)))
    · simp [refinedJetCouplingTerm, h, hs, τ]
    · simpa [refinedJetCouplingTerm, h, hs, τ] using hnon
  apply le_trans (add_le_add (add_le_add (add_le_add hcut le_rfl) le_rfl) le_rfl)
  rw [hc]
  simp only [refinedJetAskTerm, refinedJetSourceTerm, refinedJetMarkTerm,
    refinedJetCollisionTerm, refinedJetPenalty, IsCollision, he, hs, true_and,
    if_true, Nat.ne_of_gt he, if_false, zero_add, mem_inter, mem_sdiff, κ,
    if_pos rfl, jet_posPart_max]
  have hh := add_le_add (add_le_add htop hother) hbox
  -- Expand the same local abbreviations on both sides; do not rely on fold.
  simp only [τ, Q, and_assoc, if_true, zero_add, Nat.cast_ite, Nat.cast_zero] at hh ⊢
  ring_nf at hh ⊢
  linarith [hh]

set_option maxHeartbeats 12000000 in
/-- Full pointwise estimate, including the original ramified exponent-zero
argument. The uncut positive-exponent proof handles even e beyond the
finite coupling cutoff without a tail lemma. -/
lemma refinedJetPointwiseBound_geometric {P} {D : Data P} {p j : ℕ}
    [q : Fact p.Prime] (H : D.IsSmallNonsplit p) (hj : j < D.m)
    (ev : Finset D.Φ) (σ : D.Φ) :
    D.refinedJetPointwiseBound p j ev σ (D.a / p / D.m) (3 * D.a / D.x + D.x^60) := by
  classical
  intro e
  by_cases he : 0 < e
  · by_cases hs : Odd e ∨ p = P.d
    · exact refinedJetPointwise_positive H hj ev σ he hs
    · have h1 : e ≠ 1 := by
        intro h
        exact hs (Or.inl (h ▸ odd_one))
      simp [refinedJetCouplingTerm, refinedJetAskTerm, refinedJetSourceTerm,
        refinedJetCollisionTerm, refinedJetMarkTerm, refinedJetPenalty, IsCollision, hs, he, h1,
        Nat.ne_of_gt he]
  · have hzero : e = 0 := by omega
    subst e
    by_cases h : p = P.d
    · obtain ⟨_, _, hs⟩ := q.1.two_le, D.hasLogUpper_of_le (D.n_mono hj),
        lowColumns_lowBoxes_bounds hj
      have h6 τ : (D.lowColumns j τ : ℝ) ≤ D.a / p / D.m := by
        apply (hs τ).2.1.trans
        rw [h]
        exact D.le_of_hasLogBound
      have hb (τ) (ht : τ ∉ D.thick) : (D.lowBoxes j τ : ℝ) ≤ D.a / p / D.m := by
        apply (hs τ).2.2.trans
        rw [h]
        simpa [nominalWeight, ht] using
          (D.le_of_hasLogBound : D.k * (D.a / D.x₁) + D.x^60 ≤ D.a / P.d / D.m)
      have hp0 : (0 : ℝ) < p := by exact_mod_cast q.1.pos
      have hd0 : (0 : ℝ) < P.d := by exact_mod_cast (h ▸ q.1.pos)
      have hu : 0 ≤ (D.a : ℝ) / p / D.m := by positivity
      have hn : 1 < D.n (j + 1) := by grind [n]
      have hnt : 2 ≤ D.n (j + 1) := hn
      -- Abstract the common real budget before simplification, as in the pinned
      -- original proof. In particular do not leave p in the bounds and d in the goal.
      generalize hv : ((D.a : ℝ) / p / D.m) = u at h6 hb hu ⊢
      have hm : (0 : ℝ) < D.m := by exact_mod_cast (show 0 < D.m by omega)
      simp [refinedJetCouplingTerm, refinedJetAskTerm, refinedJetSourceTerm,
        refinedJetCollisionTerm, refinedJetMarkTerm, refinedJetPenalty, IsCollision, h,
        couplingCount, ↓← lowColumns.eq_1, ↓← lowBoxes.eq_1, add_div, ite_div, ite_and, κ, hnt]
      grind +splitImp [tops, placeClass_of_thick, @ne_d_of_placeClass_eq _ D p 0 σ]
    · simp [refinedJetCouplingTerm, refinedJetAskTerm, refinedJetSourceTerm,
        refinedJetCollisionTerm, refinedJetMarkTerm, refinedJetPenalty, IsCollision, h]

end Data
