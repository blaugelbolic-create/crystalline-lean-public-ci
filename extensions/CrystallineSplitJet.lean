import New.Columns.JetExponentBound

/-!
Finite pointwise lemmas for replaying `Data.le_jetExponent` at the pinned
upstream commit 72fead102f663d5c7a407964a13dc0cf9d977207.

The scalar bounds below keep the `p^(-e)` factor on source-side errors. They
are intended for the same `hasSum_le` comparison and the same marked witness
as `JetExponentBound.le_jetExponent`; they do not replace that theorem or
change its local witness.

Pinned source locations: `LiveSum.lean:19-28` (asks and gain),
`LiveSum.lean:67-73` (`couplingCount`), `JetExponentBound.lean:115-118`
(finite jet support), `JetExponentBound.lean:153-163` (column/box bounds),
`JetExponentBound.lean:165-204` (original `hasSum_le` proof and e=0 case),
`JetExponentBound.lean:206-221` (marked reserve), and
`AdmissibleData.lean:36-55,100-143` (`Data.scale`, `a`, and nominal weights).

For the source `r` term in `couplingCount`, unfolding its definition gives
exactly `lowColumns`. Thus `lowColumns_lowBoxes_bounds` supplies
`r ≤ nominalWeight + x^60`, and no unsupported assumption
`r ≤ lowBoxes / k` is needed. The remaining assembly into a refined
`le_jetExponent` theorem is recorded at the end with its precise obligations.
-/

noncomputable section

open Finset Real

namespace Data

/-- This is exactly the `r σ` appearing in `couplingCount`; its summand is
the defining summand of `lowColumns`, so no division by `k` or support
estimate for `κ` is needed. -/
lemma couplingOtherColumns_eq_lowColumns {P} (D : Data P) (j : ℕ) (σ : D.Φ) :
    (∑ h ∈ Finset.range (D.n (j + 1)), ite (h = 1) 0 (D.κ σ h)) =
      D.lowColumns j σ := rfl

/-- The source estimate actually used for the `r σ` term. -/
lemma couplingOtherColumns_le_nominal_add_delta {P} (D : Data P) (j : ℕ)
    (hj : j < D.m) (σ : D.Φ) :
    (∑ h ∈ Finset.range (D.n (j + 1)), ite (h = 1) 0 (D.κ σ h)) ≤
      D.nominalWeight σ + D.x ^ 60 := by
  rw [couplingOtherColumns_eq_lowColumns]
  exact (D.lowColumns_lowBoxes_bounds hj σ).2.1

/-- The positive finite-jet error has the same supported geometric summability
as `localAsk`; multiplying by `(1 - chiK p) / 2` cancels the reciprocal
coefficient in this pinned identity. -/
lemma supportedJetError_hasSum {P} {D : Data P} {p : ℕ} [Fact p.Prime]
    (H : D.IsSmallNonsplit p) (c : ℝ) :
    HasSum (fun e ↦ ite (0 < e ∧ (Odd e ∨ p = P.d)) (c / p ^ e) 0)
      (2 / (1 - chiK P.d p) * c *
        (1 / (p - 1) - nonsplitWeight P.d p)) :=
  hasSum_live_inv_pow H.2 c

/-- The pointwise correction used in the refined `hasSum_le` comparison:
the original `4*u` reserve occurs only at ramified exponent zero, and the
positive-exponent correction retains its supported geometric decay. -/
def refinedJetPenalty {P} (D : Data P) (p : ℕ) (u c : ℝ) (e : ℕ) : ℝ :=
  (if e = 0 then if p = P.d then 4 * u else 0 else 0) +
    ite (0 < e ∧ (Odd e ∨ p = P.d)) (c / p ^ e) 0

/-- Exact sum of the e=0 ramified reserve and the supported geometric
positive-exponent error. -/
lemma refinedJetPenalty_hasSum {P} {D : Data P} {p : ℕ} [Fact p.Prime]
    (H : D.IsSmallNonsplit p) (u c : ℝ) :
    HasSum (fun e ↦ D.refinedJetPenalty p u c e)
      ((if p = P.d then 4 * u else 0) +
        2 / (1 - chiK P.d p) * c *
          (1 / (p - 1) - nonsplitWeight P.d p)) := by
  have hzero : HasSum
      (fun e : ℕ ↦ ite (e = 0) (if p = P.d then 4 * u else 0) 0)
      (if p = P.d then 4 * u else 0) :=
    hasSum_ite_eq 0 (if p = P.d then 4 * u else 0)
  have hpositive := D.supportedJetError_hasSum H c
  simpa [refinedJetPenalty, add_comm, add_left_comm, add_assoc] using
    hzero.add hpositive

/-- The exact one-place sequences in the sharpened source comparison. These
definitions mirror the finite support and summands in `jetExponent`, `localAsk`,
and `collisionSum`; the pointwise bound below is the remaining proof input. -/
def refinedJetCouplingTerm {P} (D : Data P) (p j : ℕ)
    (ev : Finset D.Φ) (σ : D.Φ) (e : ℕ) : ℝ :=
  ite (e ≤ p.log (boxes D.κ (D.n (j + 1))))
    (ite (Odd e ∨ p = P.d)
      (couplingCount p D.κ (D.n (j + 1)) ev σ (D.placeOfInt (-p ^ e) * σ) e) 0)
    0

def refinedJetAskTerm {P} (D : Data P) (p : ℕ) (y : ℝ)
    (σ : D.Φ) (e : ℕ) : ℝ :=
  ite (0 < e ∧ (Odd e ∨ p = P.d))
    (y / p ^ e - D.nominalWeight (D.placeOfInt (-p ^ e) * σ))⁺ 0

def refinedJetSourceTerm {P} (D : Data P) (p j : ℕ)
    (σ : D.Φ) (e : ℕ) : ℝ :=
  ite (0 < e ∧ (Odd e ∨ p = P.d))
    ((D.κ σ 1 + D.lowBoxes j σ) / p ^ e) 0

def refinedJetCollisionTerm {P} (D : Data P) (p : ℕ)
    (ev : Finset D.Φ) (σ : D.Φ) (e : ℕ) : ℝ :=
  ite (D.IsCollision p ev σ e) (D.a / p ^ e) 0

def refinedJetMarkTerm {P} (D : Data P) (ev : Finset D.Φ)
    (σ : D.Φ) (e : ℕ) : ℝ :=
  ite (e = 1 ∧ σ ∈ D.tops ∩ ev) (D.a / D.x₁) 0

/-- The precise per-place, per-exponent inequality that must replace the old
uniform `4*u` goal inside `hasSum_le`. It uses the actual finite jet cutoff,
the exact local-ask summands, the collision indicator, and the marked reserve.
For e=0 it asks only for the ramified `4*u` estimate; for e>0 it has the
geometrically weighted error from `refinedJetPenalty`. -/
def refinedJetPointwiseBound {P} (D : Data P) (p j : ℕ)
    (ev : Finset D.Φ) (σ : D.Φ) (u c : ℝ) : Prop :=
  ∀ e,
    D.refinedJetCouplingTerm p j ev σ e
      + (if σ ∈ D.tops then D.refinedJetAskTerm p D.a σ e else 0)
      + D.k * D.refinedJetAskTerm p (D.nominalWeight σ) σ e
      + D.refinedJetMarkTerm ev σ e
      ≤ D.refinedJetSourceTerm p j σ e
        + D.refinedJetCollisionTerm p ev σ e
        + D.refinedJetPenalty p u c e

/-- A source-level `hasSum_le` splice for the actual finite jet and ask
sequences. No weakening is hidden here: callers must supply the exact
per-exponent estimate `refinedJetPointwiseBound`. -/
lemma refinedJet_hasSum_le_of_pointwise {P} {D : Data P} {p j : ℕ}
    [Fact p.Prime] (H : D.IsSmallNonsplit p)
    (ev : Finset D.Φ) (σ : D.Φ) (u c : ℝ)
    (hpoint : D.refinedJetPointwiseBound p j ev σ u c) :
    (∑ e ∈ Finset.Iic (p.log (boxes D.κ (D.n (j + 1)))),
        ite (Odd e ∨ p = P.d)
          (couplingCount p D.κ (D.n (j + 1)) ev σ
            (D.placeOfInt (-p ^ e) * σ) e) 0)
      + (if σ ∈ D.tops then
          ∑' e, D.refinedJetAskTerm p D.a σ e else 0)
      + D.k * (∑' e, D.refinedJetAskTerm p (D.nominalWeight σ) σ e)
      + (if σ ∈ D.tops ∩ ev then D.a / D.x₁ else 0)
      ≤ 2 / (1 - chiK P.d p) *
          (D.κ σ 1 + D.lowBoxes j σ) *
          (1 / (p - 1) - nonsplitWeight P.d p)
        + (∑' e, D.refinedJetCollisionTerm p ev σ e)
        + ((if p = P.d then 4 * u else 0)
          + 2 / (1 - chiK P.d p) * c *
            (1 / (p - 1) - nonsplitWeight P.d p)) := by
  let E := p.log (boxes D.κ (D.n (j + 1)))
  have hjet : HasSum (D.refinedJetCouplingTerm p j ev σ)
      (∑ e ∈ Finset.Iic E, ite (Odd e ∨ p = P.d)
        (couplingCount p D.κ (D.n (j + 1)) ev σ
          (D.placeOfInt (-p ^ e) * σ) e) 0) := by
    change HasSum
      (fun e ↦ ite (e ≤ E)
        (ite (Odd e ∨ p = P.d)
          (couplingCount p D.κ (D.n (j + 1)) ev σ
            (D.placeOfInt (-p ^ e) * σ) e) 0) 0) _
    simpa [Finset.mem_Iic] using
      (hasSum_sum (s := Finset.Iic E) fun e _ ↦
        hasSum_ite_eq e (ite (Odd e ∨ p = P.d)
          (couplingCount p D.κ (D.n (j + 1)) ev σ
            (D.placeOfInt (-p ^ e) * σ) e) 0))
  have htop : HasSum
      (fun e ↦ if σ ∈ D.tops then D.refinedJetAskTerm p D.a σ e else 0)
      (if σ ∈ D.tops then ∑' e, D.refinedJetAskTerm p D.a σ e else 0) := by
    by_cases hσ : σ ∈ D.tops
    · simpa [refinedJetAskTerm, hσ] using
        (D.summable_localAsk H.2 D.a σ).hasSum
    · simp [refinedJetAskTerm, hσ]
  have hforced : HasSum
      (fun e ↦ D.k * D.refinedJetAskTerm p (D.nominalWeight σ) σ e)
      (D.k * ∑' e, D.refinedJetAskTerm p (D.nominalWeight σ) σ e) := by
    simpa [refinedJetAskTerm, Nat.cast_mul] using
      (D.summable_localAsk H.2 (D.nominalWeight σ) σ).hasSum.mul_left (D.k : ℝ)
  have hmark : HasSum (D.refinedJetMarkTerm ev σ)
      (if σ ∈ D.tops ∩ ev then D.a / D.x₁ else 0) := by
    by_cases hσ : σ ∈ D.tops ∩ ev
    · simpa [hσ] using
        (HasSum.congr_fun (g := D.refinedJetMarkTerm ev σ)
          (hasSum_ite_eq 1 (D.a / D.x₁))
          (fun e ↦ by simp [Data.refinedJetMarkTerm, hσ]))
    · have hzero : HasSum (fun _ : ℕ ↦ (0 : ℝ)) 0 := by simp
      simpa [hσ] using
        (HasSum.congr_fun (g := D.refinedJetMarkTerm ev σ) hzero
          (fun e ↦ by simp [Data.refinedJetMarkTerm, hσ]))
  have hsource : HasSum (D.refinedJetSourceTerm p j σ)
      (2 / (1 - chiK P.d p) * (D.κ σ 1 + D.lowBoxes j σ) *
        (1 / (p - 1) - nonsplitWeight P.d p)) := by
    unfold Data.refinedJetSourceTerm
    exact D.supportedJetError_hasSum H (D.κ σ 1 + D.lowBoxes j σ)
  have hcollision : HasSum (D.refinedJetCollisionTerm p ev σ)
      (∑' e, D.refinedJetCollisionTerm p ev σ e) := by
    unfold Data.refinedJetCollisionTerm
    have hbase := ((hasSum_live_inv_pow H.2 D.a).summable.indicator
      {e | D.IsCollision p ev σ e}).hasSum
    have hseq : ∀ e : ℕ,
        (ite (D.IsCollision p ev σ e) ((D.a : ℝ) / (p : ℝ) ^ e) 0) =
          {e | D.IsCollision p ev σ e}.indicator
            (fun e ↦ ite (0 < e ∧ (Odd e ∨ p = P.d))
              ((D.a : ℝ) / (p : ℝ) ^ e) 0) e := by
      intro e
      by_cases he : D.IsCollision p ev σ e
      · have hsupport := he.1
        simp [Set.indicator, he, hsupport]
      · simp [Set.indicator, he]
    have hsum := hbase.congr_fun hseq
    have htsum :
        (∑' e, {e | D.IsCollision p ev σ e}.indicator
          (fun e ↦ ite (0 < e ∧ (Odd e ∨ p = P.d))
            ((D.a : ℝ) / (p : ℝ) ^ e) 0) e) =
          ∑' e, ite (D.IsCollision p ev σ e) ((D.a : ℝ) / (p : ℝ) ^ e) 0 :=
      tsum_congr (fun e ↦ (hseq e).symm)
    rw [htsum] at hsum
    exact hsum
  have hpenalty : HasSum (D.refinedJetPenalty p u c) _ :=
    D.refinedJetPenalty_hasSum H u c
  have hleft := (((hjet.add htop).add hforced).add hmark)
  have hright := ((hsource.add hcollision).add hpenalty)
  exact hasSum_le hpoint hleft hright

end Data

namespace SharpCrystalline

namespace JetReplay

/-- Source-replay copy of the validated minimum error helper in the
experimental linear module. -/
theorem linear_min_error (v w c Δ : ℝ) (hc : c ≤ w + Δ) (hΔ : 0 ≤ Δ) :
    min v c ≤ min v w + Δ := by
  rcases le_total v w with h | h
  · rw [min_eq_left h]
    linarith [min_le_left v c]
  · rw [min_eq_right h]
    linarith [min_le_right v c]

/-- Source-replay copy of the validated box comparison helper in the
experimental linear module. -/
theorem linear_box_error (B B' w w' k q Δ : ℝ)
    (hB : B ≤ k * w + Δ) (hB' : B' ≤ k * w' + Δ)
    (hk : 0 ≤ k) (hq : 0 ≤ q) (hq1 : q ≤ 1) (hΔ : 0 ≤ Δ) :
    min (B * q) B' ≤ k * min (w * q) w' + Δ := by
  have h1 := mul_le_mul_of_nonneg_right hB hq
  have h2 := mul_le_mul_of_nonneg_left hq1 hΔ
  rcases le_total (w * q) w' with h | h
  · rw [min_eq_left h]
    nlinarith [min_le_left (B * q) B']
  · rw [min_eq_right h]
    linarith [min_le_right (B * q) B']

/-- Rounding buffer from the same experimental helper. -/
theorem linear_rounding_buffer (gain loss exponent : ℝ)
    (h : exponent < gain - (loss + 1) + 1) : loss - gain ≤ -exponent := by
  linarith

end JetReplay

/-- A top ask combined with its source-side minimum costs at most one top
source term and an error paid by the source scale. -/
theorem finite_top_min_ask (a q t cap w Δ err : ℝ)
    (hq : 0 < q) (ht : t ≤ a) (hcap : cap ≤ w + Δ) (hΔ : 0 ≤ Δ)
    (herr : 0 ≤ err)
    (hscale : w < a / q → Δ ≤ err) :
    min (t / q) cap + max (a / q - w) 0 ≤ a / q + err := by
  have hmin := JetReplay.linear_min_error (t / q) w cap Δ hcap hΔ
  by_cases hactive : w < a / q
  · have hpos : max (a / q - w) 0 = a / q - w :=
      max_eq_left (sub_nonneg.mpr (le_of_lt hactive))
    rw [hpos]
    have hminw : min (t / q) w ≤ w := min_le_right _ _
    have hpay := hscale hactive
    linarith
  · have hinactive : a / q ≤ w := le_of_not_gt hactive
    have hpos : max (a / q - w) 0 = 0 :=
      max_eq_right (by linarith)
    rw [hpos]
    have htq : t / q ≤ a / q :=
      div_le_div_of_nonneg_right ht (le_of_lt hq)
    have hmin : min (t / q) cap ≤ t / q := min_le_left _ _
    calc
      min (t / q) cap + 0 ≤ t / q := by simpa using hmin
      _ ≤ a / q := htq
      _ ≤ a / q + err := le_add_of_nonneg_right herr

/-- The source version also covers a top already in the marked reserve: when
`t = 0`, no target-cap estimate is needed. -/
theorem finite_top_min_ask_source (a q t cap w Δ err : ℝ)
    (hq : 0 < q) (ha : 0 ≤ a) (ht : t ≤ a)
    (hcap : t = 0 ∨ cap ≤ w + Δ) (hcapnonneg : 0 ≤ cap)
    (hw : 0 ≤ w) (hΔ : 0 ≤ Δ) (herr : 0 ≤ err)
    (hscale : w < a / q → Δ ≤ err) :
    min (t / q) cap + max (a / q - w) 0 ≤ a / q + err := by
  rcases hcap with hzero | hcap
  · subst t
    rw [zero_div, min_eq_left hcapnonneg]
    have hask : max (a / q - w) 0 ≤ a / q := by
      apply max_le
      · linarith
      · exact div_nonneg ha (le_of_lt hq)
    linarith
  · exact finite_top_min_ask a q t cap w Δ err hq ht hcap hΔ herr hscale

/-- The box minimum plus its forced ask preserves the geometric source
factor. The helper `linear_box_error` is used only in the active-ask case;
there the unscaled `x^60` cap error is absorbed by `a/(x*q)`. -/
theorem finite_box_min_forced_ask (B B' w w' k q Δ a x : ℝ)
    (hB : B ≤ k * w + Δ) (hB' : B' ≤ k * w' + Δ)
    (hBbelow : k * w ≤ B) (hk : 0 ≤ k) (hq : 1 ≤ q)
    (ha : 0 ≤ a) (hx : 0 < x)
    (hΔ : 0 ≤ Δ) (hscale : w / q > w' → Δ ≤ a / (x * q)) :
    min (B / q) B' + k * max (w / q - w') 0 ≤
      B / q + a / (x * q) := by
  have hqpos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hqinv : 0 ≤ 1 / q := by positivity
  have hqinv_le : 1 / q ≤ 1 := by
    simpa using (one_div_le_one_div_of_le zero_lt_one hq)
  by_cases hactive : w / q > w'
  · have hbox := JetReplay.linear_box_error B B' w w' k (1 / q) Δ
      hB hB' hk hqinv hqinv_le hΔ
    have hmin : min (B / q) B' ≤ k * min (w / q) w' + Δ := by
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hbox
    have hpos : max (w / q - w') 0 = w / q - w' :=
      max_eq_left (sub_nonneg.mpr (le_of_lt hactive))
    rw [hpos]
    have hminw : min (w / q) w' = w' := min_eq_right (le_of_lt hactive)
    rw [hminw] at hmin
    have hscale' := hscale hactive
    have hbase : k * (w / q) ≤ B / q := by
      convert div_le_div_of_nonneg_right hBbelow (le_of_lt hqpos) using 1 <;> ring
    have h := add_le_add hmin (le_rfl : k * (w / q - w') ≤ k * (w / q - w'))
    have hsum : k * w' + Δ + k * (w / q - w') =
        k * (w / q) + Δ := by ring
    rw [hsum] at h
    nlinarith
  · have hinactive : w / q ≤ w' := le_of_not_gt hactive
    have hpos : max (w / q - w') 0 = 0 := max_eq_right (by linarith)
    rw [hpos]
    simpa [mul_zero] using
      (min_le_left (B / q) B').trans
        (le_add_of_nonneg_right (div_nonneg ha
          (mul_nonneg (le_of_lt hx) (le_of_lt hqpos))))

/-- The other-column part of `couplingCount` is bounded using the proven
low-column estimate, avoiding a separate `lowBoxes/k` support claim. -/
theorem finite_other_column_error (r w q Δ a x : ℝ)
    (hr : r ≤ w + Δ) (hw : w ≤ a / x) (hq : 0 < q) (hx : 0 < x) :
    r / q ≤ a / (x * q) + Δ / q := by
  have hr' : r ≤ a / x + Δ := by nlinarith [hr, hw]
  have h := div_le_div_of_nonneg_right hr' (le_of_lt hq)
  convert h using 1 <;> field_simp [ne_of_gt hx, ne_of_gt hq] <;> ring

/-- Combined noncollision pointwise estimate for the three source terms in
`couplingCount`, the top ask, and the forced ask. In the actual application,
`cap ≤ w' + Δ` follows because a noncollision target has no height-one column
and `lowColumns ≤ nominalWeight + Δ`. -/
theorem finite_coupling_noncollision
    (a topWeight q t cap w w' r B B' k Δ x : ℝ)
    (hq : 1 ≤ q) (ha : 0 ≤ a) (hx : 0 < x) (hk : 0 ≤ k)
    (ht : t ≤ topWeight) (htopnonneg : 0 ≤ topWeight)
    (hcap : t = 0 ∨ cap ≤ w' + Δ) (hcapnonneg : 0 ≤ cap) (hw' : 0 ≤ w')
    (hr : r ≤ w + Δ) (hw : w ≤ a / x)
    (hB : B ≤ k * w + Δ) (hB' : B' ≤ k * w' + Δ)
    (hBbelow : k * w ≤ B) (hΔ : 0 ≤ Δ)
    (hscaleTop : w' < topWeight / q → Δ ≤ a / (x * q))
    (hscaleForced : w / q > w' → Δ ≤ a / (x * q)) :
    min (t / q) cap + r / q + min (B / q) B' +
      max (topWeight / q - w') 0 + k * max (w / q - w') 0 ≤
      (topWeight + B) / q + 3 * a / (x * q) + Δ / q := by
  have htop := finite_top_min_ask_source topWeight q t cap w' Δ (a / (x * q))
    (by positivity) htopnonneg ht hcap hcapnonneg hw'
    hΔ (by positivity) hscaleTop
  have hother := finite_other_column_error r w q Δ a x hr hw
    (by positivity) hx
  have hbox := finite_box_min_forced_ask B B' w w' k q Δ a x
    hB hB' hBbelow hk hq ha hx hΔ hscaleForced
  have hsum := add_le_add (add_le_add htop hother) hbox
  have hdenom : topWeight / q + B / q = (topWeight + B) / q := by ring
  calc
    min (t / q) cap + r / q + min (B / q) B' +
        max (topWeight / q - w') 0 + k * max (w / q - w') 0
        ≤ topWeight / q + a / (x * q) +
          (a / (x * q) + Δ / q) + (B / q + a / (x * q)) := by
          simpa [add_assoc, add_left_comm, add_comm] using hsum
    _ = (topWeight + B) / q + 3 * a / (x * q) + Δ / q := by
          rw [← hdenom]
          ring

/-- A colliding top is charged by its actual collision summand `a/q` rather
than by the noncollision low-column cap. -/
theorem finite_coupling_collision_top (a q t cap w : ℝ)
    (hq : 0 < q) (ha : 0 ≤ a) (hw : 0 ≤ w) (ht : t ≤ a) :
    min (t / q) cap + max (a / q - w) 0 ≤ 2 * a / q := by
  have htop : min (t / q) cap ≤ a / q := by
    calc
      min (t / q) cap ≤ t / q := min_le_left _ _
      _ ≤ a / q := div_le_div_of_nonneg_right ht (le_of_lt hq)
  have hask : max (a / q - w) 0 ≤ a / q := by
    apply max_le
    · linarith
    · exact div_nonneg ha (le_of_lt hq)
  calc
    min (t / q) cap + max (a / q - w) 0 ≤ a / q + a / q :=
      add_le_add htop hask
    _ = 2 * a / q := by ring

/-- At exponent one, the marked top reserve exactly pays the remaining top ask. -/
theorem finite_marked_top_reserve (a p x₁ w : ℝ)
    (ha : 0 ≤ a) (hp : 0 < p) (hpx : p ≤ x₁)
    (hw : a / x₁ ≤ w) :
    max (a / p - w) 0 + a / x₁ ≤ a / p := by
  have hreserve : a / x₁ ≤ a / p :=
    div_le_div_of_nonneg_left ha hp hpx
  have hmax : max (a / p - w) 0 ≤ a / p - a / x₁ := by
    apply max_le
    · linarith
    · linarith
  linarith

/-- Exact tail criterion used with `M_j ≥ a ≥ x₁`: any ask with numerator at
most `a` vanishes once its prime power exceeds `a`. -/
theorem finite_local_ask_tail (y q w a x₁ : ℝ)
    (hq : 0 < q) (ha : 0 ≤ a) (hcut : a < q) (hy : y ≤ a)
    (hscale : 1 ≤ a / x₁) (hw : a / x₁ ≤ w) :
    max (y / q - w) 0 = 0 := by
  have hyq : y / q ≤ a / q :=
    div_le_div_of_nonneg_right hy (le_of_lt hq)
  have haq : a / q < 1 := (div_lt_one hq).2 hcut
  rw [max_eq_right (by linarith)]

end SharpCrystalline

/-!
Assembly status for `Data.le_jetExponent`:

1. In `couplingCount`, the `r` summand is the source sum over `h ≠ 1`;
   unfolding it matches `Data.lowColumns`. Apply
   `Data.lowColumns_lowBoxes_bounds` for this term. The other source bound is
   `k * nominalWeight ≤ lowBoxes ≤ k * nominalWeight + x^60`.
2. Keep the existing `hasSum_le` setup and the original witness. For each
   supported positive exponent use `finite_top_min_ask`,
   `finite_other_column_error`, and `finite_box_min_forced_ask`. The combined
   noncollision error is at most
   `(3 * a / x + x^60) / p^e`; collision tops retain their actual `a/p^e`
   contribution, exactly as in `collisionSum`.
3. Use `finite_local_ask_tail` outside `E = floor(log_p M_j)`. The source
   identity `M_j = #tops * a + ∑ lowBoxes` and the identity top give
   `M_j ≥ a`; `Data.scale` gives `a ≥ x₁` and `a/x₁ ≥ 1`.
4. At `p = d, e = 0`, retain the source proof's separate `couplingCount ≤ 4u`
   bound (`u = a/(p*m)`). It is not part of the positive geometric sum.
   At `e = 1`, keep `finite_marked_top_reserve` on the same marked tops used
   by `sum_lowColumns_le`.
5. Summing positive errors uses `supportedJetError_hasSum`: after multiplication
   by `(1 - chiK p)/2`, its total is
   `(3*a/x + x^60) * (1/(p-1) - nonsplitWeight p)`, bounded by
   `(3*a/x + x^60)/(p-1)`. Thus the candidate replacement for the coarse
   finite `4u` charge is
   `f * (if p = d then 4u else 0) +
    f * (3*a/x + x^60)/(p-1)`.

The final `Data.le_jetExponent` replay and its interaction with the
`sum_lowColumns_le` reserve are not claimed kernel-checked here. The exact
remaining obligations are to discharge the source-specific collision split
inside the per-exponent comparison, derive the active-ask scale premises
`Δ ≤ a/(x*p^e)` and the cutoff facts from `Data.scale`, show the displayed
finite corrections sum to the stated geometric budget under `hasSum_le`, and
thread the coefficient `(1 - chiK p)/2` through the three `chiK_cases`
branches. The declarations in this file contain no proof placeholders or
axiom declarations.
-/
