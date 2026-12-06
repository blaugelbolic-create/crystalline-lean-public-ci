import New.Selmer.CrystallineSplitJet

noncomputable section

open Finset Real

namespace Data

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
