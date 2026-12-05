import New.Selmer.CrystallineSplitMain

/-! Uncompiled exact normalization at the window consumer, as in New.Main.
    No stronger analytic zero-free assumption or new scale construction. -/
namespace SharpCrystalline
open Data Finset Real Parameters

noncomputable def splitGlobalCost {P} (D : Data P) (A : Finset ℕ) : ℝ :=
  jointTheoremCCost D (factRowCap D - A.sum (fun p ↦ 4*(D.f : ℝ)*
    ((_root_.loss D p : ℝ)-(certifiedLoss D p : ℝ))*log (p : ℝ)))
    (2*(D.r*D.B₀)) +
  splitLengthCost D (splitGaugeCap D) (splitShortCost D) (splitLevelCost D) +
  4*D.x^99 + 10*log (1+D.b^2)*splitIndexCap D

set_option maxHeartbeats 12000000 in
lemma split_primeError_from_window {P} (D : Data P) (A : Finset ℕ)
    (hA : ∀ p ∈ A, p.Prime) (hT : 0 < (#D.thick : ℝ)) {η : ℝ}
    (w : primeError P.d P.N₀ D.x₁ - towerDeg D.s / (#D.thick : ℝ) *
      primeError P.d 1 D.x₁ ≤ η) :
    primeError P.d P.N₀ D.x ≤ splitGlobalCost D A / D.m / D.a / #D.thick + η := by
  have hglobal : D.m * D.remainder ≤ splitGlobalCost D A :=
    joint_split_explicit_star D A hA
  calc
    primeError P.d P.N₀ D.x = D.m * D.remainder / D.m / D.a / #D.thick +
      (primeError P.d P.N₀ D.x₁ - towerDeg D.s / #D.thick * primeError P.d 1 D.x₁) := by
      simp [remainder_eq, tops, card_placeClass_eq, field, HasLogBound.pos D, ne_of_gt, hT]
    _ ≤ _ := by grw [hglobal, w]

end SharpCrystalline
