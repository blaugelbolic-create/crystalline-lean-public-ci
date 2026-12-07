import New.Selmer.CrystallineSplitFullExactWindow

/-! Exact level-height accounting. Unlike a clipped residual stated
in terms of remainder alone, this equality eliminates the remainder
using the actual level choice and Stirling residual. -/
namespace SharpCrystalline
open Finset Module Parameters Real Stirling Submodule LevelPlaces.LevelForm Data

noncomputable def levelLogG {P} (D : Data P) : ℝ :=
  log (D.gProd * D.rootDisc / (2 * π))

noncomputable def levelLogOffset {P} (D : Data P) : ℝ :=
  log D.N - D.logLevelTarget

noncomputable def stirlingResidual {P} (D : Data P) : ℝ :=
  log D.a.factorial - D.a * log D.a + D.a

lemma levelLogOffset_mem {P} (D : Data P) :
    levelLogOffset D ∈ Set.Icc 0 (√D.logB) := by
  unfold levelLogOffset
  exact ⟨by linarith [D.log_N_mem_window.1], by linarith [D.log_N_mem_window.2]⟩

lemma exact_level_excess {P} (D : Data P) :
    D.jetSize D.a - D.mainAsk = stirlingResidual D +
      D.a * ((∑ τ, log (D.nominalWeight τ)) / D.f + levelLogG D) := by
  simp [jetSize, mainAsk, stirlingResidual, levelLogG, bigOmega, log_div, log_mul,
    (HasLogBound.pos D).ne']
  ring

lemma exact_level_feedback {P} (D : Data P) :
    D.heightPerRow - D.mainHeight + D.m * D.remainder =
      #D.tops * (D.m * stirlingResidual D +
        D.a * (levelLogG D + 15 / 2 * D.logB - levelLogOffset D)) := by
  have h : D.heightPerRow = D.mainHeight - D.m * D.remainder + #D.tops *
      (D.m * (D.jetSize D.a - D.mainAsk) - D.a * log D.N) := by
        simp [heightPerRow, mainHeight, remainder]
        ring
  rw [h, exact_level_excess]
  unfold levelLogOffset levelLogG logLevelTarget
  ring

end SharpCrystalline
