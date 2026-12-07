import New.Selmer.CrystallineSplitEventualLinear
import New.Selmer.CrystallineSplitDataSuppliers
import New.Endgame.LongForms

/-! Compare the original and new budgets on exactly the same datum
after polar-window selection. The original source star proof is
replayed from pinned upstream New/Main.lean, rather than importing
the downstream GRH theorem. Source copyright Anthropic, Apache-2.0.
The minimum is between two global bounds, never between unrelated
local gauge and index witnesses. -/
namespace SharpCrystalline
open DirichletCharacter Real Finset Filter Data Parameters ZMod Module Set

lemma source_star_budget {P} {D : Data P} : D.m * D.remainder ≤ D.logB ^ 2 * D.budget :=
  D.exists_family_covolumeSq_le.elim fun n ⟨y, i, big, ⟨δ, index, I⟩, short⟩ ↦ by
  have d0 : (0 : ℝ) < D.rowDim := mod_cast D.finrank_rows_ne_zero.pos
  -- `d` is the dimension, `L = f a log⁴ b` the unit of error, `exp h` the bound per form
  set d := (D.rowDim : ℝ)
  set L := D.logB * D.budget
  set h := D.mainHeight - D.m * D.remainder + L with def_h
  have crude : -h ≤ D.b ^ 2 * D.x ^ 99 := by
    grw [def_h, ← abs_mainHeight_add_remainder_le, ← neg_le_abs, ← le_abs_self,
      ← (HasLogBound.pos D : 0 < L)]
    simp
  have both : d * (D.mainHeight - 3 * L) ≤ d * (D.mainHeight - D.m * D.remainder + L + 4 *
    D.x ^ 99 + 10 * log (1 + D.b ^ 2) * D.budget) := calc
    _ ≤ d * h + (d - n) * -h + 2 * δ := (integral_forms_long i big I short).trans_eq (by ring)
                    -- the missing dimensions are a share `4 / b²`, and the index is small
    _ ≤ d * h + 4 / D.b ^ 2 * d * (D.b ^ 2 * D.x ^ 99) + 2 *
      (5 * d * log (1 + D.b ^ 2) * D.budget) := by
      grw [crude, index, show d - n ≤ 4 / D.b ^ 2 * d by linarith]
      exact sub_nonneg.2 (mod_cast Fintype.card_fin n ▸ i.fintype_card_le_finrank : (n : ℝ) ≤
        D.rowDim)
    _ = _ := by rw [def_h]; field [exp_ne_zero]
  -- divide by `d`; `h_main` cancels
  calc D.m * D.remainder ≤ 4 * L + 4 * D.x ^ 99 + 10 * log (1 + D.b ^ 2) * D.budget := by
        linarith [le_of_mul_le_mul_left both d0]
    _ ≤ _ := D.le_of_hasLogBound


theorem dual_budget_weak_window {P : Parameters} :
    ∀ᶠ x : ℝ in atTop, ∀ D : Data P, D.x = x →
    0 < D.logX → 0 < (#D.thick:ℝ) →
    (towerDeg D.s : ℝ) / #D.thick ≤ exp (1e6*D.logX) →
    (1e6*D.logX)^2 ≤ D.logX₁ →
    ∃ D' : Data P,
      D'.x = x ∧ D'.logB = D.logB ∧ D'.m = D.m ∧ D'.s = D.s ∧
      #D'.thick = #D.thick ∧
      D'.logX₁ ∈ Icc (1e6*D.logX) ((1e6*D.logX)^2) ∧
      primeError P.d P.N₀ x ≤
        min (fullExactGlobalCost D') (D'.logB ^ 2 * D'.budget) / D'.m / D'.a / #D'.thick +
          exp (-(1e6*D.logX)) := by
  filter_upwards [tendsto_log_atTop.const_mul_atTop (r := 1e6) (by bound)
    ((isPolar_primeError PrimeSevenModEight.mod_eight (P.coprime_N₁_d
      0).coprime_mul_right).exists_window_sub_mul_le
      (isPolar_primeError PrimeSevenModEight.mod_eight P.d.coprime_one_left))] with x W
  intro D hx hy hT hM hX
  subst x
  try simp only [log_exp, Set.mem_preimage, ← exp_mul] at W
  obtain ⟨u, ⟨a,b⟩, hw⟩ := W (towerDeg D.s / #D.thick)
    ⟨by positivity, hM⟩
  have hu : u ≤ D.logX₁ := b.trans hX
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity : 0 < 1e6*D.logX) a
  let D' : Data P := { D with
    logX₁ := u
    scale := by
      refine ⟨D.scale.1, D.scale.2.1, a, ?_, ?_⟩
      · nlinarith [D.scale.2.2.2.1, hu]
      · have hlog := Real.log_le_log hu0 hu
        linarith [D.scale.2.2.2.2]
  }
  refine ⟨D', rfl, rfl, rfl, rfl, rfl, ⟨a,b⟩, ?_⟩
  have hglobal : D'.m * D'.remainder ≤
      min (fullExactGlobalCost D') (D'.logB ^ 2 * D'.budget) :=
    le_min (full_exact_star D') (source_star_budget (D := D'))
  have hT' : 0 < (#D'.thick : ℝ) := hT
  have hw' : primeError P.d P.N₀ D'.x₁ - towerDeg D'.s / (#D'.thick : ℝ) *
      primeError P.d 1 D'.x₁ ≤ exp (-(1e6*D.logX)) := by simpa [D'] using hw
  calc
    primeError P.d P.N₀ D.x = D'.m * D'.remainder / D'.m / D'.a / #D'.thick +
      (primeError P.d P.N₀ D'.x₁ - towerDeg D'.s / #D'.thick * primeError P.d 1 D'.x₁) := by
        simp [remainder_eq, tops, card_placeClass_eq, field, HasLogBound.pos D', ne_of_gt, hT', D']
    _ ≤ _ := by grw [hglobal, hw']


end SharpCrystalline
