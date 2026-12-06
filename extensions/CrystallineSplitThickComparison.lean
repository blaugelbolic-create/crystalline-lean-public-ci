import New.Selmer.CrystallineSplitComparison

noncomputable section

namespace SharpCrystalline

lemma log_gProd_le {P} (D : Data P) : Real.log (D.gProd : ℝ) ≤ 22 * D.logB := by
  have h : |(D.gProd : ℝ)| ≤ Real.exp (22 * D.logB) :=
    (show Data.HasLogBound D true (D.gProd : ℝ) (22 * D.logB) from inferInstance).out
  have hg : (0 : ℝ) < D.gProd := by exact_mod_cast (NeZero.pos D.gProd)
  apply (Real.log_le_iff_le_exp hg).2
  simpa [abs_of_pos hg] using h

lemma log_degree_le {P} (D : Data P) (n : ℕ) (g : n ≤ D.gProd) :
    Real.log (max 1 (n : ℝ)) ≤ 22 * D.logB := by
  have h1 : (1 : ℝ) ≤ D.gProd := by exact_mod_cast (NeZero.pos D.gProd)
  have hn : (n : ℝ) ≤ D.gProd := by exact_mod_cast g
  exact (Real.log_le_log (by positivity) (max_le h1 hn)).trans (log_gProd_le D)

end SharpCrystalline
