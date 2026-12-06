import New.Selmer.CrystallineSplitJetAssembly
import New.Selmer.CrystallineSplitJetPointwise

/-! Discharge the pointwise hypothesis of finite jet assembly with the
independently verified supplier. This is a finite estimate under the
original data, primality, stage and small nonsplit hypotheses. It is not
yet a global budget or asymptotic result. -/

noncomputable section

open Nat Finset Parameters Real

namespace Data

lemma le_jetExponent_geometric {P} {D : Data P} {p j : ℕ}
    [Fact p.Prime] (hj : j < D.m) (H : D.IsSmallNonsplit p)
    (ev : Finset D.Φ) :
    D.gain p / D.m - (1 - chiK P.d p) / 2 * D.collisionSum p ev +
      (1 - chiK P.d p) / 2 * #(D.tops ∩ ev) * (D.a / D.x₁) -
      D.geometricJetError p j ≤ D.jetExponent p j ev :=
  le_jetExponent_geometric_of_pointwise (D := D) hj H ev
    (fun σ ↦ refinedJetPointwiseBound_geometric (D := D) H hj ev σ)

end Data
