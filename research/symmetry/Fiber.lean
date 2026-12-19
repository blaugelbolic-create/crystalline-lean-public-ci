import Std
/- First order glued fiber over a residue field. The transport does not
   require a choice of a basis for ker s, or a particular glued lattice.
   X models the big perturbation, Y the small perturbation.
   tag y recovers T from the distinguished rows of y.
   shift t z = z + E t, undo t z = z - E t. -/
namespace Fiber
variable {X Y T : Type}
structure Chart (X Y T : Type) where
  tag : Y → T
  allowed : Y → Prop
  shift : T → X → X
  undo : T → X → X
  forward : ∀ t x, shift t (undo t x) = x
  backward : ∀ t x, undo t (shift t x) = x

variable (C : Chart X Y T)
def accepts (s : X → Prop) (z : X × Y) :=
  C.allowed z.2 ∧ s (C.shift (C.tag z.2) z.1)

def move (d : X → X) (z : X × Y) : X × Y :=
  (C.undo (C.tag z.2) (d (C.shift (C.tag z.2) z.1)), z.2)

theorem invert (d e : X → X) (h : ∀ x, d (e x) = x) (z : X × Y) :
    move C d (move C e z) = z := by
  cases z
  simp only [move, C.forward, h, C.backward]

theorem transport (s : X → Prop) (d e : X → X) (h : ∀ x, d (e x) = x) (z : X × Y) :
    accepts C (s ∘ d) (move C e z) ↔ accepts C s z := by
  simp only [accepts, move, C.forward, Function.comp_apply, h]

theorem ontoFiber (s : X → Prop) (d e : X → X) (h : ∀ x, e (d x) = x)
    (z : X × Y) (hz : accepts C (s ∘ d) z) :
    ∃ w, accepts C s w ∧ move C e w = z := by
  refine ⟨move C d z, ?_, invert C e d h z⟩
  simpa only [accepts, move, C.forward, Function.comp_apply] using hz

theorem oneToOne (d e : X → X) (h : ∀ x, d (e x) = x) :
    ∀ z w, move C e z = move C e w → z = w := by
  intro z w he
  have a := congrArg (move C d) he
  simpa only [invert C d e h] using a
#print axioms invert
#print axioms transport
#print axioms ontoFiber
#print axioms oneToOne
end Fiber
