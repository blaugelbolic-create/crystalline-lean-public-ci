import Std
namespace Transfer
variable {H T K : Type} (p : H → H → K) (q : T → T → K)
    (A : T → H) (D : H → T) (U : H → H) (V : T → T)

theorem gramCommutes
    (sep : ∀ a b, (∀ x, p x a = p x b) → a = b)
    (sepT : ∀ a b, (∀ t, q a t = q b t) → a = b)
    (adj : ∀ x t, p x (A t) = q (D x) t)
    (onto : ∀ x, ∃ y, U y = x)
    (isom : ∀ x y, p (U x) (U y) = p x y)
    (unit : ∀ s t, q (V s) (V t) = q s t)
    (full : ∀ t, ∃ s, V s = t)
    (cov : ∀ x t, p (U x) (A (V t)) = p x (A t))
    (y : H) : A (D (U y)) = U (A (D y)) := by
  apply sep
  intro z
  obtain ⟨x,rfl⟩ := onto z
  obtain ⟨s,hs⟩ := full (D (U y))
  have eq (a : H) (t : T) : q (D (U a)) (V t) = q (D a) t := by
    rw [← adj, cov, adj]
  have aux : s = D y := by
    apply sepT
    intro t
    rw [← unit, hs, eq]
  rw [isom, ← hs, cov, aux]

theorem cutFixed (B P : H → H)
    (comm : ∀ x, B (P x) = P (B x)) (x : H) (hx : P x = x) :
    P (B x) = B x := by rw [← comm, hx]

theorem noLeak (B P C : H → H) (zero : H)
    (comm : ∀ x, B (P x) = P (B x))
    (kill : ∀ x, C (P x) = zero) (x : H) : C (B (P x)) = zero := by
  rw [comm,kill]

theorem sumCommutes (B : H → H) (plus : H → H → H) (zero : H)
    (hz : B zero = zero) (ha : ∀ x y, B (plus x y) = plus (B x) (B y))
    (xs : List (H → H)) (h : ∀ f ∈ xs, ∀ x, B (f x) = f (B x)) (x : H) :
    B (xs.foldr (fun f y => plus (f x) y) zero) =
      xs.foldr (fun f y => plus (f (B x)) y) zero := by
  induction xs with
  | nil => exact hz
  | cons f xs ih =>
    simp only [List.foldr_cons]
    rw [ha,h f (by simp),ih (fun g hg => h g (by simp [hg]))]

theorem glueRank (n m r h d : Nat) (hh : h ≤ n) (_hr : r ≤ m)
    (hcount : n+m-d = n-h+r) (hd : d ≤ n+m) :
    d + r = h + m := by omega
#print axioms gramCommutes
#print axioms cutFixed
#print axioms noLeak
#print axioms sumCommutes
#print axioms glueRank
end Transfer
