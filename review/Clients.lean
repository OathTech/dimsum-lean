module

import DimSum.ProofTechniques

open DimSum

-- The two families can carry data. The trace proofs instantiate them with propositions.
theorem nonempty_fiber (X : Nat → Type _) (hx : ∀ i, X i) : ∀ i, Nonempty (X i) :=
  fun i => forall_to_ex1 Unit Nat (fun _ => True)
    (fun _ => X) (fun j => Nonempty (X j))
    ⟨(), trivial, fun _ x => ⟨x⟩⟩ i (fun _ _ => hx i)

theorem product_fiber (X Y : Nat → Type _) (hx : ∀ i, X i) (hy : ∀ j, Y j) :
    ∀ i j, Nonempty (X i × Y j) :=
  fun i j => forall_to_ex2 Unit Nat Nat (fun _ => True)
    (fun _ a _ => X a) (fun a b => Nonempty (X a × Y b)) (fun _ b => Y b)
    ⟨(), trivial, fun _ _ y x => ⟨(x,y)⟩⟩ i j (hy j) (fun _ _ => hx i)
