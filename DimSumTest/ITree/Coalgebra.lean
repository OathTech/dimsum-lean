module

public import DimSum.ITree.Adapter.Definition

@[expose] public section

namespace DimSumTest.ITree
open DimSum.ITree

inductive Event : Type → Type where
  | flip : Event Bool
  | stop : Event Empty

def choose : itree Event (Type 1) := bind (trigger Event.flip) fun b =>
  if b then Ret Type else Ret (Type → Type)

def narrow : itree Event Bool := bind choose fun _ => Ret true

theorem narrow_vis : narrow = Vis Event.flip (fun _ => Ret true) := by
  unfold narrow choose trigger
  rw [bind_vis,bind_vis]
  apply congrArg (Vis Event.flip)
  funext b
  rw [bind_ret_l]
  split <;> rw [bind_ret_l]

theorem forever_silent : forever (S := Nat) (Ret (E := Event) ()) = spin := by
  refine coind_eq (fun x y => x = forever (Ret ()) ∧ y = spin) ?_ ⟨rfl,rfl⟩
  rintro _ _ ⟨rfl,rfl⟩
  left
  conv => arg 2; rw [unfold_forever,bind_ret_l]
  conv => arg 3; rw [unfold_spin]
  exact .tau (.inl ⟨rfl,rfl⟩)

theorem dead_end : (Vis Event.stop nofun : itree Event Nat) ≠ spin := by
  intro h
  have ho := congrArg observe h
  rw [observe_vis,unfold_spin,observe_tau] at ho
  contradiction

#print axioms DimSum.Coalgebra.corec_same
#print axioms itree_coind
#print axioms unpack_pack
#print axioms pack_unpack
#print axioms bind_bind
#print axioms unfold_iter
#print axioms narrow_vis
#print axioms forever_silent
#print axioms dead_end

end DimSumTest.ITree
