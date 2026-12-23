module

import DimSum.ProofTechniques
import DimSum.Pseudo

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

-- The outer recursor in Lean unfolds a left choice even for a variable right argument.
theorem left_choice (f : Nat → Ordinal.{0}) (n : Ordinal.{0}) :
    o_min (oChoice Nat f) n = oChoice Nat (fun i => o_min (f i) n) := rfl

open Iris Iris.Std Iris.Std.PartialMap
open scoped DimSum.Hotpot
local stepindex Nat
variable {GF : BundledGFunctors.{2,2,2}}

-- On Unit the identity component satisfies the disjointness law at both keys.
example (P Q : Unit → IProp GF) :
    ∃ p : InStateGlobalPreG.{0,0,2} GF Unit,
      InStateG GF (p := p) inState_id [] P ∧ InStateG GF (p := p) inState_id [.xH] Q := by
  letI entries : InStateGlobalPreG.{0,0,2} GF Unit := {
    ins_global_invs := <[([] : Namespace) := ⟨Unit,inState_id,P⟩]>
      (<[([.xH] : Namespace) := ⟨Unit,inState_id,Q⟩]> ∅)
    ins_global_disj := fun _ _ _ e _ _ _ _ _ =>
      congrArg e.ins_entry_ins.ins_get (Subsingleton.elim _ _)
  }
  letI first : InStateG GF (p := entries) inState_id [] P := ⟨rfl⟩
  letI second : InStateG GF (p := entries) inState_id [.xH] Q := ⟨rfl⟩
  fail_if_success have : InStateG GF (p := entries) inState_id [] Q := inferInstance
  exact ⟨entries,inferInstance,inferInstance⟩
