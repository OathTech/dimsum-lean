module

public import DimSum.ITree.SmallITree

@[expose] public section

namespace DimSumTest.SmallTree
open DimSum DimSum.ITree

-- The two Checks at the end of small_itree.v. The comparison fixes the
-- result at Type 1 and the return universe of the inner tree at Type 2.
example (t : itree (stateE Nat +' choiceE +' visibleE Nat) Unit) : ↓ᵢt = ↓ᵢt := rfl

abbrev LargeVisible := choiceE.{0} +' visibleE (itree choiceE.{0} (ULift.{2} Nat))
example : True := by
  fail_if_success let _ := inferInstanceAs (ShrinkEvents.{0,2,0,1} LargeVisible)
  trivial

example : ShrinkEvents.{0,1,0,1} (choiceE +' visibleE (itree choiceE.{0} Nat)) := inferInstance

-- The source reply and the small reply live in distinct Lean universes.
inductive Large : Type 1 → Type 2 where
  | demand : Large (ULift.{1} Nat)

inductive Small : Type → Type 1 where
  | demand : Small Nat

instance : ShrinkEvents.{1,2,0,1} Large where
  small_events := Small
  small_events_to_type _ _ := Nat
  small_events_to_event _ _ := .demand
  small_events_to_back _ e := by cases e; exact ULift.up
  small_events_from_type _ _ := ULift.{1} Nat
  small_events_from_event _ _ := .demand
  small_events_from_back _ e := by cases e; exact ULift.down
  small_events_roundtrip _ e := by cases e; rfl

example : Type 1 := SmallITree.itree (Large +' Large) Nat

theorem roundtrip (k : ULift.{1} Nat → itree (Large +' Large) Nat) :
    ↑ᵢ(↓ᵢ(Vis (inr1 Large.demand) k)) ≅ Vis (inr1 Large.demand) k :=
  SmallITree.from_to_itree

theorem stutter (t : itree (moduleE Nat Nat) Unit) : ↓ᵢ(Tau t) ⊒ ↓ᵢt :=
  SmallITree.supseteq_from_itree.mpr (tau_euttge t)

#print axioms SmallITree.go_observe
#print axioms SmallITree.observe_go
#print axioms SmallITree.from_to_itree
#print axioms SmallITree.equiv_from_itree
#print axioms SmallITree.supseteq_from_itree
#print axioms SmallITree.SmallITree_supseteq_preorder
#print axioms roundtrip
#print axioms stutter

end DimSumTest.SmallTree
