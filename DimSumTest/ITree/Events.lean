module

public import DimSum.ITree.Events

@[expose] public section

namespace DimSumTest.Events
open DimSum DimSum.ITree Iris.Std

universe b e

example {EV : Type e} {S : Type b} :
    ShrinkEvents.{b,max e (b+1),b,max e (b+1)} (moduleE EV S) := inferInstance

-- The injection used when interpreting a recursive call language.
abbrev E := moduleE Nat Nat
abbrev F := callE Nat Nat +' E
abbrev hin : E -< F := ⟨fun _ e => inr1 e⟩
example : ITreeToTranslate (get_state (S := Nat)) hin get_state := inferInstance
example : ITreeToTranslate (angelic Nat) hin (angelic Nat) := inferInstance
example : ITreeToTranslate (assume True) hin (assume True) := inferInstance
example : ITreeToTranslate (modify_state Nat.succ) hin (modify_state Nat.succ) := inferInstance
example : ITreeToTranslate (visible (1 : Nat)) hin (visible 1) := inferInstance
example : ITreeToTranslate (assert_option (none : Option Int)) hin (assert_option none) := inferInstance
example : ITreeToTranslate (demonic_non_empty (fun x : Nat => x > 2)) hin
    (demonic_non_empty (fun x => x > 2)) := inferInstance
example : ITreeToTranslate (ITree.bind (angelic Nat) (fun x => set_state x)) hin
    (ITree.bind (angelic Nat) (fun x => set_state x)) := inferInstance

-- Sending choices to the other copy cannot be justified by typeclass equality.
abbrev other : choiceE.{0} -< (choiceE +' choiceE) := ⟨fun _ e => inr1 e⟩
example : True := by
  fail_if_success exact (fun _ : ITreeToTranslate (angelic Nat) other (angelic Nat) => True.intro) inferInstance
  trivial

theorem inverse (x y : itree E Unit) (h : Vis (inr1 (inr1 EYield)) (fun _ => x) ≅
    Vis (inr1 (inr1 EYield)) (fun _ => y)) : x ≅ y := by
  have he := moduleE_eq_itree_inv _ _ h
  rw [moduleE_eq_itree_,observe_vis,observe_vis] at he
  exact he

#print axioms ITreeToTranslate_modify_state
#print axioms ITreeToTranslate_demonic_non_empty
#print axioms moduleE_eq_itree_inv
#print axioms small_events_eq
#print axioms shrink_sumE
#print axioms inverse

end DimSumTest.Events
