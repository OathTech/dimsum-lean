module

public import DimSum.ITree.Upstream

@[expose] public section

namespace DimSumTest.ITree
open DimSum DimSum.ITree

inductive Reply : Type → Type where
  | read : Reply Bool

section
open scoped ITreeStdppNotations
variable (t : itree Reply Nat) (f g : Nat → itree Reply Nat)

example : f ≫= g ≫= t = ITree.bind (ITree.bind t g) f := rfl
example : (t ;; t ;; t) = ITree.bind t (fun _ => ITree.bind t (fun _ => t)) := rfl
example : Tau? false Tau? true t = Tau_maybe false (Tau_maybe true t) := rfl

/-- info: f ≫= g ≫= t : itree Reply Nat -/
#guard_msgs in
#check f ≫= g ≫= t

/-- info: Tau? false Tau? true t : itree Reply Nat -/
#guard_msgs in
#check Tau? false Tau? true t

end

def repeatCall : Nat → itree (callE Nat Nat +' Reply) Nat := fun n => call (n+1)

theorem repeat_call_guard (i : Nat) : rec' repeatCall i =
    Tau (ITree.bind (rec' repeatCall (i+1)) (fun x => Tau (Ret x))) := by
  rw [eq_itree_eq (rec'_as_interp_eq _ _)]
  exact eq_itree_eq (interp_recursive'_call_eq _ _)

theorem interpret_read : interp trigger_h (trigger Reply.read) =
    Vis Reply.read (fun x => Tau (Ret x)) := by
  rw [eq_itree_eq (interp_trigger_eq _ _),trigger_h,bind_trigger]

theorem read_not_strong : ¬ (interp trigger_h (trigger Reply.read) ≅ trigger Reply.read) := by
  rw [eq_itree_iff,interpret_read]
  intro h
  have ho := congrArg observe h
  unfold trigger at ho
  rw [observe_vis,observe_vis] at ho
  injection ho with _ _ hk
  have hh := congrArg observe (congrFun hk true)
  rw [observe_tau,observe_ret] at hh
  contradiction

example (hin : Reply -< (Reply +' Reply)) (n : Nat) :
    ITreeToTranslate (ITree.bind (Ret n) (fun i => Ret (i+2))) hin
      (ITree.bind (Ret n) (fun i => Ret (i+2))) := inferInstance

example (hin : Reply -< (Reply +' Reply)) (n : Nat) :
    ITreeToTranslate (ITree.bind (Ret n) (fun i => Ret (i+2))) hin
      (ITree.bind (Ret n) (fun i => Ret (i+2))) := by
  have h := (inferInstance : ITreeToTranslate (ITree.bind (Ret n) (fun i => Ret (i+2))) hin _)
  exact h

-- ReSum need not be injective. Keep both possible source events.
inductive Ask : Type → Type where
  | ask (flag : Bool) : Ask Bool

@[instance_reducible] def dropTag : Ask -< Ask := ⟨fun _ e => match e with | .ask _ => .ask false⟩

theorem sendTag (tag : Bool) :
    ITreeToTranslate (trigger (Ask.ask false)) dropTag (trigger (Ask.ask tag)) :=
  ITreeToTranslate_trigger Bool Ask Ask Ask (.ask tag) dropTag ReSum_id dropTag rfl

local instance tagTrue :
    ITreeToTranslate (trigger (Ask.ask false)) dropTag (trigger (Ask.ask true)) := sendTag true
local instance tagFalse :
    ITreeToTranslate (trigger (Ask.ask false)) dropTag (trigger (Ask.ask false)) := sendTag false

example :
    ITreeToTranslate (trigger (Ask.ask false)) dropTag (trigger (Ask.ask true)) ∧
    ITreeToTranslate (trigger (Ask.ask false)) dropTag (trigger (Ask.ask false)) :=
  ⟨inferInstance,inferInstance⟩

#print axioms sendTag
#print axioms interp_id_h
#print axioms translate_bind
#print axioms interp_bind
#print axioms interp_trigger_eq
#print axioms unfold_interp_mrec'
#print axioms eq_itree_mrec'
#print axioms interp_mrec_bind'
#print axioms interp_mrec'_as_interp_eq
#print axioms rec'_as_interp_eq
#print axioms interp_recursive'_call_eq
#print axioms ITreeToTranslate_bind
#print axioms repeat_call_guard
#print axioms read_not_strong

end DimSumTest.ITree
