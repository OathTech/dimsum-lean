/-
DimSum, dimsum/itree/events.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import Iris.Std.TC
public import DimSum.ITree.Upstream
public import DimSum.ITree.Adapter.Shallow
import DimSum.Universes
import DimSum.Spec

/-! State, choice and visible events, translation and shrinking. -/

@[expose] public section

namespace DimSum

open ITree Iris.Std
universe b e u v w r s t
variable {E : Type b → Type v} {F : Type b → Type w} {EV : Type e} {S : Type b} {R : Type r}

section StateEvents

@[rocq_alias dimsum.core.itree.events.stateE]
inductive stateE (S : Type b) : Type b → Type b where
  | EGetState : stateE S S
  | ESetState (x : S) : stateE S PUnit
  | EYield : stateE S PUnit

attribute [rocq_alias dimsum.core.itree.events.EGetState] stateE.EGetState
attribute [rocq_alias dimsum.core.itree.events.ESetState] stateE.ESetState
attribute [rocq_alias dimsum.core.itree.events.EYield] stateE.EYield
export stateE (EGetState ESetState EYield)

@[rocq_alias dimsum.core.itree.events.get_state]
def get_state [stateE S -< E] : itree E S := send EGetState

@[rocq_alias dimsum.core.itree.events.set_state]
def set_state [stateE S -< E] (s : S) : itree E PUnit.{b+1} := send (ESetState s)

@[rocq_alias dimsum.core.itree.events.yield]
def yield [stateE S -< E] : itree E PUnit.{b+1} := send (EYield (S := S))

@[rocq_alias dimsum.core.itree.events.modify_state]
def modify_state [stateE S -< E] (f : S → S) : itree E PUnit.{b+1} :=
  ITree.bind get_state fun s => set_state (f s)

variable (E F S)

@[rocq_alias dimsum.core.itree.events.ITreeToTranslate_get_state]
instance ITreeToTranslate_get_state
    [h₁ : stateE S -< E] (hin : E -< F) [h₂ : stateE S -< F]
    [he : TCEq (h₂.resum S) (fun e => hin.resum S (h₁.resum S e))] :
    ITreeToTranslate (get_state (E := F) (S := S)) hin (get_state (E := E) (S := S)) :=
  ITreeToTranslate_trigger S _ E F EGetState hin h₁ h₂ (congrFun he.to_eq _)

@[rocq_alias dimsum.core.itree.events.ITreeToTranslate_set_state]
instance ITreeToTranslate_set_state (x : S)
    [h₁ : stateE S -< E] (hin : E -< F) [h₂ : stateE S -< F]
    [he : TCEq (h₂.resum PUnit) (fun e => hin.resum PUnit (h₁.resum PUnit e))] :
    ITreeToTranslate (set_state (E := F) x) hin (set_state (E := E) x) :=
  ITreeToTranslate_trigger PUnit _ E F (ESetState x) hin h₁ h₂ (congrFun he.to_eq _)

@[rocq_alias dimsum.core.itree.events.ITreeToTranslate_yield]
instance ITreeToTranslate_yield
    [h₁ : stateE S -< E] (hin : E -< F) [h₂ : stateE S -< F]
    [he : TCEq (h₂.resum PUnit) (fun e => hin.resum PUnit (h₁.resum PUnit e))] :
    ITreeToTranslate (yield (E := F) (S := S)) hin (yield (E := E) (S := S)) :=
  ITreeToTranslate_trigger PUnit _ E F EYield hin h₁ h₂ (congrFun he.to_eq _)

@[rocq_alias dimsum.core.itree.events.ITreeToTranslate_modify_state]
instance ITreeToTranslate_modify_state (f : S → S)
    [h₁ : stateE S -< E] (hin : E -< F) [h₂ : stateE S -< F]
    [he : ∀ X, TCEq (h₂.resum X) (fun e => hin.resum X (h₁.resum X e))] :
    ITreeToTranslate (modify_state f) hin (modify_state f) := by
  unfold modify_state
  infer_instance

end StateEvents

section ChoiceEvents

@[rocq_alias dimsum.core.itree.events.choiceE]
inductive choiceE : Type b → Type (b+1) where
  | EDemonic (X : Type b) : choiceE X
  | EAngelic (X : Type b) : choiceE X

attribute [rocq_alias dimsum.core.itree.events.EDemonic] choiceE.EDemonic
attribute [rocq_alias dimsum.core.itree.events.EAngelic] choiceE.EAngelic
export choiceE (EDemonic EAngelic)

@[rocq_alias dimsum.core.itree.events.angelic]
def angelic [choiceE -< E] (T : Type b) : itree E T := send (EAngelic T)

@[rocq_alias dimsum.core.itree.events.demonic]
def demonic [choiceE -< E] (T : Type b) : itree E T := send (EDemonic T)

@[rocq_alias dimsum.core.itree.events.assume]
def assume [choiceE -< E] (P : Prop) : itree E PUnit.{b+1} :=
  ITree.bind (angelic (ULift.{b} (PLift P))) fun _ => Ret .unit

@[rocq_alias dimsum.core.itree.events.assert]
def assert [choiceE -< E] (P : Prop) : itree E PUnit.{b+1} :=
  ITree.bind (demonic (ULift.{b} (PLift P))) fun _ => Ret .unit

@[rocq_alias dimsum.core.itree.events.UB]
def UB [choiceE -< E] : itree E R :=
  ITree.bind (angelic PEmpty) fun x => nomatch x

@[rocq_alias dimsum.core.itree.events.NB]
def NB [choiceE -< E] : itree E R :=
  ITree.bind (demonic PEmpty) fun x => nomatch x

@[rocq_alias dimsum.core.itree.events.assume_option]
def assume_option [choiceE -< E] : Option R → itree E R
  | some x => Ret x
  | none => UB

@[rocq_alias dimsum.core.itree.events.assert_option]
def assert_option [choiceE -< E] : Option R → itree E R
  | some x => Ret x
  | none => NB

scoped postfix:80 " ?ᵢ" => assume_option
scoped postfix:80 " !ᵢ" => assert_option

@[rocq_alias dimsum.core.itree.events.demonic_non_empty]
def demonic_non_empty {T : Type b} [choiceE -< E] (P : T → Prop) : itree E T :=
  ITree.bind (assume (∃ x, P x)) fun _ =>
  ITree.bind (demonic T) fun x =>
  ITree.bind (assert (P x)) fun _ => Ret x

variable (E F R)

@[rocq_alias dimsum.core.itree.events.ITreeToTranslate_angelic]
instance ITreeToTranslate_angelic (T : Type b)
    [h₁ : choiceE -< E] (hin : E -< F) [h₂ : choiceE -< F]
    [he : TCEq (h₂.resum T) (fun e => hin.resum T (h₁.resum T e))] :
    ITreeToTranslate (angelic (E := F) T) hin (angelic (E := E) T) :=
  ITreeToTranslate_trigger T _ E F (EAngelic T) hin h₁ h₂ (congrFun he.to_eq _)

@[rocq_alias dimsum.core.itree.events.ITreeToTranslate_demonic]
instance ITreeToTranslate_demonic (T : Type b)
    [h₁ : choiceE -< E] (hin : E -< F) [h₂ : choiceE -< F]
    [he : TCEq (h₂.resum T) (fun e => hin.resum T (h₁.resum T e))] :
    ITreeToTranslate (demonic (E := F) T) hin (demonic (E := E) T) :=
  ITreeToTranslate_trigger T _ E F (EDemonic T) hin h₁ h₂ (congrFun he.to_eq _)

@[rocq_alias dimsum.core.itree.events.ITreeToTranslate_assume]
instance ITreeToTranslate_assume (P : Prop)
    [h₁ : choiceE -< E] (hin : E -< F) [h₂ : choiceE -< F]
    [he : TCEq (h₂.resum (ULift.{b} (PLift P))) (fun e => hin.resum (ULift.{b} (PLift P)) (h₁.resum (ULift.{b} (PLift P)) e))] :
    ITreeToTranslate (assume (E := F) P) hin (assume (E := E) P) := by
  unfold assume
  infer_instance

@[rocq_alias dimsum.core.itree.events.ITreeToTranslate_assert]
instance ITreeToTranslate_assert (P : Prop)
    [h₁ : choiceE -< E] (hin : E -< F) [h₂ : choiceE -< F]
    [he : TCEq (h₂.resum (ULift.{b} (PLift P))) (fun e => hin.resum (ULift.{b} (PLift P)) (h₁.resum (ULift.{b} (PLift P)) e))] :
    ITreeToTranslate (assert (E := F) P) hin (assert (E := E) P) := by
  unfold assert
  infer_instance

@[rocq_alias dimsum.core.itree.events.ITreeToTranslate_UB]
instance ITreeToTranslate_UB (R : Type r)
    [h₁ : choiceE -< E] (hin : E -< F) [h₂ : choiceE -< F]
    [he : TCEq (h₂.resum PEmpty) (fun e => hin.resum PEmpty (h₁.resum PEmpty e))] :
    ITreeToTranslate (UB (E := F) (R := R)) hin (UB (E := E) (R := R)) := by
  unfold UB
  exact ITreeToTranslate_bind PEmpty R E F hin _ _ _ _ (hk := fun x => nomatch x)

@[rocq_alias dimsum.core.itree.events.ITreeToTranslate_NB]
instance ITreeToTranslate_NB (R : Type r)
    [h₁ : choiceE -< E] (hin : E -< F) [h₂ : choiceE -< F]
    [he : TCEq (h₂.resum PEmpty) (fun e => hin.resum PEmpty (h₁.resum PEmpty e))] :
    ITreeToTranslate (NB (E := F) (R := R)) hin (NB (E := E) (R := R)) := by
  unfold NB
  exact ITreeToTranslate_bind PEmpty R E F hin _ _ _ _ (hk := fun x => nomatch x)

@[rocq_alias dimsum.core.itree.events.ITreeToTranslate_assume_option]
instance ITreeToTranslate_assume_option (o : Option R)
    [h₁ : choiceE -< E] (hin : E -< F) [h₂ : choiceE -< F]
    [he : TCEq (h₂.resum PEmpty) (fun e => hin.resum PEmpty (h₁.resum PEmpty e))] :
    ITreeToTranslate (assume_option (E := F) o) hin (assume_option (E := E) o) := by
  cases o <;> unfold assume_option <;> infer_instance

@[rocq_alias dimsum.core.itree.events.ITreeToTranslate_assert_option]
instance ITreeToTranslate_assert_option (o : Option R)
    [h₁ : choiceE -< E] (hin : E -< F) [h₂ : choiceE -< F]
    [he : TCEq (h₂.resum PEmpty) (fun e => hin.resum PEmpty (h₁.resum PEmpty e))] :
    ITreeToTranslate (assert_option (E := F) o) hin (assert_option (E := E) o) := by
  cases o <;> unfold assert_option <;> infer_instance

@[rocq_alias dimsum.core.itree.events.ITreeToTranslate_demonic_non_empty]
instance ITreeToTranslate_demonic_non_empty (T : Type b) (P : T → Prop)
    [h₁ : choiceE -< E] (hin : E -< F) [h₂ : choiceE -< F]
    [he : ∀ X, TCEq (h₂.resum X) (fun e => hin.resum X (h₁.resum X e))] :
    ITreeToTranslate (demonic_non_empty P) hin (demonic_non_empty P) := by
  unfold demonic_non_empty
  infer_instance

end ChoiceEvents

@[rocq_alias dimsum.core.itree.events.visibleE]
inductive visibleE (EV : Type e) : Type b → Type e where
  | EVisible (e : EV) : visibleE EV PUnit

attribute [rocq_alias dimsum.core.itree.events.EVisible] visibleE.EVisible
export visibleE (EVisible)

@[rocq_alias dimsum.core.itree.events.visible]
def visible [visibleE EV -< E] (e : EV) : itree E PUnit.{b+1} := send (EVisible e)

@[rocq_alias dimsum.core.itree.events.ITreeToTranslate_visible]
instance ITreeToTranslate_visible (EV : Type e) (E : Type b → Type v) (F : Type b → Type w) (e : EV)
    [h₁ : visibleE EV -< E] (hin : E -< F) [h₂ : visibleE EV -< F]
    [he : TCEq (h₂.resum PUnit) (fun e => hin.resum PUnit (h₁.resum PUnit e))] :
    ITreeToTranslate (visible (E := F) e) hin (visible (E := E) e) :=
  ITreeToTranslate_trigger PUnit _ E F (EVisible e) hin h₁ h₂ (congrFun he.to_eq _)

@[rocq_alias dimsum.core.itree.events.moduleE]
abbrev moduleE (EV : Type e) (S : Type b) := choiceE +' visibleE EV +' stateE S

section moduleE_eq_itree_inv

def moduleE_eq_itree_view : itree' (moduleE EV S) R → itree' (moduleE EV S) R → Prop
  | RetF x, RetF y => x = y
  | TauF x, TauF y => x ≅ y
  | VisF (inl1 (EDemonic _)) k, VisF (inl1 (EDemonic _)) l =>
      ∃ p, pweqeq (eq_itree Eq) p k l
  | VisF (inl1 (EAngelic _)) k, VisF (inl1 (EAngelic _)) l =>
      ∃ p, pweqeq (eq_itree Eq) p k l
  | VisF (inr1 (inl1 (EVisible e))) k, VisF (inr1 (inl1 (EVisible f))) l =>
      e = f ∧ k .unit ≅ l .unit
  | VisF (inr1 (inr1 EGetState)) k, VisF (inr1 (inr1 EGetState)) l => ∀ s, k s ≅ l s
  | VisF (inr1 (inr1 (ESetState s))) k, VisF (inr1 (inr1 (ESetState t))) l =>
      s = t ∧ k .unit ≅ l .unit
  | VisF (inr1 (inr1 EYield)) k, VisF (inr1 (inr1 EYield)) l => k .unit ≅ l .unit
  | _, _ => False

@[rocq_alias dimsum.core.itree.events.moduleE_eq_itree_]
abbrev moduleE_eq_itree_ (x y : itree (moduleE EV S) R) :=
  moduleE_eq_itree_view (observe x) (observe y)

@[rocq_alias dimsum.core.itree.events.moduleE_eq_itree_inv]
theorem moduleE_eq_itree_inv (t₁ t₂ : itree (moduleE EV S) R) (h : t₁ ≅ t₂) :
    moduleE_eq_itree_ t₁ t₂ := by
  have hv := eqit_inv h
  unfold moduleE_eq_itree_
  generalize observe t₁ = p, observe t₂ = q at hv ⊢
  cases p <;> cases q <;> simp only [eqitView, Bool.false_eq_true, ↓reduceIte] at hv
  · exact hv
  · exact hv
  · obtain ⟨rfl,he,hk⟩ := hv
    simp only [eqeq,pweqeq] at he hk
    cases he
    rename_i X e k l
    rcases e with (⟨X⟩ | ⟨X⟩) | (⟨e⟩ | (_ | ⟨s⟩ | _))
    · exact ⟨rfl,hk⟩
    · exact ⟨rfl,hk⟩
    · cases e; exact ⟨rfl,hk .unit⟩
    · exact hk
    · exact ⟨rfl,hk .unit⟩
    · exact hk .unit

end moduleE_eq_itree_inv

section Shrinking

/-- A reply in the source family, with a map to the original response type. -/
def EventReply (D : Type u → Type v) (X : Type u) := Σ Y, D Y × (Y → X)

@[rocq_alias dimsum.core.itree.events.ShrinkEvents]
class ShrinkEvents.{i,j,k,l} (E : Type i → Type j) where
  MkShrinkEvents ::
  small_events : Type k → Type l
  small_events_to_type (T : Type i) : E T → Type k
  small_events_to_event (T : Type i) (e : E T) : small_events (small_events_to_type T e)
  small_events_to_back (T : Type i) (e : E T) : small_events_to_type T e → T
  small_events_from_type (T : Type k) : small_events T → Type i
  small_events_from_event (T : Type k) (e : small_events T) : E (small_events_from_type T e)
  small_events_from_back (T : Type k) (e : small_events T) : small_events_from_type T e → T
  small_events_roundtrip (T : Type i) (e : E T) :
    (⟨_,small_events_from_event _ (small_events_to_event T e),
      small_events_to_back T e ∘ small_events_from_back _ (small_events_to_event T e)⟩ :
        EventReply E T) = ⟨T,e,id⟩

attribute [rocq_alias dimsum.core.itree.events.MkShrinkEvents] ShrinkEvents.MkShrinkEvents
attribute [rocq_alias dimsum.core.itree.events.small_events] ShrinkEvents.small_events
attribute [rocq_alias dimsum.core.itree.events.small_events_to_type] ShrinkEvents.small_events_to_type
attribute [rocq_alias dimsum.core.itree.events.small_events_to_event] ShrinkEvents.small_events_to_event
attribute [rocq_alias dimsum.core.itree.events.small_events_to_back] ShrinkEvents.small_events_to_back
attribute [rocq_alias dimsum.core.itree.events.small_events_from_event] ShrinkEvents.small_events_from_event
export ShrinkEvents (MkShrinkEvents small_events_to_type small_events_to_event small_events_to_back small_events_from_event)
export ShrinkEvents (small_events_from_type small_events_from_back small_events_roundtrip)

abbrev small_events (D : Type u → Type v) [ShrinkEvents.{u,v,b,w} D] :=
  ShrinkEvents.small_events (E := D)

@[rocq_alias dimsum.core.itree.events.small_events_eq]
theorem small_events_eq {D : Type u → Type v} [ShrinkEvents.{u,v,b,w} D]
    {X : Type u} {Y : Type r} {Z : Sort s}
    (f : ∀ T, D T → (T → Y) → Z) (e : D X) (k : X → Y) :
    f _ (small_events_from_event (E := D) _ (small_events_to_event (E := D) X e))
      (fun x => k (small_events_to_back (E := D) X e
        (small_events_from_back (E := D) _ (small_events_to_event (E := D) X e) x))) = f X e k :=
  congrArg (fun p : EventReply D X => f p.1 p.2.1 (k ∘ p.2.2)) (small_events_roundtrip (E := D) X e)

@[rocq_alias dimsum.core.itree.events.stateE_shrink]
inductive stateE_shrink (S : Type b) : Type b → Type (b+1) where
  | EGetState_shrink : stateE_shrink S S
  | ESetState_shrink (x : S) : stateE_shrink S PUnit
  | EYield_shrink : stateE_shrink S PUnit

attribute [rocq_alias dimsum.core.itree.events.EGetState_shrink] stateE_shrink.EGetState_shrink
attribute [rocq_alias dimsum.core.itree.events.ESetState_shrink] stateE_shrink.ESetState_shrink
attribute [rocq_alias dimsum.core.itree.events.EYield_shrink] stateE_shrink.EYield_shrink
export stateE_shrink (EGetState_shrink ESetState_shrink EYield_shrink)

@[instance, rocq_alias dimsum.core.itree.events.shrink_stateE]
opaque shrink_stateE (S : Type b) : ShrinkEvents (stateE S) := {
  small_events := stateE_shrink S
  small_events_to_type T _ := T
  small_events_to_event _ e := match e with
    | EGetState => EGetState_shrink
    | ESetState s => ESetState_shrink s
    | EYield => EYield_shrink
  small_events_to_back _ _ := id
  small_events_from_type T _ := T
  small_events_from_event _ e := match e with
    | EGetState_shrink => EGetState
    | ESetState_shrink s => ESetState s
    | EYield_shrink => EYield
  small_events_from_back _ _ := id
  small_events_roundtrip _ e := by cases e <;> rfl
}

@[rocq_alias dimsum.core.itree.events.choiceE_shrink]
inductive choiceE_shrink : Type b → Type (b+1) where
  | EDemonic_shrink (X : Type b) : choiceE_shrink X
  | EAngelic_shrink (X : Type b) : choiceE_shrink X

attribute [rocq_alias dimsum.core.itree.events.EDemonic_shrink] choiceE_shrink.EDemonic_shrink
attribute [rocq_alias dimsum.core.itree.events.EAngelic_shrink] choiceE_shrink.EAngelic_shrink
export choiceE_shrink (EDemonic_shrink EAngelic_shrink)

@[instance, rocq_alias dimsum.core.itree.events.shrink_choiceE]
opaque shrink_choiceE : ShrinkEvents choiceE.{b} := {
  small_events := choiceE_shrink
  small_events_to_type T _ := T
  small_events_to_event _ e := match e with
    | EDemonic _ => EDemonic_shrink _
    | EAngelic _ => EAngelic_shrink _
  small_events_to_back _ _ := id
  small_events_from_type T _ := T
  small_events_from_event _ e := match e with
    | EDemonic_shrink _ => EDemonic _
    | EAngelic_shrink _ => EAngelic _
  small_events_from_back _ _ := id
  small_events_roundtrip _ e := by cases e <;> rfl
}

@[rocq_alias dimsum.core.itree.events.visibleE_shrink]
inductive visibleE_shrink (EV : Type e) : Type b → Type (max (b+1) e) where
  | EVisible_shrink (e : EV) : visibleE_shrink EV PUnit

attribute [rocq_alias dimsum.core.itree.events.EVisible_shrink] visibleE_shrink.EVisible_shrink
export visibleE_shrink (EVisible_shrink)

@[instance, rocq_alias dimsum.core.itree.events.shrink_visibleE]
opaque shrink_visibleE (EV : Type e) : ShrinkEvents (visibleE.{b,e} EV) := {
  small_events := visibleE_shrink EV
  small_events_to_type T _ := T
  small_events_to_event _ e := match e with
    | EVisible e => EVisible_shrink e
  small_events_to_back _ _ := id
  small_events_from_type T _ := T
  small_events_from_event _ e := match e with
    | EVisible_shrink e => EVisible e
  small_events_from_back _ _ := id
  small_events_roundtrip _ e := by cases e; rfl
}

@[rocq_alias dimsum.core.itree.events.sum1_shrink]
inductive sum1_shrink (E₁ : Type b → Type v) (E₂ : Type b → Type w) (X : Type b) where
  | inl1_shrink (e : E₁ X)
  | inr1_shrink (e : E₂ X)

attribute [rocq_alias dimsum.core.itree.events.inl1_shrink] sum1_shrink.inl1_shrink
attribute [rocq_alias dimsum.core.itree.events.inr1_shrink] sum1_shrink.inr1_shrink
export sum1_shrink (inl1_shrink inr1_shrink)

@[instance, rocq_alias dimsum.core.itree.events.shrink_sumE]
opaque shrink_sumE (E₁ : Type u → Type v) (E₂ : Type u → Type w)
    [ShrinkEvents.{u,v,b,r} E₁] [ShrinkEvents.{u,w,b,s} E₂] :
    ShrinkEvents.{u,max v w,b,max r s} (E₁ +' E₂) := {
  small_events := sum1_shrink (small_events E₁) (small_events E₂)
  small_events_to_type T e := match e with
    | inl1 e => small_events_to_type T e
    | inr1 e => small_events_to_type T e
  small_events_to_event T e := by
    cases e with
    | inl1 e => exact inl1_shrink (small_events_to_event T e)
    | inr1 e => exact inr1_shrink (small_events_to_event T e)
  small_events_to_back T e := by
    cases e with
    | inl1 e => exact small_events_to_back T e
    | inr1 e => exact small_events_to_back T e
  small_events_from_type T e := match e with
    | inl1_shrink e => small_events_from_type (E := E₁) T e
    | inr1_shrink e => small_events_from_type (E := E₂) T e
  small_events_from_event T e := by
    cases e with
    | inl1_shrink e => exact inl1 (small_events_from_event (E := E₁) T e)
    | inr1_shrink e => exact inr1 (small_events_from_event (E := E₂) T e)
  small_events_from_back T e := by
    cases e with
    | inl1_shrink e => exact small_events_from_back (E := E₁) T e
    | inr1_shrink e => exact small_events_from_back (E := E₂) T e
  small_events_roundtrip T e := by
    cases e with
    | inl1 e =>
      exact congrArg (fun p : EventReply E₁ T => (⟨p.1,inl1 p.2.1,p.2.2⟩ : EventReply (E₁ +' E₂) T))
        (small_events_roundtrip T e)
    | inr1 e =>
      exact congrArg (fun p : EventReply E₂ T => (⟨p.1,inr1 p.2.1,p.2.2⟩ : EventReply (E₁ +' E₂) T))
        (small_events_roundtrip T e)
}

end Shrinking

@[rocq_alias dimsum.core.itree.events.step]
def step : itree (moduleE Nat Nat) Unit :=
  ITree.bind (demonic Nat) fun _ =>
  ITree.bind (angelic Nat) fun n =>
  ITree.bind (set_state n) fun _ =>
  ITree.bind (get_state (S := Nat)) fun _ =>
  ITree.bind (yield (S := Nat)) fun _ =>
  ITree.bind (angelic (Nat × Nat)) fun (_, _) =>
  ITree.bind ((some 10) ?ᵢ) fun _ =>
  ITree.bind ((none : Option Nat) !ᵢ) fun _ =>
  ITree.bind ((some 10) ?ᵢ) fun x =>
  ITree.bind ((none : Option Nat) !ᵢ) fun _ =>
  ITree.bind (UB (R := Empty)) fun _ =>
  ITree.bind (NB (R := Empty)) fun _ =>
  ITree.bind (visible x) fun _ => Ret ()

end DimSum
