/-
DimSum, dimsum/dem_module.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.Module

/-! Demonic choice, undefined behavior and the embedding into ordinary modules. -/

@[expose] public section

namespace DimSum

universe s e
variable {EV : Type e}

@[rocq_alias dimsum.core.dem_module.dem_event]
inductive DemEvent (EV : Type e) where
  | DUb
  | DVis (e : EV)

attribute [rocq_alias dimsum.core.dem_module.DUb] DemEvent.DUb
attribute [rocq_alias dimsum.core.dem_module.DVis] DemEvent.DVis
export DemEvent (DUb DVis)

@[rocq_alias dimsum.core.dem_module.dem_mod_trans]
structure DemModTrans (EV : Type e) where
  dem_state : Type s
  dem_step : dem_state → Option EV → dem_state → Prop
  dem_is_ub : dem_state → Prop

attribute [rocq_alias dimsum.core.dem_module.Build_dem_mod_trans] DemModTrans.mk
attribute [rocq_alias dimsum.core.dem_module.dem_state] DemModTrans.dem_state
attribute [rocq_alias dimsum.core.dem_module.dem_step] DemModTrans.dem_step
attribute [rocq_alias dimsum.core.dem_module.dem_is_ub] DemModTrans.dem_is_ub
export DemModTrans (dem_state dem_step dem_is_ub)

@[rocq_alias dimsum.core.dem_module.dem_has_trace]
inductive dem_has_trace (m : DemModTrans EV) :
    m.dem_state → List (DemEvent EV) → (m.dem_state → Prop) → Prop where
  | DTraceEnd {x} {P : m.dem_state → Prop} :
      P x → dem_has_trace m x [] P
  | DTraceStep {x y P κ xs} :
      m.dem_step x κ y → dem_has_trace m y xs P →
      dem_has_trace m x ((DVis <$> κ).toList ++ xs) P
  | DTraceUb {x xs P} :
      m.dem_is_ub x → dem_has_trace m x xs P

attribute [rocq_alias dimsum.core.dem_module.DTraceEnd] dem_has_trace.DTraceEnd
attribute [rocq_alias dimsum.core.dem_module.DTraceStep] dem_has_trace.DTraceStep
attribute [rocq_alias dimsum.core.dem_module.DTraceUb] dem_has_trace.DTraceUb
export dem_has_trace (DTraceEnd DTraceStep DTraceUb)

scoped notation:70 x:71 " ~{" m ", " xs "}~>ₘ " P:71 => dem_has_trace m x xs P

@[rocq_alias dimsum.core.dem_module.dem_has_trace_proper]
theorem dem_has_trace_proper (m : DemModTrans EV)
    (x y : m.dem_state) (he : x = y) (xs ys : List (DemEvent EV)) (hs : xs = ys)
    (P Q : m.dem_state → Prop) (hp : ∀ z, P z → Q z) :
    x ~{m, xs}~>ₘ P → y ~{m, ys}~>ₘ Q := by
  subst y ys
  intro ht
  induction ht generalizing Q with
  | DTraceEnd h => exact DTraceEnd (hp _ h)
  | DTraceStep h _ ih => exact DTraceStep h (ih Q hp)
  | DTraceUb h => exact DTraceUb h

@[rocq_alias dimsum.core.dem_module.dem_has_trace_mono]
theorem dem_has_trace_mono (m : DemModTrans EV) (x : m.dem_state)
    (P P' : m.dem_state → Prop) (xs : List (DemEvent EV)) :
    x ~{m, xs}~>ₘ P' → (∀ z, P' z → P z) → x ~{m, xs}~>ₘ P :=
  fun h hp => dem_has_trace_proper m x x rfl xs xs rfl P' P hp h

@[rocq_alias dimsum.core.dem_module.DTraceEnd']
theorem DTraceEnd' (m : DemModTrans EV) (x : m.dem_state) : x ~{m, []}~>ₘ (x = ·) :=
  DTraceEnd rfl

@[rocq_alias dimsum.core.dem_module.DTraceStepNone]
theorem DTraceStepNone (xs : List (DemEvent EV)) (m : DemModTrans EV)
    (y x : m.dem_state) (P : m.dem_state → Prop) :
    m.dem_step x none y → y ~{m, xs}~>ₘ P → x ~{m, xs}~>ₘ P :=
  fun h ht => DTraceStep h ht

@[rocq_alias dimsum.core.dem_module.DTraceStepSome]
theorem DTraceStepSome (xs : List (DemEvent EV)) (m : DemModTrans EV)
    (y x : m.dem_state) (P : m.dem_state → Prop) (κ : EV) :
    m.dem_step x (some κ) y → y ~{m, xs}~>ₘ P → x ~{m, DVis κ :: xs}~>ₘ P :=
  fun h ht => DTraceStep h ht

@[rocq_alias dimsum.core.dem_module.DTraceStep']
theorem DTraceStep' (xs xs' : List (DemEvent EV)) (m : DemModTrans EV)
    (y x : m.dem_state) (P : m.dem_state → Prop) (κ : Option EV) :
    m.dem_step x κ y → xs = (DVis <$> κ).toList ++ xs' →
    y ~{m, xs'}~>ₘ P → x ~{m, xs}~>ₘ P := by
  rintro h rfl ht
  exact DTraceStep h ht

@[rocq_alias dimsum.core.dem_module.dem_has_trace_trans]
theorem dem_has_trace_trans (xs ys : List (DemEvent EV)) (m : DemModTrans EV)
    (x : m.dem_state) (P Q : m.dem_state → Prop) :
    x ~{m, xs}~>ₘ P → (∀ y, P y → y ~{m, ys}~>ₘ Q) → x ~{m, xs ++ ys}~>ₘ Q := by
  intro ht
  induction ht with
  | DTraceEnd h => exact fun hc => hc _ h
  | DTraceStep h _ ih =>
    rw [List.append_assoc]
    exact fun hc => DTraceStep h (ih hc)
  | DTraceUb h => exact fun _ => DTraceUb h

@[rocq_alias dimsum.core.dem_module.dem_has_trace_trans']
theorem dem_has_trace_trans' (xs ys : List (DemEvent EV)) (m : DemModTrans EV)
    (x : m.dem_state) (Q : m.dem_state → Prop) :
    x ~{m, xs}~>ₘ (fun y => y ~{m, ys}~>ₘ Q) → x ~{m, xs ++ ys}~>ₘ Q :=
  fun h => dem_has_trace_trans xs ys m x _ Q h (fun _ => id)

@[rocq_alias dimsum.core.dem_module.dem_has_trace_add_empty]
theorem dem_has_trace_add_empty (xs : List (DemEvent EV)) (m : DemModTrans EV)
    (x : m.dem_state) (P : m.dem_state → Prop) :
    x ~{m, xs ++ []}~>ₘ P → x ~{m, xs}~>ₘ P := by
  rw [List.append_nil]
  exact id

@[rocq_alias dimsum.core.dem_module.dem_has_trace_inv]
theorem dem_has_trace_inv (xs : List (DemEvent EV)) (m : DemModTrans EV)
    (x : m.dem_state) (P : m.dem_state → Prop) :
    x ~{m, xs}~>ₘ P → ∃ y, x ~{m, xs}~>ₘ (y = ·) ∧ (m.dem_is_ub y ∨ P y) := by
  intro ht
  induction ht with
  | DTraceEnd h => exact ⟨_,DTraceEnd rfl,.inr h⟩
  | DTraceStep h _ ih =>
    obtain ⟨z,hz,hp⟩ := ih
    exact ⟨z,DTraceStep h hz,hp⟩
  | DTraceUb h => exact ⟨_,DTraceUb h,.inl h⟩

@[rocq_alias dimsum.core.dem_module.dem_has_trace_ub_inv]
theorem dem_has_trace_ub_inv (xs : List (DemEvent EV)) (m : DemModTrans EV)
    (x : m.dem_state) (P : m.dem_state → Prop) :
    x ~{m, DUb :: xs}~>ₘ P → x ~{m, []}~>ₘ (fun _ => False) := by
  intro ht
  generalize he : DUb :: xs = ys at ht
  induction ht with
  | DTraceEnd => cases he
  | @DTraceStep x y P k ys h _ ih =>
    cases k with
    | some _ => cases he
    | none => exact DTraceStepNone [] m y x _ h (ih he)
  | DTraceUb h => exact DTraceUb h

@[rocq_alias dimsum.core.dem_module.dem_has_trace_cons_inv]
theorem dem_has_trace_cons_inv (xs : List (DemEvent EV)) (κ : EV) (m : DemModTrans EV)
    (x : m.dem_state) (P : m.dem_state → Prop) :
    x ~{m, DVis κ :: xs}~>ₘ P →
    x ~{m, []}~>ₘ (fun y => ∃ z, m.dem_step y (some κ) z ∧ z ~{m, xs}~>ₘ P) := by
  intro ht
  generalize he : DVis κ :: xs = ys at ht
  induction ht with
  | DTraceEnd => cases he
  | @DTraceStep x y P k ys h ht ih =>
    cases k with
    | some a =>
      cases he
      exact DTraceEnd ⟨y,h,ht⟩
    | none => exact DTraceStepNone [] m y x _ h (ih he)
  | DTraceUb h => exact DTraceUb h

@[rocq_alias dimsum.core.dem_module.dem_has_trace_app_inv]
theorem dem_has_trace_app_inv (xs ys : List (DemEvent EV)) (m : DemModTrans EV)
    (x : m.dem_state) (P : m.dem_state → Prop) :
    x ~{m, xs ++ ys}~>ₘ P → x ~{m, xs}~>ₘ (fun y => y ~{m, ys}~>ₘ P) := by
  induction xs generalizing x with
  | nil => exact fun h => DTraceEnd h
  | cons e xs ih =>
    intro ht
    cases e with
    | DUb =>
      exact dem_has_trace_trans [] (DUb :: xs) m x _ _ (dem_has_trace_ub_inv _ m x P ht)
        (fun _ h => False.elim h)
    | DVis a =>
      refine dem_has_trace_trans [] (DVis a :: xs) m x _ _ (dem_has_trace_cons_inv _ a m x P ht) ?_
      rintro u ⟨v,h,hv⟩
      exact DTraceStepSome xs m v u _ a h (ih v hv)

@[rocq_alias dimsum.core.dem_module.dem_has_trace_ub_app_inv]
theorem dem_has_trace_ub_app_inv (xs : List (DemEvent EV)) (m : DemModTrans EV)
    (x : m.dem_state) (P : m.dem_state → Prop) :
    x ~{m, xs ++ [DUb]}~>ₘ P → x ~{m, xs}~>ₘ (fun _ => False) := by
  intro ht
  have h := dem_has_trace_app_inv xs [DUb] m x P ht
  apply dem_has_trace_add_empty
  exact dem_has_trace_trans _ _ m x _ _ h (fun y => dem_has_trace_ub_inv [] m y P)

@[rocq_alias dimsum.core.dem_module.dem_ub_step]
inductive dem_ub_step (m : DemModTrans EV) :
    m.dem_state → Option EV → (m.dem_state → Prop) → Prop where
  | MStepStep {x κ y} : m.dem_step x κ y → dem_ub_step m x κ (· = y)
  | MStepUb {x} : m.dem_is_ub x → dem_ub_step m x none (fun _ => False)

attribute [rocq_alias dimsum.core.dem_module.MStepStep] dem_ub_step.MStepStep
attribute [rocq_alias dimsum.core.dem_module.MStepUb] dem_ub_step.MStepUb
export dem_ub_step (MStepStep MStepUb)

@[rocq_alias dimsum.core.dem_module.dem_mod_trans_to_mod_trans]
abbrev dem_mod_trans_to_mod_trans (m : DemModTrans EV) : ModTrans EV := ⟨dem_ub_step m⟩

instance : Coe (DemModTrans.{s,e} EV) (ModTrans.{s,e} EV) := ⟨dem_mod_trans_to_mod_trans⟩

@[rocq_alias dimsum.core.dem_module.dem_module]
structure DemModule (EV : Type e) where
  dem_trans : DemModTrans.{s,e} EV
  dem_init : dem_trans.dem_state

attribute [rocq_alias dimsum.core.dem_module.DMod] DemModule.mk
attribute [rocq_alias dimsum.core.dem_module.dem_trans] DemModule.dem_trans
attribute [rocq_alias dimsum.core.dem_module.dem_init] DemModule.dem_init
export DemModule (dem_trans dem_init)

@[rocq_alias dimsum.core.dem_module.dmod_to_mod]
abbrev dmod_to_mod (m : DemModule EV) : Module EV := ⟨m.dem_trans,m.dem_init⟩

instance : Coe (DemModule.{s,e} EV) (Module.{s,e} EV) := ⟨dmod_to_mod⟩

@[rocq_alias dimsum.core.dem_module.dem_refines]
structure dem_refines (mimpl mspec : DemModule EV) : Prop where
  dem_ref_subset (xs : List (DemEvent EV)) :
    mimpl.dem_init ~{mimpl.dem_trans, xs}~>ₘ (fun _ => True) →
    mspec.dem_init ~{mspec.dem_trans, xs}~>ₘ (fun _ => True)

attribute [rocq_alias dimsum.core.dem_module.Build_dem_refines] dem_refines.mk
attribute [rocq_alias dimsum.core.dem_module.dem_ref_subset] dem_refines.dem_ref_subset
export dem_refines (dem_ref_subset)

@[rocq_alias dimsum.core.dem_module.sqsubseteq_dem_refines]
instance sqsubseteq_dem_refines (EV : Type e) : SqSubsetEq (DemModule.{s,e} EV) := ⟨dem_refines⟩

@[rocq_alias dimsum.core.dem_module.dem_refines_equiv]
def dem_refines_equiv (m₁ m₂ : DemModule.{s,e} EV) : Prop := m₁ ⊑ m₂ ∧ m₂ ⊑ m₁

@[rocq_alias dimsum.core.dem_module.dem_safe]
def dem_safe (m : DemModule EV) (P : List (DemEvent EV) → Prop) : Prop :=
  ∀ xs, m.dem_init ~{m.dem_trans, xs}~>ₘ (fun _ => True) → P xs

@[rocq_alias dimsum.core.dem_module.dem_refines_preserves_safe]
theorem dem_refines_preserves_safe (EV : Type e) (mspec mimpl : DemModule.{s,e} EV)
    (P : List (DemEvent EV) → Prop) :
    dem_safe mspec P → mimpl ⊑ mspec → dem_safe mimpl P :=
  fun hs hr xs h => hs xs (dem_ref_subset hr xs h)

@[rocq_alias dimsum.core.dem_module.dem_refines_preorder]
instance dem_refines_preorder (EV : Type e) : @Std.IsPreorder (DemModule.{s,e} EV) ⟨dem_refines⟩ :=
  @Std.IsPreorder.mk (DemModule.{s,e} EV) ⟨dem_refines⟩ (fun _ => ⟨fun _ => id⟩)
    (fun _ _ _ h g => ⟨fun _ ht => g.dem_ref_subset _ (h.dem_ref_subset _ ht)⟩)

instance : Std.Refl (α := DemModule EV) dem_refines := ⟨(dem_refines_preorder EV).le_refl⟩
instance : Trans (α := DemModule EV) dem_refines dem_refines dem_refines :=
  ⟨(dem_refines_preorder EV).le_trans _ _ _⟩

theorem dem_refines.refl (m : DemModule EV) : dem_refines m m := Std.Refl.refl _
theorem dem_refines.trans {m₁ m₂ m₃ : DemModule.{s,e} EV} (h : dem_refines m₁ m₂) (g : dem_refines m₂ m₃) :
    dem_refines m₁ m₃ := Trans.trans h g

end DimSum
