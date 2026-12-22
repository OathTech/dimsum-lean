/-
DimSum, dimsum/refinement_examples.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.Module
public import DimSum.SRefines
public import DimSum.TRefines
public import DimSum.LRefines
import DimSum.Filter
import DimSum.Axioms

/-! Upstream examples comparing set, tree and linear refinement. -/

@[expose] public section

namespace DimSum

universe e

/-! ## Modules and their behaviors (7–243) -/

@[rocq_alias dimsum.core.refinement_examples.mod1_step]
inductive mod1_step : Nat → Option Nat → (Nat → Prop) → Prop where
  | T1S0 : mod1_step 0 (some 1) (· = 1)

attribute [rocq_alias dimsum.core.refinement_examples.T1S0] mod1_step.T1S0
export mod1_step (T1S0)

@[rocq_alias dimsum.core.refinement_examples.mod1_trans]
abbrev mod1_trans : ModTrans Nat := ⟨mod1_step⟩

@[rocq_alias dimsum.core.refinement_examples.mod1]
abbrev mod1 : Module Nat := ⟨mod1_trans,0⟩

@[rocq_alias dimsum.core.refinement_examples.mod1_straces]
theorem mod1_straces (K : List (Event Nat) → Prop) :
    0 ~{mod1_trans, K}~>ₛ (fun _ => True) ↔
    (K [] ∧ K [Nb]) ∨ (K [] ∧ K [Vis 1] ∧ K [Vis 1,Nb]) := by
  constructor
  · intro ht
    cases ht with
    | STraceEnd _ he => exact .inl he
    | STraceStep hs ht he =>
      cases hs
      cases ht 1 rfl with
      | STraceEnd _ hx => exact .inr ⟨he.1,he.2,hx.2⟩
      | STraceStep hs => cases hs
  · rintro (he | ⟨h,hv,hn⟩)
    · exact STraceEnd trivial he
    refine STraceStep T1S0 ?_ ⟨h,hv⟩
    rintro _ rfl
    exact STraceEnd trivial ⟨hv,hn⟩

@[rocq_alias dimsum.core.refinement_examples.mod1_ttraces]
theorem mod1_ttraces (xs : Trace Nat) :
    0 ~{mod1_trans, xs}~>ₜ - ↔
    tall Bool (fun b => if b then tnil else tcons 1 tnil) ⊆ xs := by
  constructor
  · intro ht
    refine subtrace_under_tall _ _ _ (thas_trace_inv _ _ _ _ ht) ?_
    rintro ys (⟨he,_⟩ | ⟨k,zs,Q,hs,ht,he⟩)
    · exact .all_l true he
    cases hs
    refine .all_l false (subtrace.trans (.cons ?_) he)
    refine subtrace_under_tall _ _ _ (thas_trace_inv _ _ _ _ (ht 1 rfl)) ?_
    rintro _ (⟨h,_⟩ | ⟨_,_,_,hs,_⟩)
    · exact h
    cases hs
  · intro he
    refine thas_trace_mono' _ _ _ _ (thas_trace_all _ _ _ _ ?_) he
    intro b
    cases b with
    | true => exact TTraceEnd trivial .nil
    | false =>
      refine TTraceStepSome _ _ _ _ _ _ T1S0 ?_
      rintro _ rfl
      exact TTraceEnd trivial .nil

@[rocq_alias dimsum.core.refinement_examples.mod2_step]
inductive mod2_step : Nat → Option Nat → (Nat → Prop) → Prop where
  | T2S0 : mod2_step 0 (some 1) (· = 1)
  | T2S1 : mod2_step 1 (some 2) (· = 2)

attribute [rocq_alias dimsum.core.refinement_examples.T2S0] mod2_step.T2S0
attribute [rocq_alias dimsum.core.refinement_examples.T2S1] mod2_step.T2S1
export mod2_step (T2S0 T2S1)

@[rocq_alias dimsum.core.refinement_examples.mod2_trans]
abbrev mod2_trans : ModTrans Nat := ⟨mod2_step⟩

@[rocq_alias dimsum.core.refinement_examples.mod2]
abbrev mod2 : Module Nat := ⟨mod2_trans,0⟩

@[rocq_alias dimsum.core.refinement_examples.mod2_straces]
theorem mod2_straces (K : List (Event Nat) → Prop) :
    0 ~{mod2_trans, K}~>ₛ (fun _ => True) ↔
      (K [] ∧ K [Nb]) ∨
      (K [] ∧ K [Vis 1] ∧ K [Vis 1,Nb]) ∨
      (K [] ∧ K [Vis 1] ∧ K [Vis 1,Vis 2] ∧ K [Vis 1,Vis 2,Nb]) := by
  constructor
  · intro ht
    cases ht with
    | STraceEnd _ he => exact .inl he
    | STraceStep hs ht he =>
      cases hs
      cases ht 1 rfl with
      | STraceEnd _ h => exact .inr (.inl ⟨he.1,he.2,h.2⟩)
      | STraceStep hs ht' h =>
        cases hs
        cases ht' 2 rfl with
        | STraceEnd _ h' => exact .inr (.inr ⟨he.1,he.2,h.2,h'.2⟩)
        | STraceStep hs => cases hs
  · rintro (he | ⟨h,hv,hn⟩ | ⟨h,hv,hv',hn⟩)
    · exact STraceEnd trivial he
    · refine STraceStep T2S0 ?_ ⟨h,hv⟩
      rintro _ rfl
      exact STraceEnd trivial ⟨hv,hn⟩
    · refine STraceStep T2S0 ?_ ⟨h,hv⟩
      rintro _ rfl
      refine STraceStep T2S1 ?_ ⟨hv,hv'⟩
      rintro _ rfl
      exact STraceEnd trivial ⟨hv',hn⟩

@[rocq_alias dimsum.core.refinement_examples.mod3_step]
inductive mod3_step : Nat → Option Nat → (Nat → Prop) → Prop where
  | T3S0 : mod3_step 0 (some 1) (· = 1)
  | T3S1 : mod3_step 1 (some 2) (· = 2)
  | T3S2 : mod3_step 1 (some 3) (· = 3)

attribute [rocq_alias dimsum.core.refinement_examples.T3S0] mod3_step.T3S0
attribute [rocq_alias dimsum.core.refinement_examples.T3S1] mod3_step.T3S1
attribute [rocq_alias dimsum.core.refinement_examples.T3S2] mod3_step.T3S2
export mod3_step (T3S0 T3S1 T3S2)

@[rocq_alias dimsum.core.refinement_examples.mod3_trans]
abbrev mod3_trans : ModTrans Nat := ⟨mod3_step⟩

@[rocq_alias dimsum.core.refinement_examples.mod3]
abbrev mod3 : Module Nat := ⟨mod3_trans,0⟩

@[rocq_alias dimsum.core.refinement_examples.mod3'_step]
inductive mod3'_step : Nat → Option Nat → (Nat → Prop) → Prop where
  | T3'S0 : mod3'_step 0 (some 3) (· = 1)

attribute [rocq_alias dimsum.core.refinement_examples.T3'S0] mod3'_step.T3'S0
export mod3'_step (T3'S0)

@[rocq_alias dimsum.core.refinement_examples.mod3'_trans]
abbrev mod3'_trans : ModTrans Nat := ⟨mod3'_step⟩

@[rocq_alias dimsum.core.refinement_examples.mod3']
abbrev mod3' : Module Nat := ⟨mod3'_trans,0⟩

@[rocq_alias dimsum.core.refinement_examples.mod3'_straces]
theorem mod3'_straces (K : List (Event Nat) → Prop) :
    0 ~{mod3'_trans, K}~>ₛ (fun _ => True) ↔
    (K [] ∧ K [Nb]) ∨ (K [] ∧ K [Vis 3] ∧ K [Vis 3,Nb]) := by
  constructor
  · intro ht
    cases ht with
    | STraceEnd _ he => exact .inl he
    | STraceStep hs ht he =>
      cases hs
      cases ht 1 rfl with
      | STraceEnd _ hx => exact .inr ⟨he.1,he.2,hx.2⟩
      | STraceStep hs => cases hs
  · rintro (he | ⟨h,hv,hn⟩)
    · exact STraceEnd trivial he
    refine STraceStep T3'S0 ?_ ⟨h,hv⟩
    rintro _ rfl
    exact STraceEnd trivial ⟨hv,hn⟩

@[rocq_alias dimsum.core.refinement_examples.mod1_ub_step]
inductive mod1_ub_step : Nat → Option Nat → (Nat → Prop) → Prop where
  | T1US0 : mod1_ub_step 0 (some 1) (· = 1)
  | T1US1 : mod1_ub_step 1 none (fun _ => False)

attribute [rocq_alias dimsum.core.refinement_examples.T1US0] mod1_ub_step.T1US0
attribute [rocq_alias dimsum.core.refinement_examples.T1US1] mod1_ub_step.T1US1
export mod1_ub_step (T1US0 T1US1)

@[rocq_alias dimsum.core.refinement_examples.mod1_ub_trans]
abbrev mod1_ub_trans : ModTrans Nat := ⟨mod1_ub_step⟩

@[rocq_alias dimsum.core.refinement_examples.mod1_ub]
abbrev mod1_ub : Module Nat := ⟨mod1_ub_trans,0⟩

@[rocq_alias dimsum.core.refinement_examples.mod1ub_straces]
theorem mod1ub_straces (K : List (Event Nat) → Prop) :
    0 ~{mod1_ub_trans, K}~>ₛ (fun _ => True) ↔ (K [] ∧ K [Nb]) ∨ (K [] ∧ K [Vis 1]) := by
  constructor
  · intro ht
    cases ht with
    | STraceEnd _ he => exact .inl he
    | STraceStep hs ht he =>
      cases hs
      cases ht 1 rfl with
      | STraceEnd _ => exact .inr he
      | STraceStep hs => cases hs; exact .inr he
  · rintro (he | ⟨h,hv⟩)
    · exact STraceEnd trivial he
    refine STraceStep T1US0 ?_ ⟨h,hv⟩
    rintro _ rfl
    exact STraceStep T1US1 (fun _ h => False.elim h) ⟨hv,hv⟩

@[rocq_alias dimsum.core.refinement_examples.mod_ub_step]
inductive mod_ub_step {EV : Type e} : Nat → Option EV → (Nat → Prop) → Prop where
  | TUS0 : mod_ub_step 0 none (fun _ => False)

attribute [rocq_alias dimsum.core.refinement_examples.TUS0] mod_ub_step.TUS0
export mod_ub_step (TUS0)

@[rocq_alias dimsum.core.refinement_examples.mod_ub_trans]
abbrev mod_ub_trans (EV : Type e) : ModTrans EV := ⟨mod_ub_step⟩

@[rocq_alias dimsum.core.refinement_examples.mod_ub]
abbrev mod_ub (EV : Type e) : Module EV := ⟨mod_ub_trans EV,0⟩

@[rocq_alias dimsum.core.refinement_examples.modub_straces]
theorem modub_straces (EV : Type e) (K : List (Event EV) → Prop) :
    0 ~{mod_ub_trans EV, K}~>ₛ (fun _ => True) ↔ K [] := by
  constructor
  · intro ht
    cases ht with
    | STraceEnd _ he | STraceStep _ _ he => exact he.1
  · exact fun h => STraceStep TUS0 (fun _ g => False.elim g) ⟨h,h⟩

@[rocq_alias dimsum.core.refinement_examples.mod_nb_step]
inductive mod_nb_step {EV : Type e} : Nat → Option EV → (Nat → Prop) → Prop where

@[rocq_alias dimsum.core.refinement_examples.mod_nb_trans]
abbrev mod_nb_trans (EV : Type e) : ModTrans EV := ⟨mod_nb_step⟩

@[rocq_alias dimsum.core.refinement_examples.mod_nb]
abbrev mod_nb (EV : Type e) : Module EV := ⟨mod_nb_trans EV,0⟩

@[rocq_alias dimsum.core.refinement_examples.modnb_straces]
theorem modnb_straces (EV : Type e) (K : List (Event EV) → Prop) :
    0 ~{mod_nb_trans EV, K}~>ₛ (fun _ => True) ↔ K [] ∧ K [Nb] := by
  constructor
  · intro ht
    cases ht with
    | STraceEnd _ he => exact he
    | STraceStep hs => cases hs
  · exact STraceEnd trivial

@[rocq_alias dimsum.core.refinement_examples.mod12_ang_step]
inductive mod12_ang_step : Nat → Option Nat → (Nat → Prop) → Prop where
  | T12AS0 : mod12_ang_step 0 none (fun x => x = 1 ∨ x = 2)
  | T12AS1 : mod12_ang_step 1 (some 1) (· = 3)
  | T12AS2 : mod12_ang_step 2 (some 2) (· = 3)

attribute [rocq_alias dimsum.core.refinement_examples.T12AS0] mod12_ang_step.T12AS0
attribute [rocq_alias dimsum.core.refinement_examples.T12AS1] mod12_ang_step.T12AS1
attribute [rocq_alias dimsum.core.refinement_examples.T12AS2] mod12_ang_step.T12AS2
export mod12_ang_step (T12AS0 T12AS1 T12AS2)

@[rocq_alias dimsum.core.refinement_examples.mod12_ang_trans]
abbrev mod12_ang_trans : ModTrans Nat := ⟨mod12_ang_step⟩

@[rocq_alias dimsum.core.refinement_examples.mod12_ang]
abbrev mod12_ang : Module Nat := ⟨mod12_ang_trans,0⟩

@[rocq_alias dimsum.core.refinement_examples.mod12_ang_straces]
theorem mod12_ang_straces (K : List (Event Nat) → Prop) :
    0 ~{mod12_ang_trans, K}~>ₛ (fun _ => True) ↔
      (K [] ∧ K [Nb]) ∨ (K [] ∧ K [Vis 1] ∧ K [Vis 1,Nb] ∧ K [Vis 2] ∧ K [Vis 2,Nb]) := by
  constructor
  · intro ht
    cases ht with
    | STraceEnd _ he => exact .inl he
    | STraceStep hs ht he =>
      cases hs
      cases ht 1 (.inl rfl) with
      | STraceEnd _ h => exact .inl h
      | STraceStep hs h₁ hv₁ =>
        cases hs
        cases h₁ 3 rfl with
        | STraceStep h => cases h
        | STraceEnd _ hn₁ =>
          cases ht 2 (.inr rfl) with
          | STraceEnd _ h => exact .inl h
          | STraceStep hs h₂ hv₂ =>
            cases hs
            cases h₂ 3 rfl with
            | STraceStep h => cases h
            | STraceEnd _ hn₂ => exact .inr ⟨he.1,hv₁.2,hn₁.2,hv₂.2,hn₂.2⟩
  · rintro (he | ⟨h,h₁,hn₁,h₂,hn₂⟩)
    · exact STraceEnd trivial he
    refine STraceStep T12AS0 ?_ ⟨h,h⟩
    rintro _ (rfl | rfl)
    · refine STraceStep T12AS1 ?_ ⟨h,h₁⟩
      rintro _ rfl
      exact STraceEnd trivial ⟨h₁,hn₁⟩
    · refine STraceStep T12AS2 ?_ ⟨h,h₂⟩
      rintro _ rfl
      exact STraceEnd trivial ⟨h₂,hn₂⟩

/-! ## Refinements (245–362) -/

@[rocq_alias dimsum.core.refinement_examples.mod1_srefines_mod2]
theorem mod1_srefines_mod2 : srefines mod1 mod2 := by
  constructor
  intro K ht
  change 0 ~{mod1_trans, K}~>ₛ (fun _ => True) at ht
  cases ht with
  | STraceEnd _ he => exact STraceEnd trivial he
  | STraceStep hs ht he =>
    cases hs
    have h := ht 1 rfl
    refine STraceStep T2S0 ?_ he
    rintro _ rfl
    cases h with
    | STraceEnd _ he => exact STraceEnd trivial he
    | STraceStep hs => cases hs

@[rocq_alias dimsum.core.refinement_examples.mod1_trefines_mod2]
theorem mod1_trefines_mod2 : trefines mod1 mod2 := by
  constructor
  intro xs ht
  change 0 ~{mod1_trans, xs}~>ₜ - at ht
  refine thas_trace_under_tall _ _ _ _ _ _ (thas_trace_inv _ _ _ _ ht) (subtrace.refl _) ?_
  rintro ys (⟨he,_⟩ | ⟨k,zs,Q,hs,ht,he⟩)
  · exact TTraceEnd trivial he
  cases hs
  have h := ht 1 rfl
  refine thas_trace_mono' _ _ _ _ (TTraceStepSome _ _ _ _ _ _ T2S0 ?_) he
  rintro _ rfl
  refine thas_trace_under_tall _ _ _ _ _ _ (thas_trace_inv _ _ _ _ h) (subtrace.refl _) ?_
  rintro _ (⟨he,_⟩ | ⟨_,_,_,hs,_⟩)
  · exact TTraceEnd trivial he
  cases hs

@[rocq_alias dimsum.core.refinement_examples.mod2_srefines_mod3]
theorem mod2_srefines_mod3 : srefines mod2 mod3 := by
  constructor
  intro K ht
  change 0 ~{mod2_trans, K}~>ₛ (fun _ => True) at ht
  cases ht with
  | STraceEnd _ he => exact STraceEnd trivial he
  | STraceStep hs ht he =>
    cases hs
    refine STraceStep T3S0 ?_ he
    rintro _ rfl
    cases ht 1 rfl with
    | STraceEnd _ he => exact STraceEnd trivial he
    | STraceStep hs ht he =>
      cases hs
      refine STraceStep T3S1 ?_ he
      rintro _ rfl
      cases ht 2 rfl with
      | STraceEnd _ he => exact STraceEnd trivial he
      | STraceStep hs => cases hs

@[rocq_alias dimsum.core.refinement_examples.mod2_srefines_mod1_ub]
theorem mod2_srefines_mod1_ub : srefines mod2 mod1_ub := by
  constructor
  intro K ht
  change 0 ~{mod2_trans, K}~>ₛ (fun _ => True) at ht
  cases ht with
  | STraceEnd _ he => exact STraceEnd trivial he
  | STraceStep hs ht he =>
    cases hs
    refine STraceStep T1US0 ?_ he
    rintro _ rfl
    cases ht 1 rfl with
    | STraceEnd _ he => exact STraceEnd trivial he
    | STraceStep _ _ he => exact STraceStep T1US1 (fun _ h => False.elim h) ⟨he.1,he.1⟩

-- The proposed reverse inclusion at lines 303–319 is aborted.

@[rocq_alias dimsum.core.refinement_examples.mod12_ang_srefines_mod1]
theorem mod12_ang_srefines_mod1 : srefines mod12_ang mod1 := by
  constructor
  intro K ht
  change 0 ~{mod12_ang_trans, K}~>ₛ (fun _ => True) at ht
  cases ht with
  | STraceEnd _ he => exact STraceEnd trivial he
  | STraceStep hs ht _ =>
    cases hs
    cases ht 1 (.inl rfl) with
    | STraceEnd _ he => exact STraceEnd trivial he
    | STraceStep hs ht he =>
      cases hs
      cases ht 3 rfl with
      | STraceStep hs => cases hs
      | STraceEnd _ h =>
        refine STraceStep T1S0 ?_ he
        rintro _ rfl
        exact STraceEnd trivial h

@[rocq_alias dimsum.core.refinement_examples.mod12_ang_not_srefines_mod3']
theorem mod12_ang_not_srefines_mod3' : ¬srefines mod12_ang mod3' := by
  rintro ⟨hr⟩
  let K := fun xs : List (Event Nat) =>
    xs = [] ∨ xs = [Vis 1] ∨ xs = [Vis 1,Nb] ∨ xs = [Vis 2] ∨ xs = [Vis 2,Nb]
  have ht := (mod12_ang_straces K).mpr (.inr
    ⟨.inl rfl,.inr (.inl rfl),.inr (.inr (.inl rfl)),.inr (.inr (.inr (.inl rfl))),
      .inr (.inr (.inr (.inr rfl)))⟩)
  rcases (mod3'_straces K).mp (hr K ht) with ⟨_,h⟩ | ⟨_,h,_⟩ <;>
    rcases h with h | h | h | h | h <;> cases h

@[rocq_alias dimsum.core.refinement_examples.mod12_ang_lrefines_mod3']
theorem mod12_ang_lrefines_mod3' : lrefines mod12_ang mod3' := by
  constructor
  intro xs ht
  change 0 ~{mod12_ang_trans, xs}~>ₗ - at ht
  cases ht with
  | LTraceEnd => exact LTraceEnd trivial
  | LTraceStep hs ht he =>
    cases hs
    subst xs
    cases ht 1 (.inl rfl) with
    | LTraceEnd => exact LTraceEnd trivial
    | LTraceStep hs h₁ he =>
      cases hs
      subst_vars
      cases h₁ 3 rfl with
      | LTraceStep hs => cases hs
      | LTraceEnd =>
        cases ht 2 (.inr rfl) with
        | LTraceStep hs _ he => cases hs; cases he

/-! ## Commuting angelic choice and a visible event (364–515) -/

@[rocq_alias dimsum.core.refinement_examples.mod_ang_comm1_step]
inductive mod_ang_comm1_step : Nat → Option Nat → (Nat → Prop) → Prop where
  | TAC1S1 : mod_ang_comm1_step 0 (some 1) (· = 2)
  | TAC1S2 : mod_ang_comm1_step 2 none (fun x => x = 3 ∨ x = 5)
  | TAC1S3 : mod_ang_comm1_step 3 (some 2) (· = 4)
  | TAC1S5 : mod_ang_comm1_step 5 (some 3) (· = 6)

attribute [rocq_alias dimsum.core.refinement_examples.TAC1S1] mod_ang_comm1_step.TAC1S1
attribute [rocq_alias dimsum.core.refinement_examples.TAC1S2] mod_ang_comm1_step.TAC1S2
attribute [rocq_alias dimsum.core.refinement_examples.TAC1S3] mod_ang_comm1_step.TAC1S3
attribute [rocq_alias dimsum.core.refinement_examples.TAC1S5] mod_ang_comm1_step.TAC1S5
export mod_ang_comm1_step (TAC1S1 TAC1S2 TAC1S3 TAC1S5)

@[rocq_alias dimsum.core.refinement_examples.mod_ang_comm1_trans]
abbrev mod_ang_comm1_trans : ModTrans Nat := ⟨mod_ang_comm1_step⟩

@[rocq_alias dimsum.core.refinement_examples.mod_ang_comm1]
abbrev mod_ang_comm1 : Module Nat := ⟨mod_ang_comm1_trans,0⟩

@[rocq_alias dimsum.core.refinement_examples.mod_ang_comm2_step]
inductive mod_ang_comm2_step : Nat → Option Nat → (Nat → Prop) → Prop where
  | TAC2S1 : mod_ang_comm2_step 0 none (fun x => x = 2 ∨ x = 5)
  | TAC2S2 : mod_ang_comm2_step 2 (some 1) (· = 3)
  | TAC2S3 : mod_ang_comm2_step 3 (some 2) (· = 4)
  | TAC2S5 : mod_ang_comm2_step 5 (some 1) (· = 6)
  | TAC2S6 : mod_ang_comm2_step 6 (some 3) (· = 7)

attribute [rocq_alias dimsum.core.refinement_examples.TAC2S1] mod_ang_comm2_step.TAC2S1
attribute [rocq_alias dimsum.core.refinement_examples.TAC2S2] mod_ang_comm2_step.TAC2S2
attribute [rocq_alias dimsum.core.refinement_examples.TAC2S3] mod_ang_comm2_step.TAC2S3
attribute [rocq_alias dimsum.core.refinement_examples.TAC2S5] mod_ang_comm2_step.TAC2S5
attribute [rocq_alias dimsum.core.refinement_examples.TAC2S6] mod_ang_comm2_step.TAC2S6
export mod_ang_comm2_step (TAC2S1 TAC2S2 TAC2S3 TAC2S5 TAC2S6)

@[rocq_alias dimsum.core.refinement_examples.mod_ang_comm2_trans]
abbrev mod_ang_comm2_trans : ModTrans Nat := ⟨mod_ang_comm2_step⟩

@[rocq_alias dimsum.core.refinement_examples.mod_ang_comm2]
abbrev mod_ang_comm2 : Module Nat := ⟨mod_ang_comm2_trans,0⟩

@[rocq_alias dimsum.core.refinement_examples.mod_ang_comm1_straces]
theorem mod_ang_comm1_straces (K : List (Event Nat) → Prop) :
    0 ~{mod_ang_comm1_trans, K}~>ₛ (fun _ => True) ↔
    K [] ∧ (K [Nb] ∨ (K [Vis 1] ∧ (K [Vis 1,Nb] ∨
      (K [Vis 1,Vis 2] ∧ K [Vis 1,Vis 2,Nb] ∧ K [Vis 1,Vis 3] ∧ K [Vis 1,Vis 3,Nb])))) := by
  constructor
  · intro ht
    cases ht with
    | STraceEnd _ he => exact ⟨he.1,.inl he.2⟩
    | STraceStep hs ht he =>
      cases hs
      refine ⟨he.1,.inr ⟨he.2,?_⟩⟩
      cases ht 2 rfl with
      | STraceEnd _ hn => exact .inl hn.2
      | STraceStep hs h _ =>
        cases hs
        cases h 3 (.inl rfl) with
        | STraceEnd _ hn => exact .inl hn.2
        | STraceStep hs h₂ hv₂ =>
          cases hs
          cases h₂ 4 rfl with
          | STraceStep hs => cases hs
          | STraceEnd _ hn₂ =>
            cases h 5 (.inr rfl) with
            | STraceEnd _ hn => exact .inl hn.2
            | STraceStep hs h₃ hv₃ =>
              cases hs
              cases h₃ 6 rfl with
              | STraceStep hs => cases hs
              | STraceEnd _ hn₃ => exact .inr ⟨hv₂.2,hn₂.2,hv₃.2,hn₃.2⟩
  · rintro ⟨h,hn | ⟨hv,h'⟩⟩
    · exact STraceEnd trivial ⟨h,hn⟩
    refine STraceStep TAC1S1 ?_ ⟨h,hv⟩
    rintro _ rfl
    rcases h' with hn | ⟨h₂,hn₂,h₃,hn₃⟩
    · exact STraceEnd trivial ⟨hv,hn⟩
    refine STraceStep TAC1S2 ?_ ⟨hv,hv⟩
    rintro _ (rfl | rfl)
    · refine STraceStep TAC1S3 ?_ ⟨hv,h₂⟩
      rintro _ rfl
      exact STraceEnd trivial ⟨h₂,hn₂⟩
    · refine STraceStep TAC1S5 ?_ ⟨hv,h₃⟩
      rintro _ rfl
      exact STraceEnd trivial ⟨h₃,hn₃⟩

@[rocq_alias dimsum.core.refinement_examples.mod_ang_comm2_straces]
theorem mod_ang_comm2_straces (K : List (Event Nat) → Prop) :
    0 ~{mod_ang_comm2_trans, K}~>ₛ (fun _ => True) ↔
    K [] ∧ (K [Nb] ∨ (K [Vis 1] ∧ (K [Vis 1,Nb] ∨
      (K [Vis 1,Vis 2] ∧ K [Vis 1,Vis 2,Nb] ∧ K [Vis 1,Vis 3] ∧ K [Vis 1,Vis 3,Nb])))) := by
  constructor
  · intro ht
    cases ht with
    | STraceEnd _ he => exact ⟨he.1,.inl he.2⟩
    | STraceStep hs h he =>
      cases hs
      refine ⟨he.1,?_⟩
      cases h 2 (.inl rfl) with
      | STraceEnd _ hn => exact .inl hn.2
      | STraceStep hs h₁ hv =>
        cases hs
        cases h₁ 3 rfl with
        | STraceEnd _ hn => exact .inr ⟨hv.2,.inl hn.2⟩
        | STraceStep hs h₂ hv₂ =>
          cases hs
          cases h₂ 4 rfl with
          | STraceStep hs => cases hs
          | STraceEnd _ hn₂ =>
            cases h 5 (.inr rfl) with
            | STraceEnd _ hn => exact .inl hn.2
            | STraceStep hs h₁' _ =>
              cases hs
              cases h₁' 6 rfl with
              | STraceEnd _ hn => exact .inr ⟨hv.2,.inl hn.2⟩
              | STraceStep hs h₃ hv₃ =>
                cases hs
                cases h₃ 7 rfl with
                | STraceStep hs => cases hs
                | STraceEnd _ hn₃ => exact .inr ⟨hv.2,.inr ⟨hv₂.2,hn₂.2,hv₃.2,hn₃.2⟩⟩
  · rintro ⟨h,hn | ⟨hv,h'⟩⟩
    · exact STraceEnd trivial ⟨h,hn⟩
    refine STraceStep TAC2S1 ?_ ⟨h,h⟩
    rintro _ (rfl | rfl)
    · refine STraceStep TAC2S2 ?_ ⟨h,hv⟩
      rintro _ rfl
      rcases h' with hn | ⟨h₂,hn₂,_,_⟩
      · exact STraceEnd trivial ⟨hv,hn⟩
      refine STraceStep TAC2S3 ?_ ⟨hv,h₂⟩
      rintro _ rfl
      exact STraceEnd trivial ⟨h₂,hn₂⟩
    · refine STraceStep TAC2S5 ?_ ⟨h,hv⟩
      rintro _ rfl
      rcases h' with hn | ⟨_,_,h₃,hn₃⟩
      · exact STraceEnd trivial ⟨hv,hn⟩
      refine STraceStep TAC2S6 ?_ ⟨hv,h₃⟩
      rintro _ rfl
      exact STraceEnd trivial ⟨h₃,hn₃⟩

@[rocq_alias dimsum.core.refinement_examples.mod_ang_comm_sequiv]
theorem mod_ang_comm_sequiv : srefines_equiv mod_ang_comm1 mod_ang_comm2 :=
  srefines_equiv_equiv _ _ fun K => (mod_ang_comm1_straces K).trans (mod_ang_comm2_straces K).symm

@[rocq_alias dimsum.core.refinement_examples.mod_ang_comm_not_trefines]
theorem mod_ang_comm_not_trefines : ¬trefines mod_ang_comm2 mod_ang_comm1 := by
  rintro ⟨hr⟩
  let f : Bool → Trace.{0} Nat := fun b =>
    if b then tcons 1 (tcons 2 tnil) else tcons 1 (tcons 3 tnil)
  have ht : 0 ~{mod_ang_comm2_trans, tex Bool f}~>ₜ - := by
    refine TTraceStepNone _ _ _ _ _ TAC2S1 ?_
    rintro _ (rfl | rfl)
    · refine thas_trace_ex true f _ _ _ ?_
      refine TTraceStepSome _ _ _ _ _ _ TAC2S2 ?_
      rintro _ rfl
      refine TTraceStepSome _ _ _ _ _ _ TAC2S3 ?_
      rintro _ rfl
      exact TTraceEnd trivial .nil
    · refine thas_trace_ex false f _ _ _ ?_
      refine TTraceStepSome _ _ _ _ _ _ TAC2S5 ?_
      rintro _ rfl
      refine TTraceStepSome _ _ _ _ _ _ TAC2S6 ?_
      rintro _ rfl
      exact TTraceEnd trivial .nil
  have h := thas_trace_ex_inv Bool f mod_ang_comm1_trans 0 _ (hr _ ht)
  cases thas_trace_nil_inv _ _ _ h with
  | TSTraceStep hs _ he => cases hs; cases he
  | TSTraceEnd h _ =>
    obtain ⟨b,h⟩ := h
    have pre (a : Nat) (h : 0 ~{mod_ang_comm1_trans, tcons 1 (tcons a tnil)}~>ₜ -) :
        2 ~{mod_ang_comm1_trans, tnil}~>ₜₛ (fun x =>
          ∃ Q, mod_ang_comm1_trans.m_step x (some a) Q ∧
            ∀ y, Q y → y ~{mod_ang_comm1_trans, tnil}~>ₜ -) := by
      cases thas_trace_nil_inv _ _ _ (thas_trace_cons_inv _ _ _ _ _ h) with
      | TSTraceStep hs _ he => cases hs; cases he
      | TSTraceEnd h _ =>
        obtain ⟨Q,hs,ht⟩ := h
        cases hs
        exact thas_trace_nil_inv _ _ _ (thas_trace_cons_inv _ _ _ _ _ (ht 2 rfl))
    cases b with
    | true =>
      cases pre 2 h with
      | TSTraceEnd h _ => obtain ⟨_,hs,_⟩ := h; cases hs
      | TSTraceStep hs ht he =>
        cases hs
        cases ht 5 (.inr rfl) with
        | TSTraceEnd h _ => obtain ⟨_,hs,_⟩ := h; cases hs
        | TSTraceStep hs _ he' => cases hs; cases subtrace.trans he' he
    | false =>
      cases pre 3 h with
      | TSTraceEnd h _ => obtain ⟨_,hs,_⟩ := h; cases hs
      | TSTraceStep hs ht he =>
        cases hs
        cases ht 3 (.inl rfl) with
        | TSTraceEnd h _ => obtain ⟨_,hs,_⟩ := h; cases hs
        | TSTraceStep hs _ he' => cases hs; cases subtrace.trans he' he

end DimSum
