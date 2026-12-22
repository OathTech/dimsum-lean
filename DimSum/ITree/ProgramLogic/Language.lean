/-
DimSum, dimsum/itree/program_logic/language.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import Iris.Algebra.OFE
public import Iris.BI.WeakestPre
public import Iris.Algebra.StepIndexFinite
public import Iris.Std.Relation
public import Iris.Std.List
public import Iris.Std.TC
public import DimSum.Stdpp
public import DimSum.HintMode

/-! Thread-indexed steps, yielding and contexts for the interaction-tree program logic. -/

@[expose] public section

namespace DimSum.ITree.ProgramLogic

open Iris FromMathlib
universe e v s o

/-! ## Interface, contexts and atomicity (7–65) -/

@[rocq_alias dimsum.core.itree.program_logic.language.LanguageMixin]
structure LanguageMixin {expr : Type e} {val : Type v} {state : Type s} {observation : Type o}
    (of_val : val → expr) (to_val : expr → Option val)
    (prim_step : expr → state → List observation → expr → state → List expr → Bool → Prop) : Prop where
  mixin_to_of_val (v) : to_val (of_val v) = some v
  mixin_of_to_val (e v) : to_val e = some v → of_val v = e
  mixin_val_stuck (e σ κ e' σ' efs yld) : prim_step e σ κ e' σ' efs yld → to_val e = none

attribute [rocq_alias dimsum.core.itree.program_logic.language.Build_LanguageMixin] LanguageMixin.mk
attribute [rocq_alias dimsum.core.itree.program_logic.language.mixin_to_of_val] LanguageMixin.mixin_to_of_val
attribute [rocq_alias dimsum.core.itree.program_logic.language.mixin_of_to_val] LanguageMixin.mixin_of_to_val
attribute [rocq_alias dimsum.core.itree.program_logic.language.mixin_val_stuck] LanguageMixin.mixin_val_stuck
export LanguageMixin (mixin_to_of_val mixin_of_to_val mixin_val_stuck)

@[rocq_alias dimsum.core.itree.program_logic.language.language]
structure Language where
  {expr : Type e}
  {val : Type v}
  {state : Type s}
  {observation : Type o}
  {of_val : val → expr}
  {to_val : expr → Option val}
  {prim_step : expr → state → List observation → expr → state → List expr → Bool → Prop}
  language_mixin : LanguageMixin of_val to_val prim_step

attribute [rocq_alias dimsum.core.itree.program_logic.language.Language] Language.mk
attribute [rocq_alias dimsum.core.itree.program_logic.language.expr] Language.expr
attribute [rocq_alias dimsum.core.itree.program_logic.language.val] Language.val
attribute [rocq_alias dimsum.core.itree.program_logic.language.state] Language.state
attribute [rocq_alias dimsum.core.itree.program_logic.language.observation] Language.observation
attribute [rocq_alias dimsum.core.itree.program_logic.language.of_val] Language.of_val
attribute [rocq_alias dimsum.core.itree.program_logic.language.to_val] Language.to_val
attribute [rocq_alias dimsum.core.itree.program_logic.language.prim_step] Language.prim_step
attribute [rocq_alias dimsum.core.itree.program_logic.language.language_mixin] Language.language_mixin
export Language (expr val state observation of_val to_val prim_step language_mixin)

@[rocq_alias dimsum.core.itree.program_logic.language.stateO]
abbrev stateO (Λ : Language) := DiscreteO Λ.state
@[rocq_alias dimsum.core.itree.program_logic.language.valO]
abbrev valO (Λ : Language) := DiscreteO Λ.val
@[rocq_alias dimsum.core.itree.program_logic.language.exprO]
abbrev exprO (Λ : Language) := DiscreteO Λ.expr

@[rocq_alias dimsum.core.itree.program_logic.language.cfg]
abbrev cfg (Λ : Language) := (Nat × List Λ.expr) × Λ.state

@[rocq_alias dimsum.core.itree.program_logic.language.LanguageCtx]
class LanguageCtx {Λ : Language} (K : Λ.expr → Λ.expr) : Prop where
  fill_not_val (e) : Λ.to_val e = none → Λ.to_val (K e) = none
  fill_step (e₁ σ₁ κ e₂ σ₂ efs yld) :
    Λ.prim_step e₁ σ₁ κ e₂ σ₂ efs yld → Λ.prim_step (K e₁) σ₁ κ (K e₂) σ₂ efs yld
  fill_step_inv (e₁' σ₁ κ e₂ σ₂ efs yld) :
    Λ.to_val e₁' = none → Λ.prim_step (K e₁') σ₁ κ e₂ σ₂ efs yld →
    ∃ e₂', e₂ = K e₂' ∧ Λ.prim_step e₁' σ₁ κ e₂' σ₂ efs yld

attribute [rocq_alias dimsum.core.itree.program_logic.language.Build_LanguageCtx] LanguageCtx.mk
attribute [rocq_alias dimsum.core.itree.program_logic.language.fill_not_val] LanguageCtx.fill_not_val
attribute [rocq_alias dimsum.core.itree.program_logic.language.fill_step] LanguageCtx.fill_step
attribute [rocq_alias dimsum.core.itree.program_logic.language.fill_step_inv] LanguageCtx.fill_step_inv
export LanguageCtx (fill_not_val fill_step fill_step_inv)

@[rocq_alias dimsum.core.itree.program_logic.language.language_ctx_id]
instance language_ctx_id (Λ : Language) : LanguageCtx (Λ := Λ) id where
  fill_not_val _ h := h
  fill_step _ _ _ _ _ _ _ h := h
  fill_step_inv _ _ _ e₂ _ _ _ _ h := ⟨e₂,rfl,h⟩

@[rocq_alias dimsum.core.itree.program_logic.language.atomicity]
inductive Atomicity where
  | StronglyAtomic
  | WeaklyAtomic

attribute [rocq_alias dimsum.core.itree.program_logic.language.StronglyAtomic] Atomicity.StronglyAtomic
attribute [rocq_alias dimsum.core.itree.program_logic.language.WeaklyAtomic] Atomicity.WeaklyAtomic
export Atomicity (StronglyAtomic WeaklyAtomic)

@[rocq_alias dimsum.core.itree.program_logic.language.stuckness_to_atomicity]
def stuckness_to_atomicity : Stuckness → Atomicity
  | .MaybeStuck => StronglyAtomic
  | .NotStuck => WeaklyAtomic

variable {Λ : Language}

/-! ## Reduction and scheduler (72–139) -/

@[rocq_alias dimsum.core.itree.program_logic.language.to_of_val]
theorem to_of_val (v : Λ.val) : Λ.to_val (Λ.of_val v) = some v :=
  Λ.language_mixin.mixin_to_of_val v

@[rocq_alias dimsum.core.itree.program_logic.language.of_to_val]
theorem of_to_val (e : Λ.expr) (v : Λ.val) : Λ.to_val e = some v → Λ.of_val v = e :=
  Λ.language_mixin.mixin_of_to_val e v

@[rocq_alias dimsum.core.itree.program_logic.language.val_stuck]
theorem val_stuck (e : Λ.expr) (σ κ e' σ' efs yld) :
    Λ.prim_step e σ κ e' σ' efs yld → Λ.to_val e = none :=
  Λ.language_mixin.mixin_val_stuck e σ κ e' σ' efs yld

@[rocq_alias dimsum.core.itree.program_logic.language.reducible]
def reducible (e : Λ.expr) (σ : Λ.state) : Prop :=
  ∃ κ e' σ' efs yld, Λ.prim_step e σ κ e' σ' efs yld

@[rocq_alias dimsum.core.itree.program_logic.language.reducible_no_obs]
def reducible_no_obs (e : Λ.expr) (σ : Λ.state) : Prop :=
  ∃ e' σ' efs yld, Λ.prim_step e σ [] e' σ' efs yld

@[rocq_alias dimsum.core.itree.program_logic.language.irreducible]
def irreducible (e : Λ.expr) (σ : Λ.state) : Prop :=
  ∀ κ e' σ' efs yld, ¬Λ.prim_step e σ κ e' σ' efs yld

@[rocq_alias dimsum.core.itree.program_logic.language.stuck]
def stuck (e : Λ.expr) (σ : Λ.state) : Prop :=
  Λ.to_val e = none ∧ irreducible e σ

@[rocq_alias dimsum.core.itree.program_logic.language.not_stuck]
def not_stuck (e : Λ.expr) (σ : Λ.state) : Prop :=
  (Λ.to_val e).isSome ∨ reducible e σ

@[rocq_alias dimsum.core.itree.program_logic.language.Atomic]
class Atomic (a : Atomicity) (e : Λ.expr) : Prop where
  atomic (σ e' κ σ' efs yld) : Λ.prim_step e σ κ e' σ' efs yld →
    ¬ yld ∨ match a with
    | WeaklyAtomic => irreducible e' σ'
    | StronglyAtomic => (Λ.to_val e').isSome

attribute [rocq_alias dimsum.core.itree.program_logic.language.atomic] Atomic.atomic
export Atomic (atomic)

@[rocq_alias dimsum.core.itree.program_logic.language.step]
inductive step (ρ₁ : cfg Λ) (κ : List Λ.observation) (ρ₂ : cfg Λ) : Prop where
  | step_atomic (i₁ i₂ e₁ σ₁ e₂ σ₂ efs t) (yld : Bool) :
      ρ₁ = ((i₁,t),σ₁) →
      t[i₁]? = some e₁ →
      ρ₂ = ((i₂,t.set i₁ e₂ ++ efs),σ₂) →
      (if yld then True else i₁ = i₂) →
      Λ.prim_step e₁ σ₁ κ e₂ σ₂ efs yld →
      step ρ₁ κ ρ₂

attribute [rocq_alias dimsum.core.itree.program_logic.language.step_atomic] step.step_atomic
export step (step_atomic)

@[rocq_alias dimsum.core.itree.program_logic.language.nsteps]
inductive nsteps : Nat → cfg Λ → List Λ.observation → cfg Λ → Prop where
  | nsteps_refl (ρ) : nsteps 0 ρ [] ρ
  | nsteps_l (n ρ₁ ρ₂ ρ₃ κ κs) : step ρ₁ κ ρ₂ → nsteps n ρ₂ κs ρ₃ →
      nsteps (n + 1) ρ₁ (κ ++ κs) ρ₃

attribute [rocq_alias dimsum.core.itree.program_logic.language.nsteps_refl] nsteps.nsteps_refl
attribute [rocq_alias dimsum.core.itree.program_logic.language.nsteps_l] nsteps.nsteps_l
export nsteps (nsteps_refl nsteps_l)

@[rocq_alias dimsum.core.itree.program_logic.language.erased_step]
def erased_step (ρ₁ ρ₂ : cfg Λ) : Prop := ∃ κ, step ρ₁ κ ρ₂

@[rocq_alias dimsum.core.itree.program_logic.language.erased_steps_nsteps]
theorem erased_steps_nsteps (ρ₁ ρ₂ : cfg Λ) :
    Relation.ReflTransGen erased_step ρ₁ ρ₂ ↔ ∃ n κs, nsteps n ρ₁ κs ρ₂ := by
  constructor
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0,[],.nsteps_refl _⟩
    | head h _ ih =>
      obtain ⟨κ,h⟩ := h
      obtain ⟨n,κs,hs⟩ := ih
      exact ⟨n+1,κ ++ κs,.nsteps_l _ _ _ _ _ _ h hs⟩
  · rintro ⟨n,κs,hs⟩
    induction hs with
    | nsteps_refl => exact .refl
    | nsteps_l _ _ _ _ κ _ h _ ih => exact .head ⟨κ,h⟩ ih

/-! ## Inversion and context laws (141–199) -/

@[rocq_alias dimsum.core.itree.program_logic.language.of_to_val_flip]
theorem of_to_val_flip (v : Λ.val) (e : Λ.expr) (he : Λ.of_val v = e) : Λ.to_val e = some v :=
  he ▸ to_of_val v

@[rocq_alias dimsum.core.itree.program_logic.language.not_reducible]
theorem not_reducible (e : Λ.expr) (σ : Λ.state) : ¬reducible e σ ↔ irreducible e σ :=
  ⟨fun h κ e' σ' efs yld hs => h ⟨κ,e',σ',efs,yld,hs⟩,
    fun h ⟨κ,e',σ',efs,yld,hs⟩ => h κ e' σ' efs yld hs⟩

@[rocq_alias dimsum.core.itree.program_logic.language.reducible_not_val]
theorem reducible_not_val (e : Λ.expr) (σ : Λ.state) : reducible e σ → Λ.to_val e = none :=
  fun ⟨κ,e',σ',efs,yld,h⟩ => val_stuck e σ κ e' σ' efs yld h

@[rocq_alias dimsum.core.itree.program_logic.language.reducible_no_obs_reducible]
theorem reducible_no_obs_reducible (e : Λ.expr) (σ : Λ.state) :
    reducible_no_obs e σ → reducible e σ :=
  fun ⟨e',σ',efs,yld,h⟩ => ⟨[],e',σ',efs,yld,h⟩

@[rocq_alias dimsum.core.itree.program_logic.language.val_irreducible]
theorem val_irreducible (e : Λ.expr) (σ : Λ.state) (hv : (Λ.to_val e).isSome) : irreducible e σ := by
  intro κ e' σ' efs yld h
  rw [val_stuck _ _ _ _ _ _ _ h] at hv
  contradiction

@[rocq_alias dimsum.core.itree.program_logic.language.of_val_inj]
instance of_val_inj : Inj Eq Eq Λ.of_val where
  inj v w he := Option.some.inj ((to_of_val v).symm.trans (of_to_val_flip w _ he.symm))

@[rocq_alias dimsum.core.itree.program_logic.language.not_not_stuck]
theorem not_not_stuck (e : Λ.expr) (σ : Λ.state) : ¬not_stuck e σ ↔ stuck e σ := by
  simp [not_stuck,stuck,not_reducible]

@[rocq_alias dimsum.core.itree.program_logic.language.strongly_atomic_atomic]
theorem strongly_atomic_atomic (e : Λ.expr) (a : Atomicity) (h : Atomic StronglyAtomic e) : Atomic a e where
  atomic σ e' κ σ' efs yld hs := by
    have hh := h.atomic σ e' κ σ' efs yld hs
    cases a with
    | StronglyAtomic => exact hh
    | WeaklyAtomic => exact hh.imp_right (val_irreducible e' σ')

section Context
variable {K : Λ.expr → Λ.expr} [ctx : LanguageCtx K]

@[rocq_alias dimsum.core.itree.program_logic.language.reducible_fill]
theorem reducible_fill (e : Λ.expr) (σ : Λ.state) : reducible e σ → reducible (K e) σ :=
  fun ⟨κ,e',σ',efs,yld,h⟩ => ⟨κ,K e',σ',efs,yld,ctx.fill_step _ _ _ _ _ _ _ h⟩

@[rocq_alias dimsum.core.itree.program_logic.language.reducible_fill_inv]
theorem reducible_fill_inv (e : Λ.expr) (σ : Λ.state) (he : Λ.to_val e = none) :
    reducible (K e) σ → reducible e σ := by
  rintro ⟨κ,e',σ',efs,yld,h⟩
  obtain ⟨e₂,_,hs⟩ := ctx.fill_step_inv _ _ _ _ _ _ _ he h
  exact ⟨κ,e₂,σ',efs,yld,hs⟩

@[rocq_alias dimsum.core.itree.program_logic.language.reducible_no_obs_fill]
theorem reducible_no_obs_fill (e : Λ.expr) (σ : Λ.state) :
    reducible_no_obs e σ → reducible_no_obs (K e) σ :=
  fun ⟨e',σ',efs,yld,h⟩ => ⟨K e',σ',efs,yld,ctx.fill_step _ _ _ _ _ _ _ h⟩

@[rocq_alias dimsum.core.itree.program_logic.language.reducible_no_obs_fill_inv]
theorem reducible_no_obs_fill_inv (e : Λ.expr) (σ : Λ.state) (he : Λ.to_val e = none) :
    reducible_no_obs (K e) σ → reducible_no_obs e σ := by
  rintro ⟨e',σ',efs,yld,h⟩
  obtain ⟨e₂,_,hs⟩ := ctx.fill_step_inv _ _ _ _ _ _ _ he h
  exact ⟨e₂,σ',efs,yld,hs⟩

@[rocq_alias dimsum.core.itree.program_logic.language.irreducible_fill]
theorem irreducible_fill (e : Λ.expr) (σ : Λ.state) (he : Λ.to_val e = none) :
    irreducible e σ → irreducible (K e) σ := by
  rw [← not_reducible,← not_reducible]
  exact mt (reducible_fill_inv _ _ he)

@[rocq_alias dimsum.core.itree.program_logic.language.irreducible_fill_inv]
theorem irreducible_fill_inv (e : Λ.expr) (σ : Λ.state) : irreducible (K e) σ → irreducible e σ := by
  rw [← not_reducible,← not_reducible]
  exact mt (reducible_fill e σ)

@[rocq_alias dimsum.core.itree.program_logic.language.not_stuck_fill_inv]
theorem not_stuck_fill_inv (K : Λ.expr → Λ.expr) [hk : LanguageCtx K] (e : Λ.expr) (σ : Λ.state) :
    not_stuck (K e) σ → not_stuck e σ := by
  intro h
  cases he : Λ.to_val e with
  | some v => exact .inl (Option.isSome_of_eq_some he)
  | none =>
    rcases h with hv | hr
    · rw [hk.fill_not_val e he] at hv
      contradiction
    · exact .inr (reducible_fill_inv e σ he hr)

@[rocq_alias dimsum.core.itree.program_logic.language.stuck_fill]
theorem stuck_fill (e : Λ.expr) (σ : Λ.state) : stuck e σ → stuck (K e) σ := by
  rw [← not_not_stuck,← not_not_stuck]
  exact mt (not_stuck_fill_inv K e σ)

end Context

/-! ## Deterministic yielding steps (235–304, 343–347) -/

@[rocq_alias dimsum.core.itree.program_logic.language.pure_step]
structure PureStep (e₁ e₂ : Λ.expr) : Prop where
  pure_step_safe (σ₁) : reducible_no_obs e₁ σ₁
  pure_step_det (σ₁ κ e₂' σ₂ efs yld) : Λ.prim_step e₁ σ₁ κ e₂' σ₂ efs yld →
    κ = [] ∧ σ₂ = σ₁ ∧ e₂' = e₂ ∧ efs = [] ∧ yld = true

attribute [rocq_alias dimsum.core.itree.program_logic.language.Build_pure_step] PureStep.mk
attribute [rocq_alias dimsum.core.itree.program_logic.language.pure_step_safe] PureStep.pure_step_safe
attribute [rocq_alias dimsum.core.itree.program_logic.language.pure_step_det] PureStep.pure_step_det
export PureStep (pure_step_safe pure_step_det)

@[rocq_alias dimsum.core.itree.program_logic.language.pure_steps_tp]
abbrev pure_steps_tp := List.Forall₂ (Relation.ReflTransGen (PureStep (Λ := Λ)))

@[rocq_alias dimsum.core.itree.program_logic.language.PureExec]
class PureExec (φ : semiOutParam Prop) (n : semiOutParam Nat) (e₁ : Λ.expr) (e₂ : semiOutParam Λ.expr) : Prop where
  pure_exec : φ → Relation.Iterate PureStep n e₁ e₂

attribute [rocq_alias dimsum.core.itree.program_logic.language.pure_exec] PureExec.pure_exec
export PureExec (pure_exec)

section Search

-- The guard, count and result can each be given independently. The
-- default instances project the supplied fields before searching.
class PureExec.Match {K : Type _} (key : Prop → Nat → Λ.expr → K) (k : K)
    (e : Λ.expr) (φ : outParam Prop) (n : outParam Nat) (f : outParam Λ.expr) : Prop where
  selected : PureExec φ n e f

variable {e f : Λ.expr} {φ : Prop} {n : Nat}

instance {K : Type _} {key : Prop → Nat → Λ.expr → K} [h : PureExec φ n e f] :
    PureExec.Match key (key φ n f) e φ n f := ⟨h⟩

@[default_instance high] theorem PureExec.byConditionCount
    [h : PureExec.Match (fun p i _ => (p,i)) (φ,n) e φ n f] : PureExec φ n e f := h.selected

@[default_instance high] theorem PureExec.byConditionResult
    [h : PureExec.Match (fun p _ x => (p,x)) (φ,f) e φ n f] : PureExec φ n e f := h.selected

@[default_instance high] theorem PureExec.byCountResult
    [h : PureExec.Match (fun _ i x => (i,x)) (n,f) e φ n f] : PureExec φ n e f := h.selected

@[default_instance] theorem PureExec.byCondition
    [h : PureExec.Match (fun p _ _ => p) φ e φ n f] : PureExec φ n e f := h.selected

@[default_instance] theorem PureExec.byCount
    [h : PureExec.Match (fun _ i _ => i) n e φ n f] : PureExec φ n e f := h.selected

@[default_instance] theorem PureExec.byResult
    [h : PureExec.Match (fun _ _ x => x) f e φ n f] : PureExec φ n e f := h.selected

@[default_instance low] theorem PureExec.select
    [h : PureExec.Match (fun _ _ _ => ()) () e φ n f] : PureExec φ n e f := h.selected

end Search

section Context
variable (K : Λ.expr → Λ.expr) [ctx : LanguageCtx K]

@[rocq_alias dimsum.core.itree.program_logic.language.pure_step_ctx]
theorem pure_step_ctx (e₁ e₂ : Λ.expr) (h : PureStep e₁ e₂) : PureStep (K e₁) (K e₂) where
  pure_step_safe σ := by
    obtain ⟨e,σ',efs,yld,hs⟩ := h.pure_step_safe σ
    exact ⟨K e,σ',efs,yld,ctx.fill_step _ _ _ _ _ _ _ hs⟩
  pure_step_det σ₁ κ e₂' σ₂ efs yld hs := by
    obtain ⟨_,_,_,_,ht⟩ := h.pure_step_safe σ₁
    have hv := val_stuck _ _ _ _ _ _ _ ht
    obtain ⟨e,rfl,hs'⟩ := ctx.fill_step_inv _ _ _ _ _ _ _ hv hs
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h.pure_step_det _ _ _ _ _ _ hs'
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩

@[rocq_alias dimsum.core.itree.program_logic.language.pure_step_nsteps_ctx]
theorem pure_step_nsteps_ctx (n : Nat) (e₁ e₂ : Λ.expr) (h : Relation.Iterate PureStep n e₁ e₂) :
    Relation.Iterate PureStep n (K e₁) (K e₂) := by
  induction h with
  | rfl => exact .rfl _
  | tail y _ hs ih => exact .tail (K y) ih (pure_step_ctx K _ _ hs)

@[rocq_alias dimsum.core.itree.program_logic.language.rtc_pure_step_ctx]
theorem rtc_pure_step_ctx (e₁ e₂ : Λ.expr) (h : Relation.ReflTransGen PureStep e₁ e₂) :
    Relation.ReflTransGen PureStep (K e₁) (K e₂) := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact .tail ih (pure_step_ctx K _ _ hs)

@[rocq_alias dimsum.core.itree.program_logic.language.pure_exec_ctx]
theorem pure_exec_ctx (φ : Prop) (n : Nat) (e₁ e₂ : Λ.expr) (h : PureExec φ n e₁ e₂) :
    PureExec φ n (K e₁) (K e₂) :=
  ⟨fun hp => pure_step_nsteps_ctx K n _ _ (h.pure_exec hp)⟩

end Context

@[rocq_alias dimsum.core.itree.program_logic.language.IntoVal]
class IntoVal (e : Λ.expr) (v : Λ.val) : Prop where
  into_val : Λ.of_val v = e

attribute [rocq_alias dimsum.core.itree.program_logic.language.into_val] IntoVal.into_val
export IntoVal (into_val)

@[rocq_alias dimsum.core.itree.program_logic.language.AsVal]
class AsVal (e : Λ.expr) : Prop where
  as_val : ∃ v, Λ.of_val v = e

attribute [rocq_alias dimsum.core.itree.program_logic.language.as_val] AsVal.as_val
export AsVal (as_val)

@[rocq_alias dimsum.core.itree.program_logic.language.as_vals_of_val]
instance as_vals_of_val (vs : List Λ.val) : Iris.Std.TCForall AsVal (vs.map Λ.of_val) := by
  apply Iris.Std.forall_TCForall.mpr
  intro e h
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
  exact ⟨v,rfl⟩

@[rocq_alias dimsum.core.itree.program_logic.language.as_val_is_Some]
theorem as_val_is_Some (e : Λ.expr) : (∃ v, Λ.of_val v = e) → (Λ.to_val e).isSome :=
  fun ⟨v,hv⟩ => by rw [← hv,to_of_val]; rfl

@[rocq_alias dimsum.core.itree.program_logic.language.prim_step_not_stuck]
theorem prim_step_not_stuck (e : Λ.expr) (σ κ e' σ' efs yld) (h : Λ.prim_step e σ κ e' σ' efs yld) :
    not_stuck e σ := .inr ⟨κ,e',σ',efs,yld,h⟩

@[rocq_alias dimsum.core.itree.program_logic.language.rtc_pure_step_val]
theorem rtc_pure_step_val [Inhabited Λ.state] (v : Λ.val) (e : Λ.expr)
    (h : Relation.ReflTransGen PureStep (Λ.of_val v) e) : Λ.to_val e = some v := by
  rcases h.cases_head with rfl | ⟨e',hs,_⟩
  · exact to_of_val v
  · obtain ⟨_,_,_,_,ht⟩ := hs.pure_step_safe default
    have hv := val_stuck _ _ _ _ _ _ _ ht
    rw [to_of_val] at hv
    contradiction

end DimSum.ITree.ProgramLogic
