/-
DimSum, dimsum/iris/sim.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import Iris.ProofMode
public import DimSum.Iris.Adapter.FUpd
public import DimSum.Iris.Adapter.GhostVar
public import DimSum.Binders
public import DimSum.Module
public import DimSum.TRefines
public import DimSum.Iris.OrdLater
public import Iris.BI.Lib.Fixpoint
import DimSum.Axioms
public import DimSum.IOMod

/-! Hotpot simulation and adequacy. -/

@[expose] public section

noncomputable section
namespace DimSum

open Iris Iris.BI Iris.OFE Iris.ProofMode IrisAdapter
local stepindex Nat
universe s e u v

/-! ## Curly lambdas (10–47) -/

section
open Lean.Parser.Term
variable {A : Sort u} {B : A → Sort v}

@[rocq_alias dimsum.core.iris.sim.curly_lambda1]
abbrev curly_lambda1 (f : (x : A) → B x) : (x : A) → B x := f

@[rocq_alias dimsum.core.iris.sim.curly_lambda2]
abbrev curly_lambda2 (f : (x : A) → B x) : (x : A) → B x := f

@[rocq_alias dimsum.core.iris.sim.curly_lambda3]
abbrev curly_lambda3 (f : (x : A) → B x) : (x : A) → B x := f

@[rocq_alias dimsum.core.iris.sim.curly_lambda4]
abbrev curly_lambda4 (f : (x : A) → B x) : (x : A) → B x := f

@[rocq_alias dimsum.core.iris.sim.curly_lambda5]
abbrev curly_lambda5 (f : (x : A) → B x) : (x : A) → B x := f

scoped syntax "({{" funBinder ", " term "}" "}" ")" : term
scoped syntax "({{" funBinder funBinder ", " term "}" "}" ")" : term
scoped syntax "({{" funBinder funBinder funBinder ", " term "}" "}" ")" : term
scoped syntax "({{" funBinder funBinder funBinder funBinder ", " term "}" "}" ")" : term
scoped syntax "({{" funBinder funBinder funBinder funBinder funBinder ", " term "}" "}" ")" : term

macro_rules
  | `(({{ $x:funBinder, $v }})) => `(curly_lambda1 (fun $x:funBinder => $v))
  | `(({{ $x:funBinder $y:funBinder, $v }})) => `(curly_lambda2 (fun $x:funBinder $y:funBinder => $v))
  | `(({{ $x:funBinder $y:funBinder $z:funBinder, $v }})) => `(curly_lambda3 (fun $x:funBinder $y:funBinder $z:funBinder => $v))
  | `(({{ $x:funBinder $y:funBinder $z:funBinder $a:funBinder, $v }})) => `(curly_lambda4 (fun $x:funBinder $y:funBinder $z:funBinder $a:funBinder => $v))
  | `(({{ $x:funBinder $y:funBinder $z:funBinder $a:funBinder $b:funBinder, $v }})) => `(curly_lambda5 (fun $x:funBinder $y:funBinder $z:funBinder $a:funBinder $b:funBinder => $v))

end

/-! ## A ghost variable shared by all module state types (60–128) -/

@[rocq_alias dimsum.core.iris.sim.mstate_var_type]
structure MStateVarType where
  mstate_var_ty : Type s
  mstate_val_val : mstate_var_ty

attribute [rocq_alias dimsum.core.iris.sim.MstateVar] MStateVarType.mk
attribute [rocq_alias dimsum.core.iris.sim.mstate_var_ty] MStateVarType.mstate_var_ty
attribute [rocq_alias dimsum.core.iris.sim.mstate_val_val] MStateVarType.mstate_val_val
export MStateVarType (mstate_var_ty mstate_val_val)

@[rocq_alias dimsum.core.iris.sim.mstateG]
class MStateG (GF : BundledGFunctors.{s+1,s+1,s+1}) where
  mstate_ghost_varG : GhostVarG GF MStateVarType.{s}

attribute [rocq_alias dimsum.core.iris.sim.MStateGS] MStateG.mk
attribute [rocq_alias dimsum.core.iris.sim.mstate_ghost_varG] MStateG.mstate_ghost_varG
export MStateG (mstate_ghost_varG)
attribute [reducible, instance] MStateG.mstate_ghost_varG

@[rocq_alias dimsum.core.iris.sim.«mstateΣ»]
def «mstateΣ» : GFunctors.{s+1} := «ghost_varΣ» MStateVarType.{s}

@[instance, rocq_alias dimsum.core.iris.sim.«subG_mstateΣ»]
opaque «subG_mstateΣ» (GF : BundledGFunctors.{s+1,s+1,s+1})
    [h : SubG «mstateΣ» GF] : MStateG GF := {
  mstate_ghost_varG := «subG_ghost_varΣ» _ _ (h := h)
}

@[rocq_alias dimsum.core.iris.sim.mname]
structure MName (S : Type s) where
  mname_gname : GName

attribute [rocq_alias dimsum.core.iris.sim.MName] MName.mk
attribute [rocq_alias dimsum.core.iris.sim.mname_gname] MName.mname_gname
export MName (mname_gname)

@[rocq_alias dimsum.core.iris.sim.mname_inhabited]
instance mname_inhabited {S : Type s} : Inhabited (MName S) := ⟨⟨default⟩⟩

section mstate
variable {GF : BundledGFunctors.{s+1,s+1,s+1}} {S : Type s} [MStateG GF]
local bi (IProp GF)

@[rocq_alias dimsum.core.iris.sim.mstate_var]
def mstate_var (γ : MName S) (σ : S) : IProp GF :=
  γ.mname_gname ↪VAR{.own (1 : Qp).half} (MStateVarType.mk S σ)

@[rocq_alias dimsum.core.iris.sim.mstate_var_full]
def mstate_var_full (γ : MName S) : IProp GF :=
  iprop(∃ σ : S, γ.mname_gname ↪VAR (MStateVarType.mk S σ))

scoped notation:72 γ:73 " ⤳ " σ:73 => mstate_var γ σ
scoped notation:72 γ:73 " ⤳ " "-" => mstate_var_full γ
scoped notation:72 γ:73 " ⤳@{" S "} " "-" => mstate_var_full (S := S) γ

variable (S) in
@[rocq_alias dimsum.core.iris.sim.mstate_var_alloc]
theorem mstate_var_alloc [Inhabited S] : ⊢ |==> ∃ γ, γ ⤳@{S} - := by
  imod ghost_var_alloc (MStateVarType.mk S default) with ⟨%γ,h⟩
  imodintro
  iexists MName.mk (S := S) γ
  unfold mstate_var_full
  iexists default
  iexact h

@[rocq_alias dimsum.core.iris.sim.mstate_var_merge]
theorem mstate_var_merge (γ : MName S) (σ₁ σ₂ : S) :
    ⊢ γ ⤳ σ₁ -∗ γ ⤳ σ₂ -∗ ⌜σ₁ = σ₂⌝ ∗ γ ⤳ - := by
  unfold mstate_var mstate_var_full
  iintro h₁ h₂
  ihave %h := ghost_var_agree $$ h₁ h₂
  have he := eq_of_heq (MStateVarType.mk.inj h).2
  subst σ₁
  isplit
  · ipureintro
    rfl
  iexists σ₂
  iframe

@[rocq_alias dimsum.core.iris.sim.mstate_var_split]
theorem mstate_var_split (γ : MName S) (σ : S) :
    ⊢ γ ⤳ - ==∗ γ ⤳ σ ∗ γ ⤳ σ := by
  unfold mstate_var mstate_var_full
  iintro ⟨%x,h⟩
  imod ghost_var_update (MStateVarType.mk S σ) $$ h with ⟨$, $⟩

@[rocq_alias dimsum.core.iris.sim.mstate_var_agree]
theorem mstate_var_agree (γ : MName S) (σ₁ σ₂ : S) :
    ⊢ γ ⤳ σ₁ -∗ γ ⤳ σ₂ -∗ ⌜σ₁ = σ₂⌝ := by
  unfold mstate_var
  iintro h₁ h₂
  icases ghost_var_agree $$ h₁ h₂ with %h
  ipureintro
  exact eq_of_heq (MStateVarType.mk.inj h).2

end mstate

@[rocq_alias dimsum.core.iris.sim.accessible]
def accessible {GF : BundledGFunctors.{u,u,u}} {A B : Type _} (P : A → IProp GF)
    (PL : A → B → IProp GF) : IProp GF :=
  iprop(∀ a, P a ==∗ ∃ b, PL a b ∗ (∀ a', PL a' b ==∗ P a'))

/-! ## Impredicative loops with an arbitrary body (137–237) -/

section loop
variable {PROP : Type u} [BI PROP] {A : Type v}
local bi PROP

@[rocq_alias dimsum.core.iris.sim.bi_loop_pre]
def bi_loop_pre (body : (A → PROP) → A → PROP) (loop : A → PROP) (a : A) : PROP :=
  iprop(∃ Φ, □ (∀ x, Φ x -∗ loop x) ∗ body Φ a)

@[rocq_alias dimsum.core.iris.sim.bi_loop_pre_ne]
instance bi_loop_pre_ne [OFE A] [OFE.Discrete A] (body : (A → PROP) → A → PROP) :
    NonExpansive₂ (bi_loop_pre body) where
  ne _ _ _ h _ _ e := by
    cases discrete e
    exact BI.exists_ne fun _ =>
      BI.sep_ne.ne (intuitionistically_ne.ne (BI.forall_ne fun x => BI.wand_ne.ne .rfl (h x))) .rfl

@[rocq_alias dimsum.core.iris.sim.bi_loop_pre_mono]
theorem bi_loop_pre_mono (body : (A → PROP) → A → PROP) (loop₁ loop₂ : A → PROP) :
    ⊢ (□ (∀ a, loop₁ a -∗ loop₂ a) →
      ∀ a, bi_loop_pre body loop₁ a -∗ bi_loop_pre body loop₂ a) := by
  unfold bi_loop_pre
  iintro #hi %a ⟨%Φ,#hΦ,h⟩
  iexists Φ
  iframe h
  iintro !> %x hx
  iapply hi $$ %x
  iapply hΦ $$ %x hx

@[rocq_alias dimsum.core.iris.sim.bi_loop_pre_monotone]
local instance bi_loop_pre_monotone [OFE A] [OFE.Discrete A] (body : (A → PROP) → A → PROP) :
    BIMonoPred (bi_loop_pre body) where
  mono_pred {_ _} _ _ := by
    iintro #hi %x h
    iapply bi_loop_pre_mono $$ [] %x h
    iintro !> %y hy
    iapply hi $$ %y hy
  mono_pred_ne := NonExpansive₂.ne_right (bi_loop_pre body) _

@[rocq_alias dimsum.core.iris.sim.bi_loop]
def bi_loop (body : (A → PROP) → A → PROP) (a : A) : PROP :=
  letI : OFE A := OFE.ofDiscrete _
  bi_least_fixpoint (bi_loop_pre body) a

@[rocq_alias dimsum.core.iris.sim.bi_loop_eq]
theorem bi_loop_eq (body : (A → PROP) → A → PROP) (a : A) :
    bi_loop body a ⊣⊢ bi_loop_pre body (bi_loop body) a := by
  letI : OFE A := OFE.ofDiscrete _
  letI : OFE.Discrete A := ⟨fun h => h⟩
  exact BiEntails.of_eq (least_fixpoint_unfold (bi_loop_pre body) (x := a))

@[rocq_alias dimsum.core.iris.sim.bi_loop_unfold]
theorem bi_loop_unfold (body : (A → PROP) → A → PROP) (a : A) :
    body (bi_loop body) a ⊢ bi_loop body a := by
  refine Entails.trans ?_ (bi_loop_eq body a).mpr
  unfold bi_loop_pre
  iintro h
  iexists bi_loop body
  iframe h
  iintro !> %x hx
  iexact hx

@[rocq_alias dimsum.core.iris.sim.bi_loop_strong_ind]
theorem bi_loop_strong_ind (R : ((A → PROP) → A → PROP) → A → PROP) :
    ⊢ (□ ∀ body Φ y, (□ ∀ x, Φ x -∗ R body x ∧ bi_loop body x) -∗ body Φ y -∗ R body y) -∗
      ∀ body a, bi_loop body a -∗ R body a := by
  letI : OFE A := OFE.ofDiscrete _
  letI : OFE.Discrete A := ⟨fun h => h⟩
  iintro #hpre %body %a h
  unfold bi_loop
  iapply least_fixpoint_ind (bi_loop_pre body) (R body) $$ [] %a h
  iintro !> %y
  ieval (unfold bi_loop_pre)
  iintro ⟨%Φ,#hΦ,hy⟩
  iapply hpre $$ %body %Φ %y [] hy
  imodintro
  ieval (unfold bi_loop_pre)
  iexact hΦ

@[rocq_alias dimsum.core.iris.sim.bi_loop_ind]
theorem bi_loop_ind (R : ((A → PROP) → A → PROP) → A → PROP) :
    ⊢ (□ ∀ body Φ y, (□ ∀ x, Φ x -∗ R body x) -∗ body Φ y -∗ R body y) -∗
      ∀ body a, bi_loop body a -∗ R body a := by
  iintro #hpre %body %a h
  iapply bi_loop_strong_ind R $$ [] %body %a h
  iintro !> %b %Φ %y #ih hy
  iapply hpre $$ %b %Φ %y [] hy
  iintro !> %x hx
  icases ih $$ %x hx with ⟨h,-⟩
  iexact h

@[rocq_alias dimsum.core.iris.sim.bi_loop_ind_fixed]
theorem bi_loop_ind_fixed (R : A → PROP) (body : (A → PROP) → A → PROP) :
    ⊢ (□ ∀ Φ y, (□ ∀ x, Φ x -∗ R x) -∗ body Φ y -∗ R y) -∗
      ∀ a, bi_loop body a -∗ R a := by
  iintro #hpre %a h
  let R' (b : (A → PROP) → A → PROP) (x : A) :=
    iprop((□ ∀ P y, b P y -∗ body P y) -∗ R x)
  ihave h' : (∀ b x, bi_loop b x -∗ R' b x) $$ []
  · iapply bi_loop_ind R'
    iintro !> %b %Φ %y #ih hy
    unfold R'
    iintro #himpl
    iapply hpre $$ %Φ %y [] [hy]
    · iintro !> %x hx
      iapply ih $$ %x hx
      imodintro
      iexact himpl
    · iapply himpl $$ %Φ %y hy
  unfold R'
  iapply h' $$ %body %a h
  iintro !> %P %y hP
  iexact hP

end loop

section coind
variable {A : Type u} {GF : BundledGFunctors.{s+1,s+1,s+1}} [OrdLaterGS GF]
local bi (IProp GF)

@[rocq_alias dimsum.core.iris.sim.bi_loop_coind]
theorem bi_loop_coind (INV : A → IProp GF) (body : (A → IProp GF) → A → IProp GF) :
    ⊢ ord_later_ctx -∗
      (□ ∀ a Φ, ▷ₒ (∀ x, INV x -∗ Φ x) -∗ INV a -∗ body Φ a) -∗
      ∀ a, INV a -∗ bi_loop body a := by
  iintro #hctx #hpre
  iapply ord_loeb $$ hctx
  iintro !> #ih %a hinv
  iapply (bi_loop_eq body a).mpr
  unfold bi_loop_pre
  iexists INV
  isplitr [hinv]
  · iintro !> %x hx
    iapply bi_loop_unfold
    iapply hpre $$ %x %(bi_loop body) ih hx
  · iapply hpre $$ %a %INV [] hinv
    iintro !> %x hx
    iexact hx

end coind

/-! ## Hotpot ghost signature and side (239–276) -/

@[rocq_alias dimsum.core.iris.sim.dimsumPreG]
class DimsumPreG (GF : BundledGFunctors.{s+1,s+1,s+1}) where
  dimsum_pre_invG : InvGpreS GF
  dimsum_pre_ord_laterG : OrdLaterPreG GF
  dimsum_pre_mstateG : MStateG GF

attribute [rocq_alias dimsum.core.iris.sim.DimsumPreG] DimsumPreG.mk
attribute [rocq_alias dimsum.core.iris.sim.dimsum_pre_invG] DimsumPreG.dimsum_pre_invG
attribute [rocq_alias dimsum.core.iris.sim.dimsum_pre_ord_laterG] DimsumPreG.dimsum_pre_ord_laterG
attribute [rocq_alias dimsum.core.iris.sim.dimsum_pre_mstateG] DimsumPreG.dimsum_pre_mstateG
export DimsumPreG (dimsum_pre_invG dimsum_pre_ord_laterG dimsum_pre_mstateG)
attribute [reducible, instance] DimsumPreG.dimsum_pre_invG DimsumPreG.dimsum_pre_ord_laterG DimsumPreG.dimsum_pre_mstateG

@[rocq_alias dimsum.core.iris.sim.dimsumGS]
class DimsumGS (GF : BundledGFunctors.{s+1,s+1,s+1}) where
  dimsum_invGS : InvGS GF
  dimsum_ord_laterGS : OrdLaterGS GF
  dimsum_mstateG : MStateG GF

attribute [rocq_alias dimsum.core.iris.sim.DimsumGS] DimsumGS.mk
attribute [rocq_alias dimsum.core.iris.sim.dimsum_invGS] DimsumGS.dimsum_invGS
attribute [rocq_alias dimsum.core.iris.sim.dimsum_ord_laterGS] DimsumGS.dimsum_ord_laterGS
attribute [rocq_alias dimsum.core.iris.sim.dimsum_mstateG] DimsumGS.dimsum_mstateG
export DimsumGS (dimsum_invGS dimsum_ord_laterGS dimsum_mstateG)
attribute [reducible, instance] DimsumGS.dimsum_invGS DimsumGS.dimsum_ord_laterGS DimsumGS.dimsum_mstateG

@[rocq_alias dimsum.core.iris.sim.«dimsumΣ»]
def «dimsumΣ» : GFunctors.{s+1} := «ord_laterΣ» ++ «invΣ» ++ «mstateΣ»

@[instance, rocq_alias dimsum.core.iris.sim.«subG_dimsumΣ»]
opaque «subG_dimsumΣ» (GF : BundledGFunctors.{s+1,s+1,s+1})
    [h : SubG «dimsumΣ» GF] : DimsumPreG GF := {
  dimsum_pre_invG := «subG_invΣ» GF (h := h.left.right)
  dimsum_pre_ord_laterG := «subG_ord_laterΣ» GF (h := h.left.left)
  dimsum_pre_mstateG := «subG_mstateΣ» GF (h := h.right)
}

@[rocq_alias dimsum.core.iris.sim.tgt_src]
inductive TgtSrc where
  | Tgt
  | Src

attribute [rocq_alias dimsum.core.iris.sim.Tgt] TgtSrc.Tgt
attribute [rocq_alias dimsum.core.iris.sim.Src] TgtSrc.Src
export TgtSrc (Tgt Src)

section side
variable {GF : BundledGFunctors.{s+1,s+1,s+1}} [OrdLaterGS GF]
local bi (IProp GF)

abbrev ts_ord_later (ts : TgtSrc) (P : IProp GF) : IProp GF :=
  match ts with
  | Tgt => ord_later P
  | Src => P

scoped syntax:72 "▷ₒ? " term:max ppSpace term:72 : term
macro_rules
  | `(▷ₒ? $ts $P) => `(ts_ord_later $ts iprop($P))

@[rocq_alias dimsum.core.iris.sim.elim_modal_ord_later_ts]
instance elim_modal_ord_later_ts (ts : TgtSrc) p io (P Q : IProp GF) :
    ElimModal True p io false (▷ₒ? ts P) P (▷ₒ? ts Q) Q where
  elim_modal _ := by
    refine (sep_mono_left intuitionisticallyIf_elim).trans ?_
    iintro ⟨hp,hq⟩
    cases ts <;> simp only [ts_ord_later]
    · imodintro
      iapply hq $$ hp
    · iapply hq $$ hp

@[rocq_alias dimsum.core.iris.sim.from_modal_ord_later_ts]
instance from_modal_ord_later_ts (ts : TgtSrc) io (P : IProp GF) :
    FromModal io modality_id True (▷ₒ? ts P) (▷ₒ? ts P) P where
  from_modal _ := by
    change P ⊢ ▷ₒ? ts P
    iintro hp
    cases ts <;> simp only [ts_ord_later]
    · imodintro
      iexact hp
    · iexact hp

end side

/-! ## Side-dependent connectives (278–473) -/

section connectives
variable {GF : BundledGFunctors.{u,u,u}}
local bi (IProp GF)

@[rocq_alias dimsum.core.iris.sim.ts_ex_all]
def ts_ex_all {A : Type v} (ts : TgtSrc) (P : A → IProp GF) : IProp GF :=
  match ts with
  | Tgt => iprop(∃ x, P x)
  | Src => iprop(∀ x, P x)

@[rocq_alias dimsum.core.iris.sim.ts_all_ex]
def ts_all_ex {A : Type v} (ts : TgtSrc) (P : A → IProp GF) : IProp GF :=
  match ts with
  | Tgt => iprop(∀ x, P x)
  | Src => iprop(∃ x, P x)

@[rocq_alias dimsum.core.iris.sim.ts_star_wand]
def ts_star_wand (ts : TgtSrc) (P₁ P₂ : IProp GF) : IProp GF :=
  match ts with
  | Tgt => iprop(P₁ ∗ P₂)
  | Src => iprop(P₁ -∗ P₂)

@[rocq_alias dimsum.core.iris.sim.ts_wand_star]
def ts_wand_star (ts : TgtSrc) (P₁ P₂ : IProp GF) : IProp GF :=
  match ts with
  | Tgt => iprop(P₁ -∗ P₂)
  | Src => iprop(P₁ ∗ P₂)

@[rocq_alias dimsum.core.iris.sim.ts_or_and]
def ts_or_and (ts : TgtSrc) (P₁ P₂ : IProp GF) : IProp GF :=
  match ts with
  | Tgt => iprop(P₁ ∨ P₂)
  | Src => iprop(P₁ ∧ P₂)

@[rocq_alias dimsum.core.iris.sim.ts_and_or]
def ts_and_or (ts : TgtSrc) (P₁ P₂ : IProp GF) : IProp GF :=
  match ts with
  | Tgt => iprop(P₁ ∧ P₂)
  | Src => iprop(P₁ ∨ P₂)

@[rocq_alias dimsum.core.iris.sim.ts_false_true]
def ts_false_true (ts : TgtSrc) : IProp GF :=
  match ts with
  | Tgt => iprop(False)
  | Src => iprop(True)

section
open Lean

/-- The side belongs to the whole binder list. In particular a new
binder named like the side must not switch the inner quantifier. -/
meta def withChoiceSide (f side : Term) (k : Term → MacroM Term) : MacroM Term := do
  let body ← k (← `($f chosen))
  `(let chosen : TgtSrc := $side; $body)

scoped macro:lead "∃/∀{" ts:term "} " xs:choiceBinder+ ", " P:term:0 : term => do
  withChoiceSide (← `(ts_ex_all)) ts fun f => do
    expandChoices f xs (← `(iprop($P)))
scoped macro:lead "∀/∃{" ts:term "} " xs:choiceBinder+ ", " P:term:0 : term => do
  withChoiceSide (← `(ts_all_ex)) ts fun f => do
    expandChoices f xs (← `(iprop($P)))

scoped macro:lead "∃/∀{" ts:term "} " xs:Lean.binderIdent+ " : " A:term ", " P:term:0 : term => do
  withChoiceSide (← `(ts_ex_all)) ts fun f => do
    return ⟨← expandExplicitBindersAux f (xs.map (·.raw)) (some A) (← `(iprop($P)))⟩
scoped macro:lead "∀/∃{" ts:term "} " xs:Lean.binderIdent+ " : " A:term ", " P:term:0 : term => do
  withChoiceSide (← `(ts_all_ex)) ts fun f => do
    return ⟨← expandExplicitBindersAux f (xs.map (·.raw)) (some A) (← `(iprop($P)))⟩

end

scoped syntax:35 term:36 " ∗/-∗{" term "} " term:35 : term
scoped syntax:35 term:36 " -∗/∗{" term "} " term:35 : term
scoped syntax:35 term:36 " ∨/∧{" term "} " term:35 : term
scoped syntax:35 term:36 " ∧/∨{" term "} " term:35 : term
scoped notation "False/True{" ts "}" => ts_false_true ts

macro_rules
  | `($P ∗/-∗{$ts} $Q) => `(ts_star_wand $ts iprop($P) iprop($Q))
  | `($P -∗/∗{$ts} $Q) => `(ts_wand_star $ts iprop($P) iprop($Q))
  | `($P ∨/∧{$ts} $Q) => `(ts_or_and $ts iprop($P) iprop($Q))
  | `($P ∧/∨{$ts} $Q) => `(ts_and_or $ts iprop($P) iprop($Q))

@[rocq_alias dimsum.core.iris.sim.ts_all_ex_wand]
theorem ts_all_ex_wand {A : Type v} (ts : TgtSrc) (P Q : A → IProp GF) :
    ⊢ (∀/∃{ts} x : A, P x) -∗ (∀ x, P x -∗ Q x) -∗ (∀/∃{ts} x, Q x) := by
  cases ts <;> simp only [ts_all_ex]
  · iintro hp hw %x
    iapply hw $$ %x
    iapply hp $$ %x
  · iintro ⟨%x,hp⟩ hw
    iexists x
    iapply hw $$ %x hp

@[rocq_alias dimsum.core.iris.sim.ts_ex_all_wand]
theorem ts_ex_all_wand {A : Type v} (ts : TgtSrc) (P Q : A → IProp GF) :
    ⊢ (∃/∀{ts} x : A, P x) -∗ (∀ x, P x -∗ Q x) -∗ (∃/∀{ts} x, Q x) := by
  cases ts <;> simp only [ts_ex_all]
  · iintro ⟨%x,hp⟩ hw
    iexists x
    iapply hw $$ %x hp
  · iintro hp hw %x
    iapply hw $$ %x
    iapply hp $$ %x

@[rocq_alias dimsum.core.iris.sim.ts_star_wand_wand]
theorem ts_star_wand_wand (ts : TgtSrc) (P₁ P Q : IProp GF) :
    ⊢ (P₁ ∗/-∗{ts} P) -∗ (P -∗ Q) -∗ (P₁ ∗/-∗{ts} Q) := by
  cases ts <;> simp only [ts_star_wand]
  · iintro ⟨h₁,hp⟩ hw
    iframe h₁
    iapply hw $$ hp
  · iintro hp hw h₁
    iapply hw
    iapply hp $$ h₁

@[rocq_alias dimsum.core.iris.sim.ts_wand_star_wand]
theorem ts_wand_star_wand (ts : TgtSrc) (P₁ P Q : IProp GF) :
    ⊢ (P₁ -∗/∗{ts} P) -∗ (P -∗ Q) -∗ (P₁ -∗/∗{ts} Q) := by
  cases ts <;> simp only [ts_wand_star]
  · iintro hp hw h₁
    iapply hw
    iapply hp $$ h₁
  · iintro ⟨h₁,hp⟩ hw
    iframe h₁
    iapply hw $$ hp

@[rocq_alias dimsum.core.iris.sim.ts_wand_star_wand_iff]
theorem ts_wand_star_wand_iff (ts : TgtSrc) (P₁ P₂ P Q : IProp GF) :
    ⊢ (P₁ ∗-∗ P₂) -∗ (P₁ -∗/∗{ts} P) -∗ (P -∗ Q) -∗ (P₂ -∗/∗{ts} Q) := by
  iintro he h hw
  iapply ts_wand_star_wand ts P₂ P Q $$ [he h] hw
  cases ts <;> simp only [ts_wand_star]
  · iintro h₂
    iapply h
    icases he with ⟨-,he⟩
    iapply he $$ h₂
  · icases h with ⟨h₁,hp⟩
    icases he with ⟨he,-⟩
    iframe hp
    iapply he $$ h₁

@[rocq_alias dimsum.core.iris.sim.ts_or_and_wand]
theorem ts_or_and_wand (ts : TgtSrc) (P₁ P₂ Q₁ Q₂ : IProp GF) :
    ⊢ (P₁ ∨/∧{ts} P₂) -∗ ((P₁ -∗ Q₁) ∧ (P₂ -∗ Q₂)) -∗ (Q₁ ∨/∧{ts} Q₂) := by
  cases ts <;> simp only [ts_or_and]
  · iintro (h|h) hw
    · ileft
      icases hw with ⟨hw,-⟩
      iapply hw $$ h
    · iright
      icases hw with ⟨-,hw⟩
      iapply hw $$ h
  · exact and_parallel

@[rocq_alias dimsum.core.iris.sim.ts_or_and_left]
theorem ts_or_and_left (ts : TgtSrc) (Q₁ Q₂ : IProp GF) :
    ⊢ ((⌜ts = Src⌝ -∗ Q₂) ∧ Q₁) -∗ (Q₁ ∨/∧{ts} Q₂) := by
  cases ts <;> simp only [ts_or_and]
  · iintro ⟨-,h⟩
    ileft
    iexact h
  · iintro h
    isplit
    · icases h with ⟨-,h⟩
      iexact h
    · icases h with ⟨h,-⟩
      iapply h $$ %True.intro

@[rocq_alias dimsum.core.iris.sim.ts_or_and_right]
theorem ts_or_and_right (ts : TgtSrc) (Q₁ Q₂ : IProp GF) :
    ⊢ ((⌜ts = Src⌝ -∗ Q₁) ∧ Q₂) -∗ (Q₁ ∨/∧{ts} Q₂) := by
  cases ts <;> simp only [ts_or_and]
  · iintro ⟨-,h⟩
    iright
    iexact h
  · iintro h
    isplit
    · icases h with ⟨h,-⟩
      iapply h $$ %True.intro
    · icases h with ⟨-,h⟩
      iexact h

@[rocq_alias dimsum.core.iris.sim.ts_and_or_wand]
theorem ts_and_or_wand (ts : TgtSrc) (P₁ P₂ Q₁ Q₂ : IProp GF) :
    ⊢ (P₁ ∧/∨{ts} P₂) -∗ ((P₁ -∗ Q₁) ∧ (P₂ -∗ Q₂)) -∗ (Q₁ ∧/∨{ts} Q₂) := by
  cases ts <;> simp only [ts_and_or]
  · exact and_parallel
  · iintro (h|h) hw
    · ileft
      icases hw with ⟨hw,-⟩
      iapply hw $$ h
    · iright
      icases hw with ⟨-,hw⟩
      iapply hw $$ h

@[rocq_alias dimsum.core.iris.sim.ts_ex_all_bool]
theorem ts_ex_all_bool (ts : TgtSrc) (P : Bool → IProp GF) :
    (∃/∀{ts} x, P x) ⊣⊢ (P true ∨/∧{ts} P false) := by
  cases ts <;> simp only [ts_ex_all,ts_or_and] <;> constructor
  · iintro ⟨%b,h⟩
    cases b
    · iright
      iexact h
    · ileft
      iexact h
  · iintro (h|h)
    · iexists true
      iexact h
    · iexists false
      iexact h
  · iintro h
    isplit
    · iapply h $$ %true
    · iapply h $$ %false
  · iintro h %b
    cases b
    · icases h with ⟨-,h⟩
      iexact h
    · icases h with ⟨h,-⟩
      iexact h

@[rocq_alias dimsum.core.iris.sim.ts_ex_all_to_all]
theorem ts_ex_all_to_all {A : Type v} [Inhabited A] (ts : TgtSrc) (P : A → IProp GF) :
    (∀ x, P x) ⊢ (∃/∀{ts} x, P x) := by
  cases ts <;> simp only [ts_ex_all]
  · iintro h
    iexists default
    iapply h $$ %default
  · exact .rfl

@[rocq_alias dimsum.core.iris.sim.elim_modal_ts_wand_star_persistent]
instance elim_modal_ts_wand_star_persistent (ts : TgtSrc) io (P Q R : IProp GF) :
    ElimModal (Persistent P) false io false (P -∗/∗{ts} Q) iprop(P ∗ Q) (P -∗/∗{ts} R) R where
  elim_modal hpers := by
    cases ts <;> simp only [ts_wand_star,intuitionisticallyIf_false']
    · iintro ⟨h,ht⟩ #hp
      iapply ht
      iframe hp
      iapply h $$ hp
    · iintro ⟨⟨#hp,h⟩,ht⟩
      iframe hp
      iapply ht $$ [$hp $h]

@[rocq_alias dimsum.core.iris.sim.elim_modal_ts_wand_star]
instance (priority := low) elim_modal_ts_wand_star (ts : TgtSrc) io (P Q R : IProp GF) :
    ElimModal True false io false (P -∗/∗{ts} Q) Q (P -∗/∗{ts} R) R where
  elim_modal _ := by
    iintro ⟨hp,ht⟩
    iapply ts_wand_star_wand $$ hp ht

@[rocq_alias dimsum.core.iris.sim.elim_modal_ts_star_wand_persistent]
instance elim_modal_ts_star_wand_persistent (ts : TgtSrc) io (P Q R : IProp GF) :
    ElimModal (Persistent P) false io false (P ∗/-∗{ts} Q) iprop(P ∗ Q) (P ∗/-∗{ts} R) R where
  elim_modal hpers := by
    cases ts <;> simp only [ts_star_wand,intuitionisticallyIf_false']
    · iintro ⟨⟨#hp,h⟩,ht⟩
      iframe hp
      iapply ht $$ [$hp $h]
    · iintro ⟨h,ht⟩ #hp
      iapply ht
      iframe hp
      iapply h $$ hp

@[rocq_alias dimsum.core.iris.sim.elim_modal_ts_star_wand]
instance (priority := low) elim_modal_ts_star_wand (ts : TgtSrc) io (P Q R : IProp GF) :
    ElimModal True false io false (P ∗/-∗{ts} Q) Q (P ∗/-∗{ts} R) R where
  elim_modal _ := by
    iintro ⟨hp,ht⟩
    iapply ts_star_wand_wand $$ hp ht

end connectives

/-! ## One target or source step (474–527) -/

section step
variable {GF : BundledGFunctors.{s+1,s+1,s+1}} [DimsumGS GF] {EV : Type e}
local bi (IProp GF)

@[rocq_alias dimsum.core.iris.sim.ts_step]
def ts_step (ts : TgtSrc) (m : ModTrans.{v,e} EV) (σ : m.m_state)
    (Φ : Option EV → m.m_state → IProp GF) : IProp GF :=
  iprop(∀/∃{ts} κ Pσ, ⌜m.m_step σ κ Pσ⌝ -∗/∗{ts}
    |={∅}=> (∃/∀{ts} σ', ⌜Pσ σ'⌝ ∗/-∗{ts} Φ κ σ'))

@[rocq_alias dimsum.core.iris.sim.ts_step_ne]
instance ts_step_ne (ts : TgtSrc) (m : ModTrans.{v,e} EV) (σ : m.m_state) :
    NonExpansive (ts_step (GF := GF) ts m σ) where
  ne n Φ Ψ h := by
    cases ts <;> simp only [ts_step,ts_all_ex,ts_wand_star,ts_ex_all,ts_star_wand]
    · exact BI.forall_ne fun κ => BI.forall_ne fun _ => BI.wand_ne.ne .rfl
        (BIFUpdate.ne.ne (BI.exists_ne fun x => BI.sep_ne.ne .rfl (h κ x)))
    · exact BI.exists_ne fun κ => BI.exists_ne fun _ => BI.sep_ne.ne .rfl
        (BIFUpdate.ne.ne (BI.forall_ne fun x => BI.wand_ne.ne .rfl (h κ x)))

@[rocq_alias dimsum.core.iris.sim.ts_step_wand_strong]
theorem ts_step_wand_strong (ts : TgtSrc) (m : ModTrans.{v,e} EV) (σ : m.m_state)
    (Φ Ψ : Option EV → m.m_state → IProp GF) :
    ⊢ ts_step ts m σ Φ -∗ (∀ κ σ', Φ κ σ' -∗ Ψ κ σ') -∗ ts_step ts m σ Ψ := by
  cases ts <;> simp only [ts_step,ts_all_ex,ts_wand_star,ts_ex_all,ts_star_wand]
  · iintro hd h %κ %p ha
    imod hd $$ %κ %p ha with ⟨%x,hx,hΦ⟩
    ihave hΨ := h $$ %κ %x hΦ
    imodintro
    iexists x
    iframe
  · iintro ⟨%κ,%p,hs,hb⟩ h
    iexists κ,p
    iframe hs
    imod hb with hb
    imodintro
    iintro %x ha
    ihave hΦ := hb $$ %x ha
    iapply h $$ %κ %x hΦ

@[rocq_alias dimsum.core.iris.sim.ts_step_wand]
theorem ts_step_wand (ts : TgtSrc) (m : ModTrans.{v,e} EV) (σ : m.m_state)
    (Φ Ψ : Option EV → m.m_state → IProp GF) :
    ⊢ ts_step ts m σ Φ -∗ (∀ κ σ', Φ κ σ' -∗ Ψ κ σ') -∗ ts_step ts m σ Ψ := by
  iintro h hw
  iapply ts_step_wand_strong $$ h
  iintro %κ %x h
  iapply hw $$ %κ %x h

@[rocq_alias dimsum.core.iris.sim.ts_step_det]
theorem ts_step_det (ts : TgtSrc) (m : ModTrans.{v,e} EV) (σ : m.m_state)
    (κ : Option EV) (σ' : m.m_state) (Pσ : m.m_state → Prop)
    (Φ : Option EV → m.m_state → IProp GF) (hstep : m.m_step σ κ Pσ)
    (hs : ∀ x, Pσ x → x = σ')
    (ht : ∀ κ' Pσ', m.m_step σ κ' Pσ' → κ' = κ ∧ Pσ' σ') :
    ⊢ Φ κ σ' -∗ ts_step ts m σ Φ := by
  cases ts <;> simp only [ts_step,ts_all_ex,ts_wand_star,ts_ex_all,ts_star_wand]
  · iintro hΦ %κ' %p %h
    obtain ⟨rfl,hp⟩ := ht _ _ h
    imodintro
    iexists σ'
    iframe hΦ
    ipureintro
    exact hp
  · iintro hΦ
    iexists κ,Pσ
    isplit
    · ipureintro
      exact hstep
    iintro !> %x %hx
    cases hs x hx
    iexact hΦ

@[rocq_alias dimsum.core.iris.sim.ts_step_dem]
theorem ts_step_dem {m : ModTrans.{v,e} EV} (P : m.m_state → Prop) (ts : TgtSrc)
    (σ : m.m_state) (κ : Option EV) (Pσ : m.m_state → Prop)
    (Φ : Option EV → m.m_state → IProp GF) (hstep : m.m_step σ κ Pσ)
    (hs : ∀ x, Pσ x → P x)
    (ht : ∀ κ' Pσ', m.m_step σ κ' Pσ' → ∃ x, κ' = κ ∧ P x ∧ Pσ' x) :
    ⊢ (∀ σ', ⌜P σ'⌝ -∗ Φ κ σ') -∗ ts_step ts m σ Φ := by
  cases ts <;> simp only [ts_step,ts_all_ex,ts_wand_star,ts_ex_all,ts_star_wand]
  · iintro hΦ %κ' %p %h
    obtain ⟨x,rfl,hx,hp⟩ := ht _ _ h
    imodintro
    iexists x
    isplit
    · ipureintro
      exact hp
    iapply hΦ $$ %x %hx
  · iintro hΦ
    iexists κ,Pσ
    isplit
    · ipureintro
      exact hstep
    iintro !> %x %hx
    iapply hΦ $$ %x %(hs x hx)

end step

/-! ## The raw unary simulation (530–649) -/

section raw
variable {GF : BundledGFunctors.{s+1,s+1,s+1}} {EV : Type e} [DimsumGS GF]
  (ts : TgtSrc) (m : ModTrans.{v,e} EV)
local bi (IProp GF)

local instance : OFE m.m_state := OFE.ofDiscrete _

local notation "Post" => Option EV → m.m_state → IProp GF

@[rocq_alias dimsum.core.iris.sim.sim_gen_raw_pre]
def sim_gen_raw_pre (inner : m.m_state → (Post) → IProp GF) (σ : m.m_state)
    (π : Post) : IProp GF :=
  iprop(|={∅}=> (π none σ ∨ ts_step ts m σ (fun κ σ' =>
    ▷ₒ? ts (|={∅}=> (match κ with | some _ => π κ σ' | none => inner σ' π)))))

@[rocq_alias dimsum.core.iris.sim.sim_gen_raw_pre_ne]
theorem sim_gen_raw_pre_ne (n : Nat) {inner₁ inner₂ : m.m_state → (Post) → IProp GF}
    (hr : ∀ x y, x = y → ∀ p q, p ≡{n}≡ q → inner₁ x p ≡{n}≡ inner₂ y q)
    {σ₁ σ₂ : m.m_state} (he : σ₁ = σ₂) {π₁ π₂ : Post} (h : π₁ ≡{n}≡ π₂) :
    sim_gen_raw_pre ts m inner₁ σ₁ π₁ ≡{n}≡ sim_gen_raw_pre ts m inner₂ σ₂ π₂ := by
  subst σ₂
  unfold sim_gen_raw_pre
  refine BIFUpdate.ne.ne (BI.or_ne.ne (h none σ₁) ((ts_step_ne ts m σ₁).ne ?_))
  intro κ x
  have hn : NonExpansive (ts_ord_later (GF := GF) ts) := by
    cases ts
    · exact ord_later_ne
    · exact id_ne
  refine hn.ne (BIFUpdate.ne.ne ?_)
  cases κ with
  | some k => exact h (some k) x
  | none => exact hr x x rfl π₁ π₂ h

@[rocq_alias dimsum.core.iris.sim.sim_gen_raw_pre_mono]
theorem sim_gen_raw_pre_mono (inner₁ inner₂ : m.m_state → (Post) → IProp GF) :
    ⊢ (□ (∀ σ π, inner₁ σ π -∗ inner₂ σ π) →
      ∀ σ π, sim_gen_raw_pre ts m inner₁ σ π -∗ sim_gen_raw_pre ts m inner₂ σ π) := by
  iintro #hi %σ %π hsim
  unfold sim_gen_raw_pre
  imod hsim with (hp|hs)
  · imodintro
    ileft
    iexact hp
  · imodintro
    iright
    iapply ts_step_wand $$ hs
    iintro %κ %x hx
    imod hx with hx
    cases κ
    · imod hx with hx
      imodintro
      iapply hi $$ %x %π hx
    · iexact hx

abbrev SimGenRaw.functional (r : m.m_state × (Post) → IProp GF) :=
  Function.uncurry (sim_gen_raw_pre ts m (Function.curry r))

@[rocq_alias dimsum.core.iris.sim.sim_gen_raw_pre_monotone]
local instance sim_gen_raw_pre_monotone :
    BIMonoPred (SimGenRaw.functional (GF := GF) ts m) where
  mono_pred {X Y} _ _ := by
    iintro #hi %⟨σ,π⟩ hsim
    simp only [SimGenRaw.functional, Function.uncurry]
    iapply sim_gen_raw_pre_mono $$ [] %σ %π hsim
    iintro !> %x %p h
    simp only [Function.curry]
    iapply hi $$ %(x,p) h
  mono_pred_ne {X} hX := by
    constructor
    rintro n ⟨σ₁,π₁⟩ ⟨σ₂,π₂⟩ ⟨he,hp⟩
    exact sim_gen_raw_pre_ne ts m n (fun _ _ e _ _ h => hX.ne ⟨e,h⟩) he hp

@[rocq_alias dimsum.core.iris.sim.sim_gen_raw]
def sim_gen_raw : m.m_state → (Post) → IProp GF :=
  Function.curry (bi_least_fixpoint (SimGenRaw.functional ts m))

@[rocq_alias dimsum.core.iris.sim.sim_gen_raw_ne]
instance sim_gen_raw_ne : NonExpansive₂ (sim_gen_raw (GF := GF) ts m) :=
  NonExpansive.curry inferInstance

@[rocq_alias dimsum.core.iris.sim.sim_gen_raw_unfold]
theorem sim_gen_raw_unfold (σ : m.m_state) (π : Post) :
    sim_gen_raw ts m σ π ⊣⊢ sim_gen_raw_pre ts m (sim_gen_raw ts m) σ π :=
  BiEntails.of_eq (least_fixpoint_unfold (SimGenRaw.functional ts m) (x := (σ,π)))

@[rocq_alias dimsum.core.iris.sim.sim_gen_raw_ind]
theorem sim_gen_raw_ind (R : m.m_state → (Post) → IProp GF) (hne : NonExpansive₂ R) :
    ⊢ (□ ∀ σ π, sim_gen_raw_pre ts m R σ π -∗ R σ π) -∗
      ∀ σ π, sim_gen_raw ts m σ π -∗ R σ π := by
  letI : NonExpansive (fun x : m.m_state × (Post) => R x.1 x.2) := hne.uncurry
  iintro #hpre %σ %π hsim
  simp only [sim_gen_raw, Function.curry]
  iapply least_fixpoint_ind (SimGenRaw.functional ts m) (fun x => R x.1 x.2) $$ [] %(σ,π) hsim
  iintro !> %⟨x,p⟩ h
  simp only [SimGenRaw.functional,Function.uncurry]
  iapply hpre $$ %x %p
  iapply sim_gen_raw_pre_mono $$ [] %x %p h
  iintro !> %y %q
  simp only [Function.curry]
  iintro ⟨h,-⟩
  iexact h

@[rocq_alias dimsum.core.iris.sim.sim_gen_raw_bind]
theorem sim_gen_raw_bind (σ : m.m_state) (π : Post) :
    ⊢ sim_gen_raw ts m σ (fun κ x => iprop(π κ x ∨ ⌜κ = none⌝ ∗ sim_gen_raw ts m x π)) -∗
      sim_gen_raw ts m σ π := by
  let F (x : m.m_state) (Ψ : Post) :=
    iprop(∀ p : (Post), (∀ κ y, Ψ κ y -∗ p κ y ∨ ⌜κ = none⌝ ∗ sim_gen_raw ts m y p) -∗
      sim_gen_raw ts m x p)
  have hn : NonExpansive₂ F := by
    constructor
    intro n x y he Ψ Ψ' hd
    obtain rfl := show x = y from he
    exact BI.forall_ne fun _ => BI.wand_ne.ne
      (BI.forall_ne fun k => BI.forall_ne fun z => BI.wand_ne.ne (hd k z) .rfl) .rfl
  iintro hπ
  ihave hgen : (∀ p, sim_gen_raw ts m σ p -∗ F σ p) $$ []
  · iintro %p hsim
    iapply sim_gen_raw_ind ts m F hn $$ [] %σ %p hsim
    iintro !> %x %Ψ hsim
    unfold F
    iintro %q hc
    iapply (sim_gen_raw_unfold ts m x q).mpr
    unfold sim_gen_raw_pre
    imod hsim with (h|hs)
    · icases hc $$ %none %x h with (hp|⟨-,hc⟩)
      · imodintro
        ileft
        iexact hp
      · ihave hc := (sim_gen_raw_unfold ts m x q).mp $$ hc
        unfold sim_gen_raw_pre
        iexact hc
    · imodintro
      iright
      iapply ts_step_wand $$ hs
      iintro %κ %y h
      imod h with h
      imod h with h
      cases κ with
      | some k =>
        icases hc $$ %(some k) %y h with (h|⟨%he,-⟩)
        · imodintro
          iexact h
        · cases he
      | none =>
        imodintro
        iapply h $$ %q hc
  unfold F
  iapply hgen $$ %_ hπ %π
  iintro %κ %y h
  iexact h

@[rocq_alias dimsum.core.iris.sim.sim_gen_raw_wand_strong]
theorem sim_gen_raw_wand_strong (σ : m.m_state) (π Ψ : Post) :
    ⊢ sim_gen_raw ts m σ π -∗ (∀ κ x, π κ x ={∅}=∗ Ψ κ x) -∗ sim_gen_raw ts m σ Ψ := by
  let F (x : m.m_state) (p : Post) :=
    iprop(∀ q : (Post), (∀ κ y, p κ y ={∅}=∗ q κ y) -∗ sim_gen_raw ts m x q)
  have hn : NonExpansive₂ F := by
    constructor
    intro n x y he p p' hd
    obtain rfl := show x = y from he
    exact BI.forall_ne fun _ => BI.wand_ne.ne
      (BI.forall_ne fun k => BI.forall_ne fun z => BI.wand_ne.ne (hd k z) .rfl) .rfl
  iintro hπ hw
  ihave hgen : (∀ p, sim_gen_raw ts m σ p -∗ F σ p) $$ []
  · iintro %p hsim
    iapply sim_gen_raw_ind ts m F hn $$ [] %σ %p hsim
    iintro !> %x %p' hsim
    unfold F
    iintro %q hc
    iapply (sim_gen_raw_unfold ts m x q).mpr
    unfold sim_gen_raw_pre
    imod hsim with (h|hs)
    · imod hc $$ %none %x h with h
      imodintro
      ileft
      iexact h
    · imodintro
      iright
      iapply ts_step_wand $$ hs
      iintro %κ %y h
      imod h with h
      imod h with h
      cases κ with
      | some k => iapply hc $$ %(some k) %y h
      | none =>
        imodintro
        iapply h $$ %q hc
  unfold F
  iapply hgen $$ %π hπ %Ψ hw

@[rocq_alias dimsum.core.iris.sim.sim_gen_raw_stop]
theorem sim_gen_raw_stop (σ : m.m_state) (π : Post) :
    ⊢ π none σ -∗ sim_gen_raw ts m σ π := by
  iintro hp
  iapply (sim_gen_raw_unfold ts m σ π).mpr
  unfold sim_gen_raw_pre
  imodintro
  ileft
  iexact hp

end raw

/-! ## Named handlers and sealing the unary judgment (651–739) -/

@[rocq_alias dimsum.core.iris.sim.ds_handler]
structure DSHandler {GF : BundledGFunctors.{s+1,s+1,s+1}} [DimsumGS GF]
    {EV : Type e} (cont : Bool) (ts : TgtSrc) (m : ModTrans.{v,e} EV) where
  ds_handler_name : MName m.m_state
  ds_handle : Option EV → m.m_state → IProp GF
  ds_handler_None : if cont then ∀ σ, ⊢ sim_gen_raw ts m σ ds_handle -∗ ds_handle none σ else True

attribute [rocq_alias dimsum.core.iris.sim.DsHandlerRaw] DSHandler.mk
attribute [rocq_alias dimsum.core.iris.sim.ds_handler_name] DSHandler.ds_handler_name
attribute [rocq_alias dimsum.core.iris.sim.ds_handle] DSHandler.ds_handle
attribute [rocq_alias dimsum.core.iris.sim.ds_handler_None] DSHandler.ds_handler_None
export DSHandler (ds_handler_name ds_handle ds_handler_None)

section handler
variable {GF : BundledGFunctors.{s+1,s+1,s+1}} [DimsumGS GF] {EV : Type e}
  {b : Bool} {ts : TgtSrc} {m : ModTrans.{v,e} EV}
local bi (IProp GF)

instance : CoeFun (DSHandler (GF := GF) b ts m) (fun _ => Option EV → m.m_state → IProp GF) where
  coe := ds_handle

@[rocq_alias dimsum.core.iris.sim.ds_handler_handle_rel]
def ds_handler_handle_rel (n : Nat) (h₁ h₂ : DSHandler (GF := GF) b ts m) : Prop :=
  h₁.ds_handle ≡{n}≡ h₂.ds_handle ∧ h₁.ds_handler_name = h₂.ds_handler_name

end handler

section simGen
variable {GF : BundledGFunctors.{s+1,s+1,s+1}} {EV : Type e} [DimsumGS GF]
  {ts : TgtSrc} {m : ModTrans.{v,e} EV} {b : Bool}
local bi (IProp GF)

@[rocq_alias dimsum.core.iris.sim.sim_gen_def]
def sim_gen_def (π : DSHandler (GF := GF) b ts m) (σ : m.m_state) : IProp GF :=
  sim_gen_raw ts m σ π.ds_handle

@[rocq_alias dimsum.core.iris.sim.sim_gen_aux]
opaque sim_gen_aux :
    {f : DSHandler (GF := GF) b ts m → m.m_state → IProp GF // f = sim_gen_def} := ⟨_,rfl⟩

@[rocq_alias dimsum.core.iris.sim.sim_gen]
def sim_gen : DSHandler (GF := GF) b ts m → m.m_state → IProp GF := sim_gen_aux.val

@[rocq_alias dimsum.core.iris.sim.sim_gen_unseal]
protected theorem sim_gen_unseal :
    sim_gen (GF := GF) (b := b) (ts := ts) (m := m) = sim_gen_def :=
  sim_gen_aux.property

@[rocq_alias dimsum.core.iris.sim.sim_gen_ne]
theorem sim_gen_ne (n : Nat) {π₁ π₂ : DSHandler (GF := GF) b ts m} (h : ds_handler_handle_rel n π₁ π₂)
    {σ₁ σ₂ : m.m_state} (e : σ₁ = σ₂) : sim_gen π₁ σ₁ ≡{n}≡ sim_gen π₂ σ₂ := by
  rw [DimSum.sim_gen_unseal]
  exact (sim_gen_raw_ne ts m).ne e h.1

@[rocq_alias dimsum.core.iris.sim.sim_gen_pre]
def sim_gen_pre (pre : (Option EV → m.m_state → IProp GF) → m.m_state → IProp GF)
    (π : DSHandler (GF := GF) b ts m) (σ : m.m_state) : IProp GF :=
  iprop(|={∅}=> (π none σ ∨ ts_step ts m σ (fun κ σ' =>
    ▷ₒ? ts (|={∅}=> (match κ with | some _ => π κ σ' | none => pre π σ')))))

end simGen

open DimSum (sim_gen_unseal)

scoped notation:50 σ:51 " ≈≈> " π:51 => sim_gen π σ

section handlerRules
variable {GF : BundledGFunctors.{s+1,s+1,s+1}} [DimsumGS GF] {EV : Type e}
  {b : Bool} {ts : TgtSrc} {m : ModTrans.{v,e} EV}
local bi (IProp GF)

@[rocq_alias dimsum.core.iris.sim.sim_gen_mapsto]
def sim_gen_mapsto (m : ModTrans.{v,e} EV) (σ : m.m_state)
    (H : DSHandler (GF := GF) b ts m → IProp GF) : IProp GF :=
  iprop(∀ π, H π -∗ σ ≈≈> π)

scoped notation:72 σ:73 " ⤇ " H:73 => sim_gen_mapsto _ σ H

@[rocq_alias dimsum.core.iris.sim.ds_handler_continue]
theorem ds_handler_continue {ts : TgtSrc} (π : DSHandler (GF := GF) true ts m) (σ : m.m_state) :
    ⊢ σ ≈≈> π -∗ π none σ := by
  rw [sim_gen_unseal]
  exact (show ∀ x, ⊢ sim_gen_raw ts m x π.ds_handle -∗ π none x from π.ds_handler_None) σ

@[rocq_alias dimsum.core.iris.sim.ds_handler_lift]
def ds_handler_lift (ts : TgtSrc) (π : Option EV → m.m_state → IProp GF) :
    DSHandler (GF := GF) false ts m := ⟨default,π,trivial⟩

@[rocq_alias dimsum.core.iris.sim.DsHandler]
def DsHandler (b : Bool) (ts : TgtSrc) (name : MName m.m_state)
    (handle : Option EV → m.m_state → IProp GF)
    (h : if b then ∀ σ, ⊢ sim_gen (ds_handler_lift (m := m) ts handle) σ -∗ handle none σ
      else True) : DSHandler (GF := GF) b ts m :=
  ⟨name,handle,by
    cases b
    · exact trivial
    · simp only [sim_gen_unseal,sim_gen_def,ds_handler_lift] at h
      exact h⟩

scoped notation:51 "⇑{" ts "} " π:51 => ds_handler_lift ts π
scoped notation:51 "⇑ₜ " π:51 => ds_handler_lift Tgt π
scoped notation:51 "⇑ₛ " π:51 => ds_handler_lift Src π
scoped notation:51 "⇑{" ts ", " trans "} " π:51 => ds_handler_lift (m := trans) ts π

private theorem ds_lift_apply (f : Option EV → m.m_state → IProp GF) :
    (ds_handler_lift (m := m) ts f).ds_handle = f := rfl

end handlerRules

/-! ## Unary proof rules (740–871) -/

section unary
variable {GF : BundledGFunctors.{s+1,s+1,s+1}} {EV : Type e} [DimsumGS GF]
  (b : Bool) (ts : TgtSrc) (m : ModTrans.{v,e} EV)
local bi (IProp GF)
local instance : OFE m.m_state := OFE.ofDiscrete _

@[rocq_alias dimsum.core.iris.sim.sim_gen_ind_weak]
theorem sim_gen_ind_weak (R : (Option EV → m.m_state → IProp GF) → m.m_state → IProp GF)
    (hne : NonExpansive₂ R) :
    ⊢ (□ ∀ b (π : DSHandler (GF := GF) b ts m) σ, sim_gen_pre R π σ -∗ R π.ds_handle σ) -∗
      ∀ (π : DSHandler (GF := GF) b ts m) σ, σ ≈≈> π -∗ R π.ds_handle σ := by
  iintro #hpre %π %σ hs
  simp only [sim_gen_unseal,sim_gen_def]
  have hn : NonExpansive₂ (fun x p => R p x) :=
    ⟨fun _ _ _ h _ _ hp => hne.ne hp h⟩
  iapply sim_gen_raw_ind ts m _ hn $$ [] %σ %_ hs
  iintro !> %x %p h
  ihave hl := hpre $$ %false %(⇑{ts,m} p) %x
  simp only [sim_gen_pre, sim_gen_raw_pre, ds_handler_lift]
  iapply hl $$ h

@[rocq_alias dimsum.core.iris.sim.sim_gen_wand_strong]
theorem sim_gen_wand_strong (σ : m.m_state) (π : DSHandler (GF := GF) b ts m)
    (b' : Bool) (Ψ : DSHandler (GF := GF) b' ts m) :
    ⊢ σ ≈≈> Ψ -∗ (∀ κ x, Ψ κ x ={∅}=∗ π κ x) -∗ σ ≈≈> π := by
  simp only [sim_gen_unseal,sim_gen_def]
  exact sim_gen_raw_wand_strong ts m σ Ψ.ds_handle π.ds_handle

@[rocq_alias dimsum.core.iris.sim.sim_gen_wand]
theorem sim_gen_wand (σ : m.m_state) (π : DSHandler (GF := GF) b ts m)
    (b' : Bool) (Ψ : DSHandler (GF := GF) b' ts m) :
    ⊢ σ ≈≈> Ψ -∗ (∀ κ x, Ψ κ x -∗ π κ x) -∗ σ ≈≈> π := by
  iintro h hw
  iapply sim_gen_wand_strong $$ h
  iintro %κ %x hx
  imodintro
  iapply hw $$ %κ %x hx

@[rocq_alias dimsum.core.iris.sim.sim_gen_bind]
theorem sim_gen_bind (σ : m.m_state) (π : DSHandler (GF := GF) b ts m) :
    ⊢ (σ ≈≈> ⇑{ts,m} (fun κ x => iprop(π κ x ∨ ⌜κ = none⌝ ∗ x ≈≈> π))) -∗
      σ ≈≈> π := by
  simp only [sim_gen_unseal,sim_gen_def,ds_handler_lift]
  exact sim_gen_raw_bind ts m σ π.ds_handle

@[rocq_alias dimsum.core.iris.sim.fupd_sim_gen]
theorem fupd_sim_gen (σ : m.m_state) (π : DSHandler (GF := GF) b ts m) :
    ⊢ (|={∅}=> σ ≈≈> π) -∗ σ ≈≈> π := by
  simp only [sim_gen_unseal,sim_gen_def]
  rw [(sim_gen_raw_unfold ts m σ π.ds_handle).to_eq]
  unfold sim_gen_raw_pre
  iintro hsim
  imod hsim with hsim
  iexact hsim

@[rocq_alias dimsum.core.iris.sim.bupd_sim_gen]
theorem bupd_sim_gen (σ : m.m_state) (π : DSHandler (GF := GF) b ts m) :
    ⊢ (|==> σ ≈≈> π) -∗ σ ≈≈> π := by
  iintro hsim
  iapply fupd_sim_gen
  imod hsim with hsim
  imodintro
  iexact hsim

@[rocq_alias dimsum.core.iris.sim.sim_gen_fupd]
theorem sim_gen_fupd (σ : m.m_state) (π : DSHandler (GF := GF) b ts m) :
    ⊢ (σ ≈≈> ⇑{ts,m} ({{ κ x, iprop(|={∅}=> π κ x) }})) -∗ σ ≈≈> π := by
  iintro h
  iapply sim_gen_wand_strong $$ h
  simp only [ds_handler_lift,curly_lambda2]
  iintro %κ %x hx
  iexact hx

@[rocq_alias dimsum.core.iris.sim.sim_gen_bupd]
theorem sim_gen_bupd (σ : m.m_state) (π : DSHandler (GF := GF) b ts m) :
    ⊢ (σ ≈≈> ⇑{ts,m} ({{ κ x, iprop(|==> π κ x) }})) -∗ σ ≈≈> π := by
  iintro h
  iapply sim_gen_wand_strong $$ h
  simp only [ds_handler_lift,curly_lambda2]
  iintro %κ %x hx
  imod hx with hx
  imodintro
  iexact hx

@[rocq_alias dimsum.core.iris.sim.elim_modal_fupd_sim_gen]
instance elim_modal_fupd_sim_gen p io (P : IProp GF) (σ : m.m_state) (π : DSHandler (GF := GF) b ts m) :
    ElimModal True p io false iprop(|={∅}=> P) P (σ ≈≈> π) (σ ≈≈> π) where
  elim_modal _ := by
    refine (sep_mono_left intuitionisticallyIf_elim).trans ?_
    iintro ⟨hp,ht⟩
    iapply fupd_sim_gen
    imod hp with hp
    imodintro
    iapply ht $$ hp

@[rocq_alias dimsum.core.iris.sim.elim_modal_bupd_sim_gen]
instance elim_modal_bupd_sim_gen p io (P : IProp GF) (σ : m.m_state) (π : DSHandler (GF := GF) b ts m) :
    ElimModal True p io false iprop(|==> P) P (σ ≈≈> π) (σ ≈≈> π) where
  elim_modal _ := by
    refine (sep_mono_left intuitionisticallyIf_elim).trans ?_
    iintro ⟨hp,ht⟩
    iapply fupd_sim_gen
    imod hp with hp
    imodintro
    iapply ht $$ hp

@[rocq_alias dimsum.core.iris.sim.is_except_0_fupd_sim_gen]
instance is_except_0_fupd_sim_gen (σ : m.m_state) (π : DSHandler (GF := GF) b ts m) :
    IsExcept0 (σ ≈≈> π) where
  is_except0 := by
    iintro h
    iapply fupd_sim_gen
    iapply BIFUpdate.except0
    iapply except0_mono fupd_intro $$ h

@[rocq_alias dimsum.core.iris.sim.sim_gen_ctx]
theorem sim_gen_ctx (σ : m.m_state) (π : DSHandler (GF := GF) b ts m) :
    ⊢ (ord_later_ctx -∗ σ ≈≈> π) -∗ σ ≈≈> π := by
  iintro h
  iapply fupd_sim_gen
  imod ord_later_ctx_intro with hc
  imodintro
  iapply h $$ hc

@[rocq_alias dimsum.core.iris.sim.sim_gen_stop]
theorem sim_gen_stop (σ : m.m_state) (π : DSHandler (GF := GF) b ts m) :
    ⊢ π none σ -∗ σ ≈≈> π := by
  rw [sim_gen_unseal]
  unfold sim_gen_def
  rw [(sim_gen_raw_unfold ts m σ π.ds_handle).to_eq]
  unfold sim_gen_raw_pre
  iintro h
  imodintro
  ileft
  iexact h

@[rocq_alias dimsum.core.iris.sim.sim_gen_step]
theorem sim_gen_step (π : DSHandler (GF := GF) b ts m) (σ : m.m_state) :
    ⊢ ts_step ts m σ (fun κ x =>
        ▷ₒ? ts (|={∅}=> (π κ x ∨ ⌜κ = none⌝ ∗ x ≈≈> π))) -∗ σ ≈≈> π := by
  iintro h
  simp only [sim_gen_unseal,sim_gen_def]
  iapply (sim_gen_raw_unfold ts m σ π.ds_handle).mpr
  unfold sim_gen_raw_pre
  imodintro
  iright
  iapply ts_step_wand $$ h
  iintro %κ %y h
  imod h with h
  imod h with h
  imodintro
  icases h with (h|⟨%he,h⟩)
  · cases κ with
    | some _ => iexact h
    | none => iapply sim_gen_raw_stop $$ h
  · subst κ
    iexact h

@[rocq_alias dimsum.core.iris.sim.sim_gen_step_end]
theorem sim_gen_step_end (σ : m.m_state) (π : DSHandler (GF := GF) b ts m) :
    ⊢ ts_step ts m σ (fun κ x => ▷ₒ? ts (|={∅}=> π κ x)) -∗ σ ≈≈> π := by
  iintro h
  iapply sim_gen_step
  iapply ts_step_wand $$ h
  iintro %κ %y h
  imod h with h
  imod h with h
  imodintro
  ileft
  iexact h

variable {b ts m} in
@[rocq_alias dimsum.core.iris.sim.sim_gen_include]
theorem sim_gen_include {EV' : Type _} {b' : Bool} (m' : ModTrans EV')
    (f : m.m_state → m'.m_state) (σ : m.m_state) (π : DSHandler (GF := GF) b ts m)
    (Γ : DSHandler (GF := GF) b' ts m') :
    let F := fun x (p : Option EV → m.m_state → IProp GF) =>
      iprop((∀ κ y, p κ y -∗ π κ y) -∗ (f x) ≈≈> Γ);
    ⊢ σ ≈≈> π -∗ (□ ∀ x Φ, sim_gen_raw_pre ts m F x Φ -∗ F x Φ) -∗ (f σ) ≈≈> Γ := by
  intro F
  iintro hsim #hrec
  ihave hgen : (∀ p : DSHandler (GF := GF) b ts m, σ ≈≈> p -∗ F σ p.ds_handle) $$ []
  · iintro %p h
    rw [sim_gen_unseal]
    unfold sim_gen_def
    have hn : NonExpansive₂ F := by
      constructor
      intro n x y e p p' hp
      obtain rfl := show x = y from e
      exact BI.wand_ne.ne (BI.forall_ne fun k =>
        BI.forall_ne fun z => BI.wand_ne.ne (hp k z) .rfl) .rfl
    iapply sim_gen_raw_ind ts m F hn $$ [] %σ %_ h
    imodintro
    iexact hrec
  unfold F
  iapply hgen $$ %π hsim
  iintro %κ %x h
  iexact h

end unary

/-! ## Target and source eliminations (874–964) -/

section elimination
variable {GF : BundledGFunctors.{s+1,s+1,s+1}} {EV : Type e} [DimsumGS GF]
local bi (IProp GF)
open Iris.Std.LawfulSet

@[rocq_alias dimsum.core.iris.sim.sim_tgt_step_end]
theorem sim_tgt_step_end {m : ModTrans.{v,e} EV} {b : Bool} (σ : m.m_state)
    (π : DSHandler (GF := GF) b Tgt m) :
    ⊢ (∀ κ Pσ, ⌜m.m_step σ κ Pσ⌝ ={∅}=∗ ∃ x, ⌜Pσ x⌝ ∗ ▷ₒ (|={∅}=> π κ x)) -∗ σ ≈≈> π :=
  sim_gen_step_end b Tgt m σ π

local instance {m : ModTrans.{s,e} EV} : OFE m.m_state := OFE.ofDiscrete _

@[rocq_alias dimsum.core.iris.sim.sim_tgt_elim]
theorem sim_tgt_elim (m : ModTrans.{s,e} EV) (E : CoPset) (σ : m.m_state)
    (π : Option EV → m.m_state → IProp GF) (xs : Trace EV) (n : Ordinal)
    (ms : ModTrans.{s,e} EV) (t : ms.m_state) (ht : σ ~{m, xs, n}~>ₜ -) :
    ⊢ sim_gen_raw Tgt m σ π -∗ ord_later_auth (OrdMax n) -∗
      (∀ κ x n' ys, π κ x -∗ ⌜x ~{m, ys, n'}~>ₜ -⌝ -∗ ord_later_auth (OrdMax n') -∗
        |={E|}=> ⌜t ~{ms, tapp (option_trace κ) ys}~>ₜ -⌝) -∗
      |={E|}=> ⌜t ~{ms, xs}~>ₜ -⌝ := by
  let F (x : m.m_state) (p : Option EV → m.m_state → IProp GF) :=
    iprop(∀ i zs, ⌜x ~{m, zs, i}~>ₜ -⌝ -∗ ord_later_auth (OrdMax i) -∗
      (∀ κ y j ys, p κ y -∗ ⌜y ~{m, ys, j}~>ₜ -⌝ -∗ ord_later_auth (OrdMax j) -∗
        |={E|}=> ⌜t ~{ms, tapp (option_trace κ) ys}~>ₜ -⌝) -∗
      |={E|}=> ⌜t ~{ms, zs}~>ₜ -⌝)
  have hn : NonExpansive₂ F := by
    constructor
    intro k x y e p p' hp
    obtain rfl := show x = y from e
    refine BI.forall_ne fun _ => BI.forall_ne fun _ => BI.wand_ne.ne .rfl (BI.wand_ne.ne .rfl
      (BI.wand_ne.ne ?_ .rfl))
    exact BI.forall_ne fun κ => BI.forall_ne fun z => BI.forall_ne fun _ =>
      BI.forall_ne fun _ => BI.wand_ne.ne (hp κ z) .rfl
  iintro hsim ha hc
  ihave hgen : (∀ p, sim_gen_raw Tgt m σ p -∗ F σ p) $$ []
  · iintro %p h
    iapply sim_gen_raw_ind Tgt m F hn $$ [] %σ %p h
    iintro !> %x %q hs
    unfold F
    iintro %i %zs %htrace ha hc
    imod fupd_mask_subseteq (E1 := E) (E2 := ∅) empty_subset with he
    unfold sim_gen_raw_pre
    imod hs with (hq|hs)
    · imod he with -
      ihave h := hc $$ %none %x %i %zs hq %htrace ha
      simp only [option_trace,tapp]
      iexact h
    imod he with -
    have hi := tnhas_trace_inv m zs _ x i htrace
    iapply fupd_finally_mono (pure_mono (thas_trace_under_tall ms zs zs _ (fun _ => True)
      t hi (subtrace.refl zs)))
    iintro %ys %hy
    rcases hy with ⟨he,_⟩ | ⟨κ,ws,P,fn,hstep,hnext,hsub,hlt⟩
    · ipureintro
      exact TTraceEnd trivial he
    imod fupd_mask_subseteq (E1 := E) (E2 := ∅) empty_subset with he
    simp only [ts_step,ts_all_ex,ts_ex_all,ts_wand_star,ts_star_wand,ts_ord_later]
    imod hs $$ %κ %P %hstep with ⟨%y,%hy,hl⟩
    let j := oChoice _ fn
    have hj : y ~{m, ws, j}~>ₜ - :=
      tnhas_trace_mono _ _ _ _ _ _ _ (hnext y hy) (subtrace.refl _)
        (.choice_r ⟨y,hy⟩ (o_le.refl _)) (fun _ => id)
    imod ord_later_elim _ iprop(|={∅|}=> ⌜t ~{ms,ys}~>ₜ -⌝) (OrdMax i) $$ hl ha [he hc] with hr
    · iintro ha
      imod ord_later_update (OrdMax i) (OrdMax j) (o_le.trans (o_le_S j) hlt) $$ ha with ha
      imodintro
      iexists OrdMax j
      iframe ha
      isplit
      · ipureintro
        exact hlt
      iintro ha hs
      imodintro
      imod hs with hs
      imod he with -
      cases κ with
      | some k =>
        iapply fupd_finally_mono (pure_mono (fun ht' =>
          thas_trace_mono _ _ _ _ _ ht' hsub (fun _ => id)))
        iapply hc $$ %(some k) %y %j %ws hs %hj ha
      | none =>
        have hy' := tnhas_trace_mono _ _ _ _ _ _ _ hj hsub (o_le.refl j) (fun _ => id)
        iapply hs $$ %j %ys %hy' ha hc
    · iexact hr
  unfold F
  iapply hgen $$ %π hsim %n %xs %ht ha hc

@[rocq_alias dimsum.core.iris.sim.sim_src_elim]
theorem sim_src_elim (m : ModTrans.{v,e} EV) (E : CoPset) (Pσ : m.m_state → Prop)
    (σ : m.m_state) (π : Option EV → m.m_state → IProp GF) (xs : Trace EV) [VisNoAng m] :
    ⊢ sim_gen_raw Src m σ π -∗
      (∀ κ y, π κ y -∗ ∃ ys, ⌜xs = tapp (option_trace κ) ys⌝ ∗ |={E|}=> ⌜y ~{m, ys}~>ₜ Pσ⌝) -∗
      |={E|}=> ⌜σ ~{m, xs}~>ₜ Pσ⌝ := by
  let F (x : m.m_state) (p : Option EV → m.m_state → IProp GF) :=
    iprop((∀ κ y, p κ y -∗ ∃ ys, ⌜xs = tapp (option_trace κ) ys⌝ ∗ |={E|}=> ⌜y ~{m, ys}~>ₜ Pσ⌝) -∗
      |={E|}=> ⌜x ~{m, xs}~>ₜ Pσ⌝)
  have hn : NonExpansive₂ F := by
    constructor
    intro n x y e p p' hp
    obtain rfl := show x = y from e
    exact BI.wand_ne.ne (BI.forall_ne fun κ =>
      BI.forall_ne fun z => BI.wand_ne.ne (hp κ z) .rfl) .rfl
  iintro hsim hπ
  ihave hgen : (∀ p, sim_gen_raw Src m σ p -∗ F σ p) $$ []
  · iintro %p h
    iapply sim_gen_raw_ind Src m F hn $$ [] %σ %p h
    iintro !> %x %q hs
    unfold F
    iintro hc
    imod fupd_mask_subseteq (E1 := E) (E2 := ∅) empty_subset with he
    simp only [sim_gen_raw_pre,ts_step,ts_all_ex,ts_ex_all,ts_wand_star,ts_star_wand,ts_ord_later]
    imod hs with (hq|⟨%κ,%P,%hstep,hs⟩)
    · imod he with -
      icases hc $$ %none %x hq with ⟨%ys,%hy,h⟩
      change xs = ys at hy
      subst ys
      iexact h
    imod he with -
    cases κ with
    | none =>
      iapply fupd_finally_mono (pure_mono (TTraceStepNone m x P Pσ xs hstep))
      iintro %y %hy
      imod fupd_mask_subseteq (E1 := E) (E2 := ∅) empty_subset with he
      imod hs with hs
      imod hs $$ %y %hy with hs
      imod he with -
      iapply hs $$ hc
    | some k =>
      obtain ⟨y,hy⟩ := vis_no_all (m := m) x k P hstep
      imod fupd_mask_subseteq (E1 := E) (E2 := ∅) empty_subset with he
      imod hs with hs
      imod hs $$ %y %((hy y).mpr rfl) with hs
      imod he with -
      icases hc $$ %(some k) %y hs with ⟨%ys,%hx,hc⟩
      subst xs
      iapply fupd_finally_mono (pure_mono (fun htrace =>
        TTraceStep hstep (fun z hz => (hy z).mp hz ▸ htrace) (subtrace.refl _))) $$ hc
  unfold F
  iapply hgen $$ %π hsim hπ

end elimination

/-! ## Binary simulation by alternating unary simulations (965–1067) -/

section binary
variable {GF : BundledGFunctors.{s+1,s+1,s+1}}
local bi (IProp GF)
local instance {EV : Type e} {m : ModTrans.{v,e} EV} : OFE m.m_state := OFE.ofDiscrete _

section definition
variable {EV : Type e} [DimsumGS GF] (mt : ModTrans.{u,e} EV) (ms : ModTrans.{v,e} EV)

@[rocq_alias dimsum.core.iris.sim.sim_pre]
def sim_pre (R : mt.m_state → ms.m_state → IProp GF) (x : mt.m_state) (y : ms.m_state) :
    IProp GF :=
  x ≈≈> ⇑{Tgt,mt} (fun κ x' =>
    y ≈≈> ⇑{Src,ms} (fun κ' y' => iprop(⌜κ = κ'⌝ ∗ R x' y')))

@[rocq_alias dimsum.core.iris.sim.sim_pre_ne]
instance sim_pre_ne : NonExpansive (sim_pre (GF := GF) mt ms) where
  ne n R R' h x y := by
    unfold sim_pre
    refine sim_gen_ne (GF := GF) (m := mt) (b := false) (ts := Tgt) n ?_ rfl
    refine ⟨?_,rfl⟩
    intro κ x'
    simp only [ds_handler_lift]
    refine sim_gen_ne (GF := GF) (m := ms) (b := false) (ts := Src) n ?_ rfl
    refine ⟨?_,rfl⟩
    intro κ' y'
    exact BI.sep_ne.ne .rfl (h x' y')

@[rocq_alias dimsum.core.iris.sim.sim_pre_mono]
theorem sim_pre_mono (R R' : mt.m_state → ms.m_state → IProp GF) :
    ⊢ (□ (∀ x y, R x y -∗ R' x y) → ∀ x y, sim_pre mt ms R x y -∗ sim_pre mt ms R' x y) := by
  iintro #hi %x %y h
  unfold sim_pre
  iapply sim_gen_wand $$ h
  iintro %κ %x' h
  simp only [ds_handler_lift]
  iapply sim_gen_wand $$ h
  iintro %κ' %y'
  simp only
  iintro ⟨%he,h⟩
  iframe %he
  iapply hi $$ %x' %y' h

abbrev Hotpot.functional (r : mt.m_state × ms.m_state → IProp GF) :=
  Function.uncurry (sim_pre mt ms (Function.curry r))

@[rocq_alias dimsum.core.iris.sim.sim_pre_monotone]
local instance sim_pre_monotone : BIMonoPred (Hotpot.functional (GF := GF) mt ms) where
  mono_pred {_ _} _ _ := by
    iintro #hi %⟨x,y⟩ h
    simp only [Hotpot.functional,Function.uncurry]
    iapply sim_pre_mono $$ [] %x %y h
    iintro !> %x' %y' h
    simp only [Function.curry]
    iapply hi $$ %(x',y') h
  mono_pred_ne {R} hR := by
    constructor
    rintro n ⟨x,y⟩ ⟨x',y'⟩ ⟨hx,hy⟩
    obtain rfl := show x = x' from hx
    obtain rfl := show y = y' from hy
    exact (sim_pre_ne mt ms).ne (fun a b => hR.ne (x₁ := (a,b)) .rfl) x y

@[rocq_alias dimsum.core.iris.sim.sim]
def Hotpot.sim : mt.m_state → ms.m_state → IProp GF :=
  Function.curry (bi_least_fixpoint (Hotpot.functional mt ms))

@[rocq_alias dimsum.core.iris.sim.sim_ne]
instance sim_ne : NonExpansive₂ (Hotpot.sim (GF := GF) mt ms) :=
  NonExpansive.curry inferInstance

end definition

attribute [local instance] sim_pre_monotone

scoped notation:50 x:51 " ⪯{" mt ", " ms "} " y:51 => Hotpot.sim mt ms x y

variable [DimsumGS GF] {EV : Type e} {mt : ModTrans.{u,e} EV} {ms : ModTrans.{v,e} EV}

@[rocq_alias dimsum.core.iris.sim.sim_unfold]
theorem sim_unfold (x : mt.m_state) (y : ms.m_state) :
    x ⪯{mt,ms} y ⊣⊢ sim_pre mt ms (Hotpot.sim (GF := GF) mt ms) x y :=
  BiEntails.of_eq (least_fixpoint_unfold (Hotpot.functional mt ms) (x := (x,y)))

@[rocq_alias dimsum.core.iris.sim.sim_strong_ind]
theorem sim_strong_ind (R : mt.m_state → ms.m_state → IProp GF) (hne : NonExpansive₂ R) :
    ⊢ (□ ∀ x y, sim_pre mt ms (fun a b => iprop(R a b ∧ a ⪯{mt,ms} b)) x y -∗ R x y) -∗
      ∀ x y, x ⪯{mt,ms} y -∗ R x y := by
  letI : NonExpansive (fun z : mt.m_state × ms.m_state => R z.1 z.2) := hne.uncurry
  iintro #hpre %x %y hsim
  simp only [Hotpot.sim,Function.curry]
  iapply least_fixpoint_ind (Hotpot.functional mt ms) (fun z => R z.1 z.2) $$ [] %(x,y) hsim
  iintro !> %⟨a,b⟩ h
  have eta (f : mt.m_state × ms.m_state → IProp GF) :
      Function.curry f = fun x y => f (x,y) := rfl
  simp only [Hotpot.functional,Function.uncurry,eta]
  iapply hpre $$ %a %b h

@[rocq_alias dimsum.core.iris.sim.sim_ind]
theorem sim_ind (R : mt.m_state → ms.m_state → IProp GF) (hne : NonExpansive₂ R) :
    ⊢ (□ ∀ x y, sim_pre mt ms R x y -∗ R x y) -∗ ∀ x y, x ⪯{mt,ms} y -∗ R x y := by
  iintro #hpre
  iapply sim_strong_ind R hne
  iintro !> %x %y h
  iapply hpre $$ %x %y
  iapply sim_pre_mono $$ [] %x %y h
  iintro !> %a %b ⟨h,-⟩
  iexact h

@[rocq_alias dimsum.core.iris.sim.fupd_sim]
theorem fupd_sim (x : mt.m_state) (y : ms.m_state) :
    ⊢ (|={∅}=> x ⪯{mt,ms} y) -∗ x ⪯{mt,ms} y := by
  rw [(sim_unfold (mt := mt) (ms := ms) x y).to_eq]
  unfold sim_pre
  iintro h
  imod h with h
  iexact h

@[rocq_alias dimsum.core.iris.sim.elim_modal_fupd_sim]
instance elim_modal_fupd_sim p io (P : IProp GF) (x : mt.m_state) (y : ms.m_state) :
    ElimModal True p io false iprop(|={∅}=> P) P (x ⪯{mt,ms} y) (x ⪯{mt,ms} y) where
  elim_modal _ := by
    refine (sep_mono_left intuitionisticallyIf_elim).trans ?_
    iintro ⟨hp,ht⟩
    iapply fupd_sim
    imod hp with hp
    imodintro
    iapply ht $$ hp

@[rocq_alias dimsum.core.iris.sim.elim_modal_bupd_sim]
instance elim_modal_bupd_sim p io (P : IProp GF) (x : mt.m_state) (y : ms.m_state) :
    ElimModal True p io false iprop(|==> P) P (x ⪯{mt,ms} y) (x ⪯{mt,ms} y) where
  elim_modal _ := by
    refine (sep_mono_left intuitionisticallyIf_elim).trans ?_
    iintro ⟨hp,ht⟩
    iapply fupd_sim
    imod hp with hp
    imodintro
    iapply ht $$ hp

@[rocq_alias dimsum.core.iris.sim.is_except_0_fupd_sim]
instance is_except_0_fupd_sim (x : mt.m_state) (y : ms.m_state) :
    IsExcept0 (Hotpot.sim (GF := GF) mt ms x y) where
  is_except0 := by
    iintro h
    iapply fupd_sim
    iapply BIFUpdate.except0
    iapply except0_mono fupd_intro $$ h

@[rocq_alias dimsum.core.iris.sim.sim_ctx]
theorem sim_ctx (x : mt.m_state) (y : ms.m_state) :
    ⊢ (ord_later_ctx -∗ x ⪯{mt,ms} y) -∗ x ⪯{mt,ms} y := by
  rw [(sim_unfold (mt := mt) (ms := ms) x y).to_eq]
  unfold sim_pre
  iintro h
  iapply sim_gen_ctx $$ h

end binary

/-! ## Adequacy (1069–1102) -/

@[rocq_alias dimsum.core.iris.sim.sim_adequacy]
theorem sim_adequacy (GF : BundledGFunctors.{s+1,s+1,s+1}) (EV : Type e)
    (mt ms : Module.{s,e} EV) (E : CoPset) [pre : DimsumPreG GF] [VisNoAng ms.m_trans]
    (hsim : ∀ [inv : InvGS GF] [ord : OrdLaterGS GF],
      letI : DimsumGS GF := ⟨inv,ord,pre.dimsum_pre_mstateG⟩;
      ⊢@{IProp GF} |={⊤,E}=> mt.m_init ⪯{mt.m_trans,ms.m_trans} ms.m_init) :
    trefines mt ms := by
  constructor
  intro xs ht
  obtain ⟨n,htrace⟩ := (thas_trace_n mt.m_trans mt.m_init xs _).mp ht
  apply pure_soundness (PROP := IProp GF)
  apply fupd_finally_soundness .hasLC 0 ⊤
  iintro %inv -
  imod ord_later_alloc (OrdMax n) with ⟨%ord,ha⟩
  iapply fupd_fupd_finally ⊤ E
  imod hsim with hs
  clear hsim
  letI X : DimsumGS GF := ⟨inv,ord,pre.dimsum_pre_mstateG⟩
  let F (x : mt.m_trans.m_state) (y : ms.m_trans.m_state) : IProp GF :=
    iprop(∀ i ys, ⌜x ~{mt.m_trans,ys,i}~>ₜ -⌝ -∗ ord_later_auth (OrdMax i) -∗
      |={E|}=> ⌜y ~{ms.m_trans,ys}~>ₜ -⌝)
  ihave hgen : (∀ x y, x ⪯{mt.m_trans,ms.m_trans} y -∗ F x y) $$ []
  · clear ht htrace n xs
    iintro %x %y hs
    letI : OFE mt.m_trans.m_state := OFE.ofDiscrete _
    letI : OFE ms.m_trans.m_state := OFE.ofDiscrete _
    iapply sim_ind (mt := mt.m_trans) (ms := ms.m_trans) F
      ⟨fun _ _ _ hx _ _ hy => .of_eq (congr (congrArg F hx) hy)⟩ $$ [] %x %y hs
    iintro !> %a %b h
    unfold F
    iintro %i %ys %htrace ha
    simp only [sim_pre,sim_gen_unseal,sim_gen_def,ds_handler_lift]
    iapply sim_tgt_elim mt.m_trans E a _ ys i ms.m_trans b htrace $$ h ha
    iintro %κ %a' %j %zs hs %hnext ha'
    iapply sim_src_elim ms.m_trans E _ b _ _ $$ hs
    iintro %κ' %b' ⟨%he,h⟩
    subst κ'
    iexists zs
    isplit
    · ipureintro
      rfl
    iapply h $$ %j %zs %hnext ha'
  unfold F
  iapply hgen $$ %mt.m_init %ms.m_init hs %n %xs %htrace ha

/-! ## Names and handlers for I/O (1104–1242) -/

@[rocq_alias dimsum.core.iris.sim.sim_mnames]
structure SimMNames {EV : Type e} (mt ms : ModTrans.{s,e} (io_event EV)) where
  mnSσt : MName mt.m_state
  mnSσs : MName ms.m_state
  mnSκ : MName (ULift.{s} (Option (io_event EV)))
  mnSio : MName (ULift.{s} (@IOCase EV))

attribute [rocq_alias dimsum.core.iris.sim.SimMNames] SimMNames.mk
attribute [rocq_alias dimsum.core.iris.sim.mnSσt] SimMNames.mnSσt
attribute [rocq_alias dimsum.core.iris.sim.mnSσs] SimMNames.mnSσs
attribute [rocq_alias dimsum.core.iris.sim.mnSκ] SimMNames.mnSκ
attribute [rocq_alias dimsum.core.iris.sim.mnSio] SimMNames.mnSio
export SimMNames (mnSσt mnSσs mnSκ mnSio)

-- The two small payloads have to inhabit the same universe as module states.
local notation:72 γ:73 " ⤳↑ " σ:73 => mstate_var γ (ULift.up σ)

section handlers
variable {GF : BundledGFunctors.{max s e+1,max s e+1,max s e+1}} [DimsumGS GF]
  {EV : Type e} {mt ms : ModTrans.{max s e,e} (io_event EV)}
local bi (IProp GF)

variable (mt ms) in
@[rocq_alias dimsum.core.iris.sim.sim_gen_sim_alloc_state]
theorem sim_gen_sim_alloc_state [Inhabited mt.m_state] [Inhabited ms.m_state] [Inhabited EV] :
    ⊢ |==> ∃ γ : SimMNames mt ms, γ.mnSσt ⤳ - ∗ γ.mnSσs ⤳ - ∗ γ.mnSκ ⤳ - ∗ γ.mnSio ⤳ - := by
  imod mstate_var_alloc mt.m_state with ⟨%a,ha⟩
  imod mstate_var_alloc ms.m_state with ⟨%b,hb⟩
  imod mstate_var_alloc (ULift.{max s e} (Option (io_event EV))) with ⟨%c,hc⟩
  imod mstate_var_alloc (ULift.{max s e} (@IOCase EV)) with ⟨%d,hd⟩
  imodintro
  iexists SimMNames.mk (mt := mt) (ms := ms) a b c d
  iframe

@[rocq_alias dimsum.core.iris.sim.sim_srcP]
def sim_srcP (γ : SimMNames mt ms) (x : mt.m_state) (ioc : @IOCase EV) :
    Option (io_event EV) → ms.m_state → IProp GF :=
  fun κ' y => iprop(∀ κ, γ.mnSκ ⤳↑ κ -∗
    (⌜κ = κ'⌝ ∗ (ioc,x) ⪯{io_trans mt,ms} y ∨
      ⌜κ' = none⌝ ∗ y ≈≈> ⇑{Src,ms} (fun κ'' z => iprop(⌜κ = κ''⌝ ∗ (ioc,x) ⪯{io_trans mt,ms} z))))

@[rocq_alias dimsum.core.iris.sim.sim_src_handler]
def sim_src_handler (γ : SimMNames mt ms) : DSHandler (GF := GF) true Src ms :=
  DsHandler true Src γ.mnSσs
    (fun κ y => iprop(∀ x ioc, γ.mnSσt ⤳ x -∗ γ.mnSio ⤳↑ ioc -∗ sim_srcP γ x ioc κ y)) (by
      simp only [ite_true]
      intro y
      iintro h %x %ioc hx hi
      unfold sim_srcP
      iintro %κ hk
      iright
      isplit
      · ipureintro
        rfl
      iapply sim_gen_bind
      simp only [sim_gen_unseal,sim_gen_def,ds_handler_lift]
      iapply sim_gen_raw_wand_strong $$ h
      iintro %k %z hs
      imodintro
      iapply hs $$ %x %ioc hx hi %κ hk)

@[rocq_alias dimsum.core.iris.sim.sim_src_handler_elim]
theorem sim_src_handler_elim (γ : SimMNames mt ms) (y : ms.m_state) (x : mt.m_state)
    (ioc : @IOCase EV) :
    ⊢ γ.mnSσt ⤳ x -∗ γ.mnSio ⤳↑ ioc -∗
      y ≈≈> sim_src_handler γ -∗ y ≈≈> ⇑{Src,ms} sim_srcP γ x ioc := by
  iintro hx hi hs
  iapply sim_gen_wand $$ hs
  iintro %κ %z h
  simp only [sim_src_handler,DsHandler,ds_handler_lift]
  iapply h $$ %x %ioc hx hi

@[rocq_alias dimsum.core.iris.sim.sim_tgtP]
def sim_tgtP (γ : SimMNames mt ms) : Option (io_event EV) → mt.m_state → IProp GF :=
  fun κ x => iprop(∀ y ioc, γ.mnSσs ⤳ y -∗ γ.mnSκ ⤳↑ κ -∗ γ.mnSio ⤳↑ ioc -∗
    ⌜match ioc with
      | IOInside => match κ with | some e => e.1 = Outgoing | none => True
      | IORecv e' => match κ with | some e => e = (Incoming,e') | none => True
      | IOOutside => False⌝ -∗
    y ≈≈> ⇑{Src,ms} sim_srcP γ x
      (match κ with
       | none => ioc
       | some _ => match ioc with | IOInside => IOOutside | _ => IOInside))

-- Common continuation at 1193–1195, 1203–1206 and 1212–1215.
private theorem sim_srcP_match (γ : SimMNames mt ms) (x : mt.m_state) (y : ms.m_state)
    (ioc : @IOCase EV) (κ : Option (io_event EV)) :
    ⊢ y ≈≈> ⇑{Src,ms} sim_srcP γ x ioc -∗ γ.mnSκ ⤳↑ κ -∗
      y ≈≈> ⇑{Src,ms} (fun κ' z => iprop(⌜κ = κ'⌝ ∗ (ioc,x) ⪯{io_trans mt,ms} z)) := by
  iintro hs hk
  iapply sim_gen_bind
  iapply sim_gen_wand $$ hs
  iintro %k %z h
  simp only [sim_srcP,ds_handler_lift]
  iapply h $$ %κ hk

@[rocq_alias dimsum.core.iris.sim.sim_tgtP_elim_weak]
theorem sim_tgtP_elim_weak (γ : SimMNames mt ms) (x : mt.m_state) (y : ms.m_state)
    (ioc : @IOCase EV) (hio : ioc ≠ IOOutside) :
    ⊢ γ.mnSσs ⤳ y -∗ γ.mnSio ⤳↑ ioc -∗ γ.mnSκ ⤳ - -∗
      x ≈≈> ⇑{Tgt,mt} sim_tgtP γ -∗ (ioc,x) ⪯{io_trans mt,ms} y := by
  letI : OFE mt.m_state := OFE.ofDiscrete _
  let F (p : Option (io_event EV) → mt.m_state → IProp GF) (z : mt.m_state) :=
    iprop((∀ z' k, p k z' -∗ sim_tgtP γ k z') -∗ γ.mnSσs ⤳ y -∗
      γ.mnSio ⤳↑ ioc -∗ γ.mnSκ ⤳ - -∗ (ioc,z) ⪯{io_trans mt,ms} y)
  have hn : NonExpansive₂ F := by
    constructor
    intro n p p' hp z z' hz
    obtain rfl := show z = z' from hz
    exact BI.wand_ne.ne (BI.forall_ne fun a =>
      BI.forall_ne fun k => BI.wand_ne.ne (hp k a) .rfl) .rfl
  iintro hy hi hk ht
  ihave hgen : (∀ p : DSHandler (GF := GF) false Tgt mt, x ≈≈> p -∗ F p.ds_handle x) $$ []
  · iintro %p h
    iapply sim_gen_ind_weak false Tgt mt F hn $$ [] %p %x h
    iintro !> %b %π %z hs
    unfold F
    iintro hp hy hi hk
    iapply (sim_unfold (mt := io_trans mt) (ms := ms) (ioc,z) y).mpr
    unfold sim_pre
    unfold sim_gen_pre
    imod hs with (h|hs)
    · imod mstate_var_split γ.mnSκ (ULift.up none) $$ hk with ⟨hk,hk'⟩
      iapply sim_gen_stop
      simp only [ds_lift_apply]
      ihave ht := hp $$ %z %none h
      unfold sim_tgtP
      iapply sim_srcP_match γ _ _ _ none $$ [ht hy hk hi] hk'
      iapply ht $$ %y %ioc hy hk hi
      ipureintro
      cases ioc <;> simp_all
    iapply sim_gen_step
    simp only [ts_step,ts_all_ex,ts_ex_all,ts_wand_star,ts_star_wand,ts_ord_later]
    iintro %κ %P %hstep
    cases hstep with
    | IOOutsideS => contradiction
    | IORecvS hstep he | IOInsideS hstep he =>
      imod hs $$ %κ %_ %hstep with ⟨%z',%hz,hl⟩
      imodintro
      iexists (_,z')
      isplit
      · ipureintro
        exact ⟨rfl,hz⟩
      imod hl with hl
      imod hl with hl
      imodintro
      cases κ with
      | some k =>
        ileft
        simp only [ds_lift_apply]
        imod mstate_var_split γ.mnSκ (ULift.up (some k)) $$ hk with ⟨hk,hk'⟩
        ihave ht := hp $$ %z' %(some k) hl
        unfold sim_tgtP
        iapply sim_srcP_match γ _ _ _ (some k) $$ [ht hy hk hi] hk'
        iapply ht $$ %y %_ hy hk hi %he
      | none =>
        iright
        isplit
        · ipureintro
          rfl
        ihave hr := hl $$ hp hy hi hk
        ihave hr := (sim_unfold (mt := io_trans mt) (ms := ms) _ y).mp $$ hr
        simp only [sim_pre]
        iexact hr
  unfold F
  iapply hgen $$ %_ ht [] hy hi hk
  iintro %z %k h
  simp only [ds_lift_apply]
  iexact h

@[rocq_alias dimsum.core.iris.sim.sim_tgt_handler]
def sim_tgt_handler (γ : SimMNames mt ms) : DSHandler (GF := GF) true Tgt mt :=
  DsHandler true Tgt γ.mnSσt (sim_tgtP γ) (by
    simp only [ite_true]
    intro x
    iintro hs
    ieval (unfold sim_tgtP)
    iintro %y %ioc hy hk hi %hio
    iapply sim_gen_stop
    simp only [ds_lift_apply,sim_srcP]
    iintro %κ hk'
    icases mstate_var_merge γ.mnSκ $$ hk hk' with ⟨%he,hk⟩
    ileft
    isplit
    · ipureintro
      exact congrArg ULift.down he.symm
    iapply sim_tgtP_elim_weak γ x y ioc (by rintro rfl; contradiction) $$ hy hi hk hs)

@[rocq_alias dimsum.core.iris.sim.sim_tgt_handler_elim]
theorem sim_tgt_handler_elim (γ : SimMNames mt ms) (x : mt.m_state) (y : ms.m_state)
    (ioc : @IOCase EV) (hio : ioc ≠ IOOutside) :
    ⊢ γ.mnSσs ⤳ y -∗ γ.mnSκ ⤳ - -∗ γ.mnSio ⤳↑ ioc -∗
      x ≈≈> sim_tgt_handler γ -∗ (ioc,x) ⪯{io_trans mt,ms} y := by
  iintro hy hk hi hs
  iapply sim_tgtP_elim_weak γ x y ioc hio $$ hy hi hk
  iapply sim_gen_wand $$ hs
  iintro %κ %z h
  simp only [sim_tgt_handler,DsHandler,ds_lift_apply]
  iexact h

end handlers

/-! ## Suspended computations (1244–1298) -/

section suspended
variable {GF : BundledGFunctors.{s+1,s+1,s+1}} [DimsumGS GF] {EV : Type e}
  {b : Bool} {ts : TgtSrc} {m : ModTrans.{s,e} EV} (π : DSHandler (GF := GF) b ts m)
local bi (IProp GF)

@[rocq_alias dimsum.core.iris.sim.sim_suspended]
def sim_suspended (P : IProp GF) : IProp GF :=
  iprop(∀ σ, π.ds_handler_name ⤳ σ -∗ P -∗ σ ≈≈> π)

scoped notation:72 π:73 " ⤆ " P:73 => sim_suspended π iprop(P)
scoped notation:72 π:73 " ⤆ " "⫪" =>
  sim_suspended π iprop(∀ σ, ds_handler_name π ⤳ σ -∗ σ ≈≈> π)

@[rocq_alias dimsum.core.iris.sim.sim_suspended_mono]
theorem sim_suspended_mono (P Q : IProp GF) :
    ⊢ π ⤆ P -∗ (Q -∗ P) -∗ π ⤆ Q := by
  unfold sim_suspended
  iintro h hw %σ hv hq
  iapply h $$ %σ hv
  iapply hw $$ hq

@[rocq_alias dimsum.core.iris.sim.sim_suspended_bupd]
theorem sim_suspended_bupd (P : IProp GF) :
    ⊢ π ⤆ P -∗ π ⤆ (|==> P) := by
  unfold sim_suspended
  iintro h %σ hv hp
  imod hp with hp
  iapply h $$ %σ hv hp

@[rocq_alias dimsum.core.iris.sim.sim_suspendedT_intro]
theorem sim_suspendedT_intro : ⊢ π ⤆ ⫪ := by
  unfold sim_suspended
  iintro %σ hv h
  iapply h $$ %σ hv

@[rocq_alias dimsum.core.iris.sim.sim_suspended_elim]
theorem sim_suspended_elim (P : IProp GF) (σ : m.m_state) :
    ⊢ π.ds_handler_name ⤳ σ -∗ π ⤆ P -∗ P -∗ σ ≈≈> π := by
  unfold sim_suspended
  iintro hv h hp
  iapply h $$ %σ hv hp

@[rocq_alias dimsum.core.iris.sim.sim_suspended_intro]
theorem sim_suspended_intro (P : IProp GF) :
    ⊢ (∀ σ, π.ds_handler_name ⤳ σ -∗ P -∗ σ ≈≈> π) -∗ π ⤆ P := by
  unfold sim_suspended
  iintro h %σ hv hp
  iapply h $$ %σ hv hp

@[rocq_alias dimsum.core.iris.sim.sim_suspended_ne]
theorem sim_suspended_ne (n : Nat) {π₁ π₂ : DSHandler (GF := GF) true ts m}
    (h : ds_handler_handle_rel n π₁ π₂) {P Q : IProp GF} (hp : P ≡{n}≡ Q) :
    (π₁ ⤆ P) ≡{n}≡ (π₂ ⤆ Q) := by
  unfold sim_suspended
  exact BI.forall_ne fun _ => BI.wand_ne.ne (.of_eq (by rw [h.2]))
    (BI.wand_ne.ne hp (sim_gen_ne n h rfl))

end suspended

/-! ## Switching between handlers (1300–1406) -/

section switching
variable {GF : BundledGFunctors.{s+1,s+1,s+1}} [DimsumGS GF] {b₁ b₂ b₃ : Bool}
  {t₁ t₂ t₃ : TgtSrc} {EV₁ : Type e} {EV₂ : Type u} {EV₃ : Type v}
  {m₁ : ModTrans.{s,e} EV₁} {m₂ : ModTrans.{s,u} EV₂} {m₃ : ModTrans.{s,v} EV₃}
local bi (IProp GF)

@[rocq_alias dimsum.core.iris.sim.switch_mod]
def switch_mod (π : DSHandler (GF := GF) b₁ t₁ m₁) (ψ : DSHandler (GF := GF) b₂ t₂ m₂) (κ : Option EV₁)
    (P : IProp GF) : IProp GF :=
  iprop(∀ σ, π.ds_handler_name ⤳ σ -∗ ψ ⤆ P -∗ π κ σ)

scoped notation:lead "|~[" κ:max " @ " π:73 " ⤳ " ψ:73 "]~> " P:0 =>
  switch_mod π ψ κ iprop(P)
scoped notation:25 Q:26 " ~[" κ:max " @ " π:73 " ⤳ " ψ:73 "]~> " P:0 =>
  iprop(Q -∗ switch_mod π ψ κ iprop(P))
scoped notation:lead "|~[" " - " " @ " π:73 " ⤳ " ψ:73 "]~> " P:0 =>
  switch_mod π ψ none iprop(P)
scoped notation:25 Q:26 " ~[" " - " " @ " π:73 " ⤳ " ψ:73 "]~> " P:0 =>
  iprop(Q -∗ switch_mod π ψ none iprop(P))
scoped notation:lead "|~[" κ:max " @ " π:73 "]~> " P:0 =>
  switch_mod π π κ iprop(P)
scoped notation:25 Q:26 " ~[" κ:max " @ " π:73 "]~> " P:0 =>
  iprop(Q -∗ switch_mod π π κ iprop(P))
scoped notation:lead "|~[" " - " " @ " π:73 "]~> " P:0 =>
  switch_mod π π none iprop(P)
scoped notation:25 Q:26 " ~[" " - " " @ " π:73 "]~> " P:0 =>
  iprop(Q -∗ switch_mod π π none iprop(P))

@[rocq_alias dimsum.core.iris.sim.elim_modal_switch]
instance elim_modal_switch (π : DSHandler (GF := GF) b₁ t₁ m₁) (ψ : DSHandler (GF := GF) b₂ t₂ m₂)
    (κ : Option EV₁) io (P P' : IProp GF) :
    ElimModal True false io false (|~[κ @ π ⤳ ψ]~> P') P' (|~[κ @ π ⤳ ψ]~> P) P where
  elim_modal _ := by
    simp only [switch_mod,intuitionisticallyIf_false']
    iintro ⟨hp,ht⟩ %σ hv hs
    iapply hp $$ %σ hv
    iapply sim_suspended_mono $$ hs ht

@[rocq_alias dimsum.core.iris.sim.switch_mod_ne]
theorem switch_mod_ne (n : Nat) {π π' ψ ψ' : DSHandler (GF := GF) true t₁ m₁}
    (hπ : ds_handler_handle_rel n π π') (hψ : ds_handler_handle_rel n ψ ψ')
    {κ κ' : Option EV₁} (hk : κ = κ') {P Q : IProp GF} (h : P ≡{n}≡ Q) :
    (|~[κ @ π ⤳ ψ]~> P) ≡{n}≡ (|~[κ' @ π' ⤳ ψ']~> Q) := by
  subst κ'
  unfold switch_mod
  exact BI.forall_ne fun σ => BI.wand_ne.ne (.of_eq (by rw [hπ.2]))
    (BI.wand_ne.ne (sim_suspended_ne n hψ h) (hπ.1 κ σ))

@[rocq_alias dimsum.core.iris.sim.switch_mod_mono]
theorem switch_mod_mono {EV₁ : Type e} {t₁ t₂ : TgtSrc} {m₁ m₂ : ModTrans.{s,e} EV₁}
    (π : DSHandler (GF := GF) true t₁ m₁) (ψ : DSHandler (GF := GF) true t₂ m₂) (P Q : IProp GF)
    (κ : Option EV₁) :
    ⊢ (|~[κ @ π ⤳ ψ]~> P) -∗ (P -∗ Q) -∗ |~[κ @ π ⤳ ψ]~> Q := by
  unfold switch_mod
  iintro h hw %σ hv hs
  iapply h $$ %σ hv
  iapply sim_suspended_mono $$ hs hw

@[rocq_alias dimsum.core.iris.sim.switch_mod_redirect]
theorem switch_mod_redirect (π : DSHandler (GF := GF) b₁ t₁ m₁) (ψ : DSHandler (GF := GF) b₂ t₂ m₂)
    (χ : DSHandler (GF := GF) b₃ t₃ m₃) (κ : Option EV₁) (P₂ P₃ : IProp GF) :
    ⊢ χ ⤆ P₃ -∗ (ψ ⤆ P₂ ~[κ @ π ⤳ χ]~> P₃) -∗ |~[κ @ π ⤳ ψ]~> P₂ := by
  unfold switch_mod
  iintro h hw %σ hv hs
  iapply hw $$ hs %σ hv h

@[rocq_alias dimsum.core.iris.sim.switch_mod_bupd]
theorem switch_mod_bupd {EV₁ : Type e} {t₁ t₂ : TgtSrc} {m₁ m₂ : ModTrans.{s,e} EV₁}
    (π : DSHandler (GF := GF) true t₁ m₁) (ψ : DSHandler (GF := GF) true t₂ m₂) (P : IProp GF) (κ : Option EV₁) :
    ⊢ (|~[κ @ π ⤳ ψ]~> |==> P) -∗ |~[κ @ π ⤳ ψ]~> P := by
  unfold switch_mod sim_suspended
  iintro h %σ hv hs
  iapply h $$ %σ hv
  iintro %z hz hp
  imod hp with hp
  iapply hs $$ %z hz hp

@[rocq_alias dimsum.core.iris.sim.switch_mod_elim]
theorem switch_mod_elim (π : DSHandler (GF := GF) b₁ t₁ m₁) (ψ : DSHandler (GF := GF) b₂ t₂ m₂)
    (κ : Option EV₁) (P : IProp GF) (σ : m₁.m_state) :
    ⊢ π.ds_handler_name ⤳ σ -∗ (|~[κ @ π ⤳ ψ]~> P) -∗
      (∀ z, ψ.ds_handler_name ⤳ z -∗ P -∗ z ≈≈> ψ) -∗ π κ σ := by
  unfold switch_mod sim_suspended
  iintro hv hs h
  iapply hs $$ %σ hv h

@[rocq_alias dimsum.core.iris.sim.switch_mod_elim_suspended]
theorem switch_mod_elim_suspended (π : DSHandler (GF := GF) b₁ t₁ m₁) (ψ : DSHandler (GF := GF) b₂ t₂ m₂)
    (κ : Option EV₁) (P : IProp GF) (σ : m₁.m_state) :
    ⊢ π.ds_handler_name ⤳ σ -∗ ψ ⤆ P -∗ (|~[κ @ π ⤳ ψ]~> P) -∗ π κ σ := by
  unfold switch_mod
  iintro hv h hs
  iapply hs $$ %σ hv h

@[rocq_alias dimsum.core.iris.sim.switch_mod_intro]
theorem switch_mod_intro (π : DSHandler (GF := GF) b₁ t₁ m₁) (ψ : DSHandler (GF := GF) b₂ t₂ m₂)
    (κ : Option EV₁) (P : IProp GF) :
    ⊢ (∀ σ, π.ds_handler_name ⤳ σ -∗ ψ ⤆ P -∗ π κ σ) -∗ |~[κ @ π ⤳ ψ]~> P := by
  unfold switch_mod
  iintro h %σ hv hs
  iapply h $$ %σ hv hs

end switching

/-! ## Switching back without an event (1408–1465) -/

section silentSwitch
variable {GF : BundledGFunctors.{s+1,s+1,s+1}} [DimsumGS GF] {ts : TgtSrc}
  {EV : Type e} {m : ModTrans.{s,e} EV}
local bi (IProp GF)

@[rocq_alias dimsum.core.iris.sim.switch_mod_None_intro]
theorem switch_mod_None_intro (π : DSHandler (GF := GF) true ts m) (P : IProp GF) :
    P ⊢ |~[- @ π]~> P := by
  unfold switch_mod sim_suspended
  iintro hp %σ hv hs
  iapply ds_handler_continue
  iapply hs $$ %σ hv hp

@[rocq_alias dimsum.core.iris.sim.fupd_switch_mod_None]
theorem fupd_switch_mod_None (π : DSHandler (GF := GF) true ts m) (P : IProp GF) :
    ⊢ (|={∅}=> |~[- @ π]~> P) -∗ |~[- @ π]~> P := by
  unfold switch_mod
  iintro h %σ hv hs
  iapply ds_handler_continue
  imod h with h
  iapply sim_gen_stop
  iapply h $$ %σ hv hs

@[rocq_alias dimsum.core.iris.sim.bupd_switch_mod_None]
theorem bupd_switch_mod_None (π : DSHandler (GF := GF) true ts m) (P : IProp GF) :
    ⊢ (|==> |~[- @ π]~> P) -∗ |~[- @ π]~> P := by
  iintro h
  iapply fupd_switch_mod_None
  imod h with h
  imodintro
  iexact h

@[rocq_alias dimsum.core.iris.sim.switch_mod_switch_mod_None]
theorem switch_mod_switch_mod_None (π : DSHandler (GF := GF) true ts m) (P : IProp GF) (κ : Option EV) :
    ⊢ (|~[κ @ π]~> |~[- @ π]~> P) -∗ |~[κ @ π]~> P := by
  iintro h
  ieval (unfold switch_mod)
  iintro %σ hv hs
  iapply switch_mod_elim $$ hv h
  iintro %y hy h
  iapply sim_gen_stop
  iapply switch_mod_elim $$ hy h
  iintro %z hz hp
  iapply sim_suspended_elim $$ hz hs hp

@[rocq_alias dimsum.core.iris.sim.elim_modal_fupd_switch_mod_None]
instance elim_modal_fupd_switch_mod_None p io (P : IProp GF) (π : DSHandler (GF := GF) true ts m) (Q : IProp GF) :
    ElimModal True p io false iprop(|={∅}=> P) P (|~[- @ π]~> Q) (|~[- @ π]~> Q) where
  elim_modal _ := by
    refine (sep_mono_left intuitionisticallyIf_elim).trans ?_
    iintro ⟨hp,ht⟩
    iapply fupd_switch_mod_None
    imod hp with hp
    imodintro
    iapply ht $$ hp

@[rocq_alias dimsum.core.iris.sim.elim_modal_bupd_switch_mod_None]
instance elim_modal_bupd_switch_mod_None p io (P : IProp GF) (π : DSHandler (GF := GF) true ts m) (Q : IProp GF) :
    ElimModal True p io false iprop(|==> P) P (|~[- @ π]~> Q) (|~[- @ π]~> Q) where
  elim_modal _ := by
    refine (sep_mono_left intuitionisticallyIf_elim).trans ?_
    iintro ⟨hp,ht⟩
    iapply bupd_switch_mod_None
    imod hp with hp
    imodintro
    iapply ht $$ hp

@[rocq_alias dimsum.core.iris.sim.from_modal_switch_mod_None]
instance from_modal_switch_mod_None (π : DSHandler (GF := GF) true ts m) io (P : IProp GF) :
    FromModal io modality_id True (|~[- @ π]~> P) (|~[- @ π]~> P) P where
  from_modal _ := switch_mod_None_intro π P

end silentSwitch

/-! ## Switching on reception (1468–1523) -/

section receive
variable {GF : BundledGFunctors.{s+1,s+1,s+1}} [DimsumGS GF] {b₁ b₂ : Bool}
section definition
variable {t₁ t₂ : TgtSrc} {EV₁ : Type e} {EV₂ : Type u}
  {m₁ : ModTrans.{s,e} (io_event EV₁)} {m₂ : ModTrans.{s,u} EV₂}
local bi (IProp GF)

@[rocq_alias dimsum.core.iris.sim.switch_recv]
def switch_recv (π : DSHandler (GF := GF) b₁ t₁ m₁) (ψ : DSHandler (GF := GF) b₂ t₂ m₂)
    (e : EV₁) (P : IProp GF) : IProp GF :=
  match t₁ with
  | Tgt => iprop(∀ e', |~[(¿e') @ π ⤳ ψ]~> ⌜e' = e⌝ ∗ P)
  | Src => |~[(¿e) @ π ⤳ ψ]~> P

scoped notation:lead "¿[" e:max " @ " π:73 " ⤳ " ψ:73 "]~> " P:0 => switch_recv π ψ e iprop(P)
scoped notation:lead "¿[" e:max " @ " π:73 "]~> " P:0 => switch_recv π π e iprop(P)

end definition

variable {EV₁ : Type e} {EV₂ : Type u} {t₂ : TgtSrc}
  {m₁ : ModTrans.{s,e} (io_event EV₁)} {m₂ : ModTrans.{s,u} EV₂}
local bi (IProp GF)

@[rocq_alias dimsum.core.iris.sim.switch_recv_intro_tgt]
theorem switch_recv_intro_tgt (π : DSHandler (GF := GF) b₁ Tgt m₁) (ψ : DSHandler (GF := GF) b₂ t₂ m₂)
    (e : EV₁) (P : IProp GF) :
    ⊢ (∀ e', |~[(¿e') @ π ⤳ ψ]~> ⌜e' = e⌝ ∗ P) -∗ ¿[e @ π ⤳ ψ]~> P := by
  simp only [switch_recv]
  iintro h
  iexact h

@[rocq_alias dimsum.core.iris.sim.switch_recv_intro_src]
theorem switch_recv_intro_src (π : DSHandler (GF := GF) b₁ Src m₁) (ψ : DSHandler (GF := GF) b₂ t₂ m₂)
    (e : EV₁) (P : IProp GF) :
    ⊢ (|~[(¿e) @ π ⤳ ψ]~> P) -∗ ¿[e @ π ⤳ ψ]~> P := by
  simp only [switch_recv]
  iintro h
  iexact h

@[rocq_alias dimsum.core.iris.sim.switch_recv_elim_tgt]
theorem switch_recv_elim_tgt (π : DSHandler (GF := GF) b₁ Tgt m₁) (ψ : DSHandler (GF := GF) b₂ t₂ m₂)
    (e e' : EV₁) (P P' : IProp GF) :
    ⊢ (¿[e' @ π ⤳ ψ]~> P') -∗ (P' -∗ ⌜e = e'⌝ -∗ P) -∗ |~[(¿e) @ π ⤳ ψ]~> P := by
  simp only [switch_recv]
  iintro hs hp
  imod hs $$ %e with ⟨%he,h⟩
  iapply hp $$ h %he

@[rocq_alias dimsum.core.iris.sim.switch_recv_elim_src]
theorem switch_recv_elim_src (π : DSHandler (GF := GF) b₁ Src m₁) (ψ : DSHandler (GF := GF) b₂ t₂ m₂)
    (e : EV₁) (P P' : IProp GF) :
    ⊢ (¿[e @ π ⤳ ψ]~> P') -∗ (P' -∗ P) -∗ |~[(¿e) @ π ⤳ ψ]~> P := by
  simp only [switch_recv]
  iintro hs hp
  imod hs with h
  iapply hp $$ h

@[rocq_alias dimsum.core.iris.sim.elim_modal_switch_recv_tgt]
instance elim_modal_switch_recv_tgt (π : DSHandler (GF := GF) b₁ Tgt m₁) (ψ : DSHandler (GF := GF) b₂ t₂ m₂)
    (e e' : EV₁) io (P P' : IProp GF) :
    ElimModal True false io false (¿[e' @ π ⤳ ψ]~> P') P' (|~[(¿e) @ π ⤳ ψ]~> P) iprop(⌜e = e'⌝ -∗ P) where
  elim_modal _ := by
    simp only [intuitionisticallyIf_false']
    iintro ⟨hp,ht⟩
    iapply switch_recv_elim_tgt $$ hp ht

@[rocq_alias dimsum.core.iris.sim.elim_modal_switch_recv_src]
instance elim_modal_switch_recv_src (π : DSHandler (GF := GF) b₁ Src m₁) (ψ : DSHandler (GF := GF) b₂ t₂ m₂)
    (e : EV₁) io (P P' : IProp GF) :
    ElimModal True false io false (¿[e @ π ⤳ ψ]~> P') P' (|~[(¿e) @ π ⤳ ψ]~> P) P where
  elim_modal _ := by
    simp only [intuitionisticallyIf_false']
    iintro ⟨hp,ht⟩
    iapply switch_recv_elim_src $$ hp ht

end receive

/-! ## Stopping a switch and using it as a wand (1525–1563) -/

section ending
variable {GF : BundledGFunctors.{s+1,s+1,s+1}} [DimsumGS GF] {b : Bool} {ts : TgtSrc}
  {EV : Type e} {m : ModTrans.{s,e} EV}
local bi (IProp GF)

@[rocq_alias dimsum.core.iris.sim.switch_end]
def switch_end (π : DSHandler (GF := GF) b ts m) (κ : Option EV) : IProp GF :=
  iprop(∀ σ, π.ds_handler_name ⤳ σ -∗ π κ σ)

scoped notation:40 "|~[" κ:max " @ " π:73 "]" => switch_end π κ

variable {π : DSHandler (GF := GF) b ts m}

@[rocq_alias dimsum.core.iris.sim.switch_end_intro]
theorem switch_end_intro (κ : Option EV) :
    ⊢ (∀ σ, π.ds_handler_name ⤳ σ -∗ π κ σ) -∗ |~[κ @ π] := by
  unfold switch_end
  iintro h
  iexact h

@[rocq_alias dimsum.core.iris.sim.switch_end_elim]
theorem switch_end_elim (κ : Option EV) (σ : m.m_state) :
    ⊢ π.ds_handler_name ⤳ σ -∗ |~[κ @ π] -∗ π κ σ := by
  unfold switch_end
  iintro hv h
  iapply h $$ %σ hv

variable {b₂ : Bool} {t₂ : TgtSrc} {EV₂ : Type u} {m₂ : ModTrans.{s,u} EV₂}
  {ψ : DSHandler (GF := GF) b₂ t₂ m₂}

@[rocq_alias dimsum.core.iris.sim.from_wand_switch_mod]
instance from_wand_switch_mod (P : IProp GF) (κ : Option EV) io :
    FromWand (|~[κ @ π ⤳ ψ]~> P) io (ψ ⤆ P) (|~[κ @ π]) where
  from_wand := by
    unfold switch_end switch_mod
    iintro h %σ hv hs
    iapply h $$ hs %σ hv

@[rocq_alias dimsum.core.iris.sim.into_wand_switch_mod]
instance into_wand_switch_mod (P : IProp GF) (κ : Option EV) mode (Q R : IProp GF) p q
    [h : IntoWand p q iprop(ψ ⤆ P -∗ |~[κ @ π]) mode Q R] :
    IntoWand p q (|~[κ @ π ⤳ ψ]~> P) mode Q R where
  into_wand := by
    refine Entails.trans (intuitionisticallyIf_mono ?_) h.into_wand
    unfold switch_mod switch_end
    iintro h hs %σ hv
    iapply h $$ %σ hv hs

end ending

/-! ## I/O tokens and switch lifting (1565–1684) -/

section switchLifting
variable {GF : BundledGFunctors.{max s e+1,max s e+1,max s e+1}} [DimsumGS GF]
  {EV : Type e} {mt ms : ModTrans.{max s e,e} (io_event EV)}
local bi (IProp GF)
variable (γ : SimMNames mt ms)

@[rocq_alias dimsum.core.iris.sim.Γ_tgt]
def Γ_tgt (κ : Option EV) : IProp GF :=
  γ.mnSio ⤳↑ (match κ with | some e => IORecv e | none => IOInside)

@[rocq_alias dimsum.core.iris.sim.Γ_src_recv]
def Γ_src_recv (e : EV) : IProp GF :=
  iprop(γ.mnSio ⤳↑ IOInside ∗ γ.mnSκ ⤳↑ (¿e))

@[rocq_alias dimsum.core.iris.sim.Γ_src_send]
def Γ_src_send (e : EV) : IProp GF :=
  iprop(γ.mnSio ⤳↑ IOOutside ∗ γ.mnSκ ⤳↑ (¡e))

@[rocq_alias dimsum.core.iris.sim.Γ_src_None]
def Γ_src_None (κ : Option EV) : IProp GF :=
  iprop(γ.mnSκ ⤳↑ none ∗ Γ_tgt γ κ)

local notation "πₜ" => sim_tgt_handler γ
local notation "πₛ" => sim_src_handler γ

private theorem tgt_name : (sim_tgt_handler (GF := GF) γ).ds_handler_name = γ.mnSσt := rfl

private theorem src_name : (sim_src_handler (GF := GF) γ).ds_handler_name = γ.mnSσs := rfl

private theorem tgt_handle : (sim_tgt_handler (GF := GF) γ).ds_handle = sim_tgtP γ := rfl

private theorem src_handle : (sim_src_handler (GF := GF) γ).ds_handle =
    fun κ y => iprop(∀ x ioc, γ.mnSσt ⤳ x -∗ γ.mnSio ⤳↑ ioc -∗ sim_srcP γ x ioc κ y) := rfl

@[rocq_alias dimsum.core.iris.sim.sim_tgt_switch_out]
theorem sim_tgt_switch_out (P : IProp GF) (e : EV) :
    ⊢ Γ_tgt γ none -∗ (Γ_src_send γ e -∗ P) -∗ |~[(¡e) @ πₜ ⤳ πₛ]~> P := by
  simp only [switch_mod,sim_suspended,tgt_name,src_name,tgt_handle,sim_tgtP,Γ_tgt,Γ_src_send]
  iintro h hp %x hx hs %y %ioc hy hk hi %hio
  icases mstate_var_merge γ.mnSio $$ hi h with ⟨%he,hi⟩
  obtain rfl := ULift.up.inj he
  imod mstate_var_split γ.mnSio (ULift.up IOOutside) $$ hi with ⟨hi,hi'⟩
  iapply sim_src_handler_elim γ y x IOOutside $$ hx hi
  iapply hs $$ %y hy
  iapply hp
  iframe

@[rocq_alias dimsum.core.iris.sim.sim_tgt_switch_in]
theorem sim_tgt_switch_in (P : IProp GF) (e e' : EV) :
    ⊢ Γ_tgt γ (some e) -∗ (⌜e = e'⌝ -∗ Γ_src_recv γ e -∗ P) -∗ |~[(¿e') @ πₜ ⤳ πₛ]~> P := by
  simp only [switch_mod,sim_suspended,tgt_name,src_name,tgt_handle,sim_tgtP,Γ_tgt,Γ_src_recv]
  iintro h hp %x hx hs %y %ioc hy hk hi %hio
  icases mstate_var_merge γ.mnSio $$ hi h with ⟨%he,hi⟩
  obtain rfl := ULift.up.inj he
  obtain rfl := (Prod.mk.inj hio).2
  imod mstate_var_split γ.mnSio (ULift.up IOInside) $$ hi with ⟨hi,hi'⟩
  iapply sim_src_handler_elim γ y x IOInside $$ hx hi
  iapply hs $$ %y hy
  iapply hp $$ %rfl
  iframe

@[rocq_alias dimsum.core.iris.sim.sim_tgt_switch_None]
theorem sim_tgt_switch_None (κ : Option EV) (P : IProp GF) :
    ⊢ Γ_tgt γ κ -∗ (Γ_src_None γ κ -∗ P) -∗ |~[- @ πₜ ⤳ πₛ]~> P := by
  simp only [switch_mod,sim_suspended,tgt_name,src_name,tgt_handle,sim_tgtP,Γ_src_None]
  iintro h hp %x hx hs %y %ioc hy hk hi %_
  iapply sim_src_handler_elim γ y x ioc $$ hx hi
  iapply hs $$ %y hy
  iapply hp
  cases κ <;> iframe

@[rocq_alias dimsum.core.iris.sim.sim_src_switch_in]
theorem sim_src_switch_in (P : IProp GF) (e : EV) :
    ⊢ Γ_src_recv γ e -∗ (Γ_tgt γ none -∗ P) -∗ |~[(¿e) @ πₛ ⤳ πₜ]~> P := by
  simp only [switch_mod,sim_suspended,tgt_name,src_name,src_handle,sim_srcP,Γ_src_recv,Γ_tgt]
  iintro ⟨hi,hk⟩ hp %y hy hs %x %ioc hx hi' %k hk'
  ileft
  icases mstate_var_merge γ.mnSκ $$ hk' hk with ⟨%he,hk⟩
  isplit
  · ipureintro
    exact ULift.up.inj he
  icases mstate_var_merge γ.mnSio $$ hi' hi with ⟨%he,hi⟩
  obtain rfl := ULift.up.inj he
  imod mstate_var_split γ.mnSio (ULift.up IOInside) $$ hi with ⟨hi,hi'⟩
  iapply sim_tgt_handler_elim γ x y IOInside (by nofun) $$ hy hk hi
  iapply hs $$ %x hx
  iapply hp $$ hi'

@[rocq_alias dimsum.core.iris.sim.sim_src_switch_out]
theorem sim_src_switch_out (P : IProp GF) (e : EV) :
    ⊢ Γ_src_send γ e -∗ (∀ a, Γ_tgt γ (some a) -∗ P) -∗ |~[(¡e) @ πₛ ⤳ πₜ]~> P := by
  simp only [switch_mod,sim_suspended,tgt_name,src_name,src_handle,sim_srcP,Γ_src_send,Γ_tgt]
  iintro ⟨hi,hk⟩ hp %y hy hs %x %ioc hx hi' %k hk'
  ileft
  icases mstate_var_merge γ.mnSκ $$ hk' hk with ⟨%he,hk⟩
  isplit
  · ipureintro
    exact ULift.up.inj he
  icases mstate_var_merge γ.mnSio $$ hi' hi with ⟨%he,hi⟩
  obtain rfl := ULift.up.inj he
  iapply (sim_unfold (mt := io_trans mt) (ms := ms) _ y).mpr
  unfold sim_pre
  iapply sim_tgt_step_end
  iintro %κ %p %h
  imodintro
  cases h with
  | @IOOutsideS a =>
    iexists (IORecv a,x)
    isplit
    · ipureintro
      rfl
    iapply ord_later_intro
    imodintro
    simp only [ds_lift_apply]
    iapply sim_gen_stop
    simp only [ds_lift_apply]
    isplit
    · ipureintro
      trivial
    imod mstate_var_split γ.mnSio (ULift.up (IORecv a)) $$ hi with ⟨hi,hi'⟩
    iapply sim_tgt_handler_elim γ x y (IORecv a) (by nofun) $$ hy hk hi
    iapply hs $$ %x hx
    iapply hp $$ %a hi'

@[rocq_alias dimsum.core.iris.sim.sim_src_switch_None]
theorem sim_src_switch_None (P : IProp GF) (κ : Option EV) :
    ⊢ Γ_src_None γ κ -∗ (Γ_tgt γ κ -∗ P) -∗ |~[- @ πₛ ⤳ πₜ]~> P := by
  simp only [switch_mod,sim_suspended,tgt_name,src_name,src_handle,sim_srcP,Γ_src_None,Γ_tgt]
  iintro ⟨hk,hi⟩ hp %y hy hs %x %ioc hx hi' %k hk'
  ileft
  icases mstate_var_merge γ.mnSκ $$ hk' hk with ⟨%he,hk⟩
  isplit
  · ipureintro
    exact ULift.up.inj he
  icases mstate_var_merge γ.mnSio $$ hi' hi with ⟨%he,hi⟩
  obtain rfl := ULift.up.inj he
  let i := match κ with | some e => IORecv e | none => IOInside
  have hio : i ≠ IOOutside := by cases κ <;> nofun
  imod mstate_var_split γ.mnSio (ULift.up i) $$ hi with ⟨hi,hi'⟩
  iapply sim_tgt_handler_elim γ x y i hio $$ hy hk hi
  iapply hs $$ %x hx
  cases κ <;> iapply hp $$ hi'

@[rocq_alias dimsum.core.iris.sim.sim_tgt_switch_in_continue]
theorem sim_tgt_switch_in_continue (P : IProp GF) (e e' : EV) :
    ⊢ Γ_tgt γ (some e) -∗ (⌜e = e'⌝ -∗ (|~[(¿e') @ πₛ]~> Γ_src_None γ none) -∗ P) -∗
      |~[(¿e') @ πₜ ⤳ πₛ]~> P := by
  iintro h hp
  iapply sim_tgt_switch_in $$ h
  unfold Γ_src_recv
  iintro %he ⟨hi,hk⟩
  subst e'
  iapply hp $$ %rfl
  simp only [switch_mod,sim_suspended,src_name,src_handle,sim_srcP,Γ_src_None,Γ_tgt]
  iintro %y hy hs %x %ioc hx hi' %k hk'
  icases mstate_var_merge γ.mnSκ $$ hk' hk with ⟨%he,hk⟩
  icases mstate_var_merge γ.mnSio $$ hi' hi with ⟨%he',hi⟩
  obtain rfl := ULift.up.inj he'
  ileft
  isplit
  · ipureintro
    exact ULift.up.inj he
  imod mstate_var_split γ.mnSio (ULift.up IOInside) $$ hi with ⟨hi,hi'⟩
  iapply sim_tgt_handler_elim γ x y IOInside (by nofun) $$ hy hk hi
  iapply sim_gen_stop
  simp only [tgt_handle,sim_tgtP]
  iintro %y' %ioc hy' hk hi %_
  iapply sim_src_handler_elim γ y' x ioc $$ hx hi
  iapply hs $$ %y' hy'
  iframe

end switchLifting

/-! ## I/O simulation and adequacy (1686–1735) -/

@[rocq_alias dimsum.core.iris.sim.sim_io]
def sim_io {GF : BundledGFunctors.{s+1,s+1,s+1}} [DimsumGS GF] {EV : Type e}
    (mt : Module.{u,e} (io_event EV)) (ms : Module.{v,e} (io_event EV)) : IProp GF :=
  (IOOutside,mt.m_init) ⪯{io_trans mt.m_trans,ms.m_trans} ms.m_init

scoped notation:50 mt:51 " ⪯¿¡ " ms:51 => sim_io mt ms

section ioSimulation
variable {GF : BundledGFunctors.{max s e+1,max s e+1,max s e+1}} [DimsumGS GF]
  {EV : Type e} {mt ms : Module.{max s e,e} (io_event EV)}
local bi (IProp GF)

@[rocq_alias dimsum.core.iris.sim.sim_io_intro]
theorem sim_io_intro [Inhabited mt.m_trans.m_state] [Inhabited ms.m_trans.m_state]
    [Inhabited EV] :
    ⊢ (∀ γ : SimMNames mt.m_trans ms.m_trans,
        sim_src_handler γ ⤆ ((sim_src_handler (GF := GF) γ).ds_handler_name ⤳ - -∗ ms.m_init ≈≈> sim_src_handler γ) -∗
        (sim_tgt_handler (GF := GF) γ).ds_handler_name ⤳ - -∗
        (∀ e, Γ_tgt γ (some e) -∗ mt.m_init ≈≈> sim_tgt_handler γ)) -∗
      mt ⪯¿¡ ms := by
  unfold sim_io
  iintro hw
  imod sim_gen_sim_alloc_state mt.m_trans ms.m_trans with ⟨%γ,hx,hy,hk,hi⟩
  iapply (sim_unfold (mt := io_trans mt.m_trans) (ms := ms.m_trans) _ _).mpr
  unfold sim_pre
  iapply sim_tgt_step_end
  iintro %κ %p %h
  cases h with
  | @IOOutsideS a =>
    imod mstate_var_split γ.mnSσs ms.m_init $$ hy with ⟨hy,hy'⟩
    imod mstate_var_split γ.mnSio (ULift.up (IORecv a)) $$ hi with ⟨hi,hi'⟩
    imodintro
    iexists (IORecv a,mt.m_init)
    isplit
    · ipureintro
      rfl
    iapply ord_later_intro
    imodintro
    simp only [ds_lift_apply]
    iapply sim_gen_stop
    simp only [ds_lift_apply]
    isplit
    · ipureintro
      trivial
    iapply sim_tgt_handler_elim γ mt.m_init ms.m_init (IORecv a) (by nofun) $$ hy hk hi
    simp only [src_name,tgt_name,Γ_tgt]
    iapply hw $$ %γ [hy'] hx %a hi'
    unfold sim_suspended
    simp only [src_name]
    iintro %y hy hc
    icases mstate_var_merge $$ hy hy' with ⟨%he,hy⟩
    subst y
    iapply hc $$ hy

end ioSimulation

@[rocq_alias dimsum.core.iris.sim.sim_io_adequacy']
theorem sim_io_adequacy' (GF : BundledGFunctors.{max s e+1,max s e+1,max s e+1}) (EV : Type e)
    (mt ms : Module.{max s e,e} (io_event EV)) [pre : DimsumPreG GF] [VisNoAng ms.m_trans]
    (hsim : ∀ [inv : InvGS GF] [ord : OrdLaterGS GF],
      letI : DimsumGS GF := ⟨inv,ord,pre.dimsum_pre_mstateG⟩;
      ⊢@{IProp GF} |={⊤}=> mt ⪯¿¡ ms) :
    trefines (io_mod mt) ms :=
  sim_adequacy GF (io_event EV) (io_mod mt) ms ⊤ hsim

@[rocq_alias dimsum.core.iris.sim.sim_io_adequacy]
theorem sim_io_adequacy (GF : BundledGFunctors.{max s e+1,max s e+1,max s e+1}) (EV : Type e)
    (mt ms : Module.{max s e,e} (io_event EV)) [pre : DimsumPreG GF] [VisNoAng ms.m_trans]
    [rio : RespectfulIO mt]
    (hsim : ∀ [inv : InvGS GF] [ord : OrdLaterGS GF],
      letI : DimsumGS GF := ⟨inv,ord,pre.dimsum_pre_mstateG⟩;
      ⊢@{IProp GF} |={⊤}=> mt ⪯¿¡ ms) :
    trefines mt ms :=
  rio.respectfulIO.trans (sim_io_adequacy' GF EV mt ms hsim)

attribute [irreducible] sim_suspended switch_mod switch_recv switch_end sim_io

end DimSum
