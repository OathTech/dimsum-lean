/-
DimSum, dimsum/iris/sim.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import Iris.ProofMode
public import DimSum.Iris.Adapter.FUpd
public import DimSum.Iris.Adapter.GhostVar
public import DimSum.Module
public import DimSum.TRefines
public import DimSum.Iris.OrdLater
public import Iris.BI.Lib.Fixpoint
import DimSum.Axioms
import DimSum.IOMod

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

@[rocq_alias dimsum.core.iris.sim.«subG_mstateΣ»]
instance «subG_mstateΣ» (GF : BundledGFunctors.{s+1,s+1,s+1})
    [h : SubG «mstateΣ» GF] : MStateG GF where
  mstate_ghost_varG := «subG_ghost_varΣ» _ _ (h := h)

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

scoped notation:40 γ:41 " ⤳ " σ:41 => mstate_var γ σ
scoped notation:40 γ:41 " ⤳ " "-" => mstate_var_full γ
scoped notation:40 γ:41 " ⤳@{" S "} " "-" => mstate_var_full (S := S) γ

@[rocq_alias dimsum.core.iris.sim.mstate_var_alloc]
theorem mstate_var_alloc (S : Type s) [Inhabited S] : ⊢ |==> ∃ γ, γ ⤳@{S} - := by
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
  icombine h₁ h₂ gives %⟨-,h⟩
  have e : σ₁ = σ₂ := eq_of_heq (MStateVarType.mk.inj h).2
  subst σ₂
  isplit
  · ipureintro
    rfl
  iexists σ₁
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

@[rocq_alias dimsum.core.iris.sim.«subG_dimsumΣ»]
instance «subG_dimsumΣ» (GF : BundledGFunctors.{s+1,s+1,s+1})
    [h : SubG «dimsumΣ» GF] : DimsumPreG GF where
  dimsum_pre_invG := «subG_invΣ» GF (h := h.left.right)
  dimsum_pre_ord_laterG := «subG_ord_laterΣ» GF (h := h.left.left)
  dimsum_pre_mstateG := «subG_mstateΣ» GF (h := h.right)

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

scoped syntax:max "▷ₒ? " term:max ppSpace term:40 : term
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
    cases ts
    · exact ord_later_intro P
    · exact .rfl

end side

end DimSum
