/-
Copyright (c) The Iris-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
Adapted for universe-polymorphic ghost variables from Instances/Lib/GhostVar.lean
at dd3afcc7. See LICENSE.iris-lean and NOTICE.iris-lean.
-/
module

public import Iris.Algebra.Lib.DFracAgree
public import Iris.BI.Lib.Fractional
public import DimSum.Iris.Adapter
public import Iris.ProofMode

@[expose] public section

local stepindex Nat

namespace DimSum.IrisAdapter

open Iris Iris.BI Iris.DFrac Iris.DFracAgree Iris.ProofMode
universe u

local bi (IProp GF)

/-! ## Ghost variable -/

abbrev GhostVarF (A : Type u) : COFE.OFunctorPre.{0,u,u,u} := constantRF (DFracAgreeR (DiscreteO A))

@[rocq_alias iris.base_logic.lib.ghost_var.ghost_varG]
class GhostVarG (GF : BundledGFunctors.{u,u,u}) (A : Type u) where [elemG : ElemG GF (GhostVarF A)]

attribute [reducible, instance] GhostVarG.elemG

def «ghost_varΣ» (A : Type u) : GFunctors.{u} := [⟨GhostVarF A⟩]

instance «subG_ghost_varΣ» (GF : BundledGFunctors.{u,u,u}) (A : Type u)
    [h : SubG («ghost_varΣ» A) GF] : GhostVarG GF A where
  elemG := h.get ⟨0,Nat.zero_lt_succ 0⟩

variable {GF : BundledGFunctors.{u,u,u}} {A : Type u} [GhostVarG GF A]

@[rocq_alias iris.base_logic.lib.ghost_var.ghost_var]
def ghost_var (γ : GName) (dq : DFrac) (a : A) : IProp GF :=
  iOwn (F := GhostVarF A) γ (mk dq ⟨a⟩)

scoped notation γ " ↪VAR{" dq "} " a => ghost_var γ dq a
scoped notation γ " ↪VAR " a => ghost_var γ (DFrac.own 1) a

@[rocq_alias iris.base_logic.lib.ghost_var.ghost_var_timeless]
instance (γ : GName) (dq : DFrac) (a : A) : Timeless (PROP := IProp GF) (γ ↪VAR{dq} a) := by
  unfold ghost_var
  infer_instance

@[rocq_alias iris.base_logic.lib.ghost_var.ghost_var_persistent]
instance (γ : GName) (a : A) : Persistent (PROP := IProp GF) (γ ↪VAR{.discard} a) := by
  unfold ghost_var
  infer_instance

@[rocq_alias iris.base_logic.lib.ghost_var.ghost_var_fractional]
instance ghost_var_fractional (γ : GName) (a : A) :
    Fractional (PROP := IProp GF) (fun q : Qp => γ ↪VAR{.own q} a) where
  fractional _ _  := (BiEntails.of_eq (congrArg (iOwn γ) Frac.mk_op)).trans iOwn_op

@[rocq_alias iris.base_logic.lib.ghost_var.ghost_var_as_fractional]
instance (γ : GName) (a : A) (q : Qp) :
    AsFractional (PROP := IProp GF) (γ ↪VAR{.own q} a) ioΦ (fun q => γ ↪VAR{.own q} a) ioq q where
  as_fractional := .rfl
  as_fractional_fractional := ghost_var_fractional γ a

@[rocq_alias iris.base_logic.lib.ghost_var.ghost_var_alloc]
theorem ghost_var_alloc (a : A) : ⊢ |==> ∃ γ, γ ↪VAR a :=
  iOwn_alloc _ (mk_valid.mpr valid_own_one)

@[rocq_alias iris.base_logic.lib.ghost_var.ghost_var_valid_2]
theorem ghost_var_valid_2 (γ : GName) (a1 : A) (dq1 : DFrac) (a2 : A) (dq2 : DFrac) :
    ⊢ (γ ↪VAR{dq1} a1) -∗ (γ ↪VAR{dq2} a2) -∗ ⌜✓ (dq1 • dq2) ∧ a1 = a2⌝ := by
  unfold ghost_var
  iintro Hvar1 Hvar2
  icombine Hvar1 Hvar2 gives %H
  obtain ⟨Hq, Ha⟩ := op_valid.mp H
  ipureintro
  grind

@[rocq_alias iris.base_logic.lib.ghost_var.ghost_var_agree]
theorem ghost_var_agree (γ : GName) (a1 : A) (dq1 : DFrac) (a2 : A) (dq2 : DFrac) :
    ⊢ (γ ↪VAR{dq1} a1) -∗ (γ ↪VAR{dq2} a2) -∗ ⌜a1 = a2⌝ := by
  iintro Hvar1 Hvar2
  ihave ⟨-, $⟩ := ghost_var_valid_2 $$ Hvar1 Hvar2

@[rocq_alias iris.base_logic.lib.ghost_var.ghost_var_combine_gives]
instance (γ : GName) (a1 : A) (dq1 : DFrac) (a2 : A) (dq2 : DFrac) :
    CombineSepGives (PROP := IProp GF) (γ ↪VAR{dq1} a1) (γ ↪VAR{dq2} a2)
      iprop(⌜✓ (dq1 • dq2) ∧ a1 = a2⌝) where
  combine_sep_gives := by
    iintro ⟨H1, H2⟩
    icases ghost_var_valid_2 $$ H1 H2 with %H
    itrivial

@[rocq_alias iris.base_logic.lib.ghost_var.ghost_var_update]
theorem ghost_var_update (b : A) (γ : GName) (a : A) :
    ⊢ (γ ↪VAR a) ==∗ γ ↪VAR b := by
  unfold ghost_var
  iapply iOwn_update (.exclusive (mk_valid.mpr valid_own_one))

/-! ### Framing support -/

@[rocq_alias iris.base_logic.lib.ghost_var.frame_ghost_var]
instance (p : Bool) (γ : GName) (a : A) (q1 q2 q : Qp) [FrameFractionalQp q1 q2 q] :
    Frame (PROP := IProp GF) p (γ ↪VAR{.own q1} a) (γ ↪VAR{.own q2} a) (γ ↪VAR{.own q} a) :=
  frame_fractional (fun q => γ ↪VAR{.own q} a) q1 q2 q

end DimSum.IrisAdapter
