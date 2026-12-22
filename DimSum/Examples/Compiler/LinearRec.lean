/-
DimSum, dimsum_examples/compiler/linear_rec.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.Examples.Rec
import DimSum.Stdpp.Submap

/-! The A-normal subset of Rec and its interpretation. -/

@[expose] public section

namespace DimSum.Examples

open Iris.Std Iris.Std.PartialMap

universe s
section linear_rec
variable [params : RecLabelParams]

@[rocq_alias dimsum.examples.compiler.linear_rec.var_val]
inductive VarVal where
  | VVar (v : Ident)
  | VVal (v : StaticVal)
  deriving DecidableEq

attribute [rocq_alias dimsum.examples.compiler.linear_rec.VVar] VarVal.VVar
attribute [rocq_alias dimsum.examples.compiler.linear_rec.VVal] VarVal.VVal
export VarVal (VVar VVal)
attribute [rocq_alias dimsum.examples.compiler.linear_rec.var_val_eqdec] instDecidableEqVarVal

@[rocq_alias dimsum.examples.compiler.linear_rec.var_val_to_expr]
def var_val_to_expr : VarVal → RecExpr
  | VVar v => Var v
  | VVal v => Val (static_val_to_val v)

@[rocq_alias dimsum.examples.compiler.linear_rec.lookup_var_val]
def lookup_var_val (vs : GMap Ident RecVal) : VarVal → Option RecVal
  | VVal v => some (static_val_to_val v)
  | VVar v => vs !! v

@[rocq_alias dimsum.examples.compiler.linear_rec.lookup_var_val_to_expr]
theorem lookup_var_val_to_expr (vs : GMap Ident RecVal) (v : VarVal) (v' : RecVal)
    (hv : lookup_var_val vs v = some v') : subst_map vs (var_val_to_expr v) = Val v' := by
  cases v with
  | VVar x => simp only [lookup_var_val] at hv; simp [var_val_to_expr, subst_map, hv]
  | VVal w => cases hv; rfl

@[rocq_alias dimsum.examples.compiler.linear_rec.lookup_var_val_to_expr_fmap]
theorem lookup_var_val_to_expr_fmap (vs : GMap Ident RecVal) (v : List VarVal) (v' : List RecVal)
    (hv : List.Forall₂ (fun x y => lookup_var_val vs x = some y) v v') :
    (v.map var_val_to_expr).map (subst_map vs) = v'.map Val := by
  induction hv with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons, List.map_cons, lookup_var_val_to_expr _ _ _ h, ih, List.map_cons]

@[rocq_alias dimsum.examples.compiler.linear_rec.lookup_var_val_mono]
theorem lookup_var_val_mono (vs vs' : GMap Ident RecVal) (v : VarVal) (v' : RecVal)
    (hv : lookup_var_val vs v = some v') (hs : vs ⊆ vs') :
    lookup_var_val vs' v = some v' := by
  cases v with
  | VVal => exact hv
  | VVar x => exact lookup_weaken vs vs' x v' hv hs

@[rocq_alias dimsum.examples.compiler.linear_rec.var_val_is_static]
theorem var_val_is_static (v : VarVal) : is_static_expr false (var_val_to_expr v) := by
  cases v with
  | VVar => rfl
  | VVal w => cases w <;> rfl

@[rocq_alias dimsum.examples.compiler.linear_rec.lexpr_op]
inductive LExprOp where
  | LVarVal (v : VarVal)
  | LBinOp (v₁ : VarVal) (o : RecBinOp) (v₂ : VarVal)
  | LLoad (v : VarVal)
  | LStore (v₁ v₂ : VarVal)
  | LCall (v : VarVal) (args : List VarVal)

attribute [rocq_alias dimsum.examples.compiler.linear_rec.LVarVal] LExprOp.LVarVal
attribute [rocq_alias dimsum.examples.compiler.linear_rec.LBinOp] LExprOp.LBinOp
attribute [rocq_alias dimsum.examples.compiler.linear_rec.LLoad] LExprOp.LLoad
attribute [rocq_alias dimsum.examples.compiler.linear_rec.LStore] LExprOp.LStore
attribute [rocq_alias dimsum.examples.compiler.linear_rec.LCall] LExprOp.LCall
export LExprOp (LVarVal LBinOp LLoad LStore LCall)

@[rocq_alias dimsum.examples.compiler.linear_rec.lexpr_op_to_expr]
def lexpr_op_to_expr : LExprOp → RecExpr
  | LVarVal v => var_val_to_expr v
  | LBinOp v₁ o v₂ => BinOp (var_val_to_expr v₁) o (var_val_to_expr v₂)
  | LLoad v => Load (var_val_to_expr v)
  | LStore v₁ v₂ => Store (var_val_to_expr v₁) (var_val_to_expr v₂)
  | LCall v args => Call (var_val_to_expr v) (args.map var_val_to_expr)

@[rocq_alias dimsum.examples.compiler.linear_rec.lexpr_op_is_static]
theorem lexpr_op_is_static (e : LExprOp) : is_static_expr false (lexpr_op_to_expr e) := by
  cases e <;> simp [lexpr_op_to_expr, is_static_expr, var_val_is_static, List.all_eq_true]

@[rocq_alias dimsum.examples.compiler.linear_rec.lexpr]
inductive LExpr where
  | LLetE (v : Ident) (e₁ : LExprOp) (e₂ : LExpr)
  | LIf (e₁ : LExprOp) (e₂ e₃ : LExpr)
  | LEnd (e : LExprOp)

attribute [rocq_alias dimsum.examples.compiler.linear_rec.LLetE] LExpr.LLetE
attribute [rocq_alias dimsum.examples.compiler.linear_rec.LIf] LExpr.LIf
attribute [rocq_alias dimsum.examples.compiler.linear_rec.LEnd] LExpr.LEnd
export LExpr (LLetE LIf LEnd)

@[rocq_alias dimsum.examples.compiler.linear_rec.lexpr_to_expr]
def lexpr_to_expr : LExpr → RecExpr
  | LLetE v e₁ e₂ => LetE v (lexpr_op_to_expr e₁) (lexpr_to_expr e₂)
  | LIf e₁ e₂ e₃ => If (lexpr_op_to_expr e₁) (lexpr_to_expr e₂) (lexpr_to_expr e₃)
  | LEnd e => lexpr_op_to_expr e

@[rocq_alias dimsum.examples.compiler.linear_rec.lexpr_is_static]
theorem lexpr_is_static (e : LExpr) : is_static_expr false (lexpr_to_expr e) := by
  induction e <;> simp_all [lexpr_to_expr, is_static_expr, lexpr_op_is_static]

@[rocq_alias dimsum.examples.compiler.linear_rec.lfndef]
structure LFnDef where
  lfd_args : List Ident
  lfd_static_vars : List (Ident × Int)
  lfd_vars : List (Ident × Int)
  lfd_body : LExpr

attribute [rocq_alias dimsum.examples.compiler.linear_rec.Build_lfndef] LFnDef.mk
attribute [rocq_alias dimsum.examples.compiler.linear_rec.lfd_args] LFnDef.lfd_args
attribute [rocq_alias dimsum.examples.compiler.linear_rec.lfd_static_vars] LFnDef.lfd_static_vars
attribute [rocq_alias dimsum.examples.compiler.linear_rec.lfd_vars] LFnDef.lfd_vars
attribute [rocq_alias dimsum.examples.compiler.linear_rec.lfd_body] LFnDef.lfd_body
export LFnDef (lfd_args lfd_static_vars lfd_vars lfd_body)

@[rocq_alias dimsum.examples.compiler.linear_rec.lfndef_to_fndef]
def lfndef_to_fndef (fn : LFnDef) : FnDef :=
  ⟨fn.lfd_args, fn.lfd_static_vars, fn.lfd_vars, lexpr_to_expr fn.lfd_body, lexpr_is_static _⟩

@[rocq_alias dimsum.examples.compiler.linear_rec.linear_rec_init]
def linear_rec_init (fns : GMap Ident LFnDef) : RecState.{s} :=
  rec_init (PartialMap.map lfndef_to_fndef fns)

@[rocq_alias dimsum.examples.compiler.linear_rec.linear_rec_mod]
abbrev linear_rec_mod (fns : GMap Ident LFnDef) : Module.{s,0} rec_event :=
  ⟨rec_trans, linear_rec_init fns⟩

end linear_rec

end DimSum.Examples
