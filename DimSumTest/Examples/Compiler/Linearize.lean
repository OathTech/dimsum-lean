module

import DimSum.Examples.Compiler.Linearize

namespace DimSumTest.Compiler.Linearize
open DimSum DimSum.Examples

open cr2a_linearize
attribute [local instance] default_rec_label_params

example : ¬ cr2a_linearize.Error := fun e => nomatch e
example : Type := CompilerSuccess cr2a_linearize.Error LFnDef

-- The four runs and the function computation all end in Abort.
-- The expected names here are single digits encoded independently of pretty_N.
private def num (n : Int) : VarVal := VVal (StaticValNum n)
private def tmp (n : Nat) : Ident := [36, UInt8.ofNat (48 + n), 36]
private def x : VarVal := VVar (Ident.ofString "x")
private def t (n : Nat) := VVar (tmp n)
private def val (n : Int) : RecExpr := Val (ValNum n)
private def code (e : LExpr) : LExpr :=
  LLetE (tmp 0) (LBinOp x OffsetOp (num 2))
    (LLetE (tmp 1) (LLoad x)
      (LLetE (tmp 2) (LCall (VVal (StaticValFn (Ident.ofString "f"))) [t 1, num 1])
        (LLetE (tmp 3) (LBinOp (t 0) AddOp (t 2)) e)))

example : crun 0 (pass (expr_to_static_expr test_fn_1.fd_body)) =
    CResult 4 code (CSuccess (t 3)) := by cbv

example : crun 0 (pass (expr_to_static_expr
    (LetE (Ident.ofString "v") (BinOp (val 1) AddOp (val 1)) (Var (Ident.ofString "v"))))) =
    CResult 1 (fun e => LLetE (tmp 0) (LBinOp (num 1) AddOp (num 1))
      (LLetE (Ident.ofString "v") (LVarVal (t 0)) e)) (CSuccess (VVar (Ident.ofString "v"))) := by cbv

example : crun 0 (pass (expr_to_static_expr (BinOp
    (If (val 1) (BinOp (val 1) AddOp (val 2)) (val 3)) AddOp (Var (Ident.ofString "x"))))) =
    CResult 3 (fun e =>
      let rest := LLetE (tmp 2) (LBinOp (t 1) AddOp x) e
      LIf (LVarVal (num 1))
        (LLetE (tmp 0) (LBinOp (num 1) AddOp (num 2))
          (LLetE (tmp 1) (LVarVal (t 0)) rest))
        (LLetE (tmp 1) (LVarVal (num 3)) rest)) (CSuccess (t 2)) := by cbv

example : crun 0 (pass (expr_to_static_expr (BinOp
    (If (val 1) (BinOp (val 1) AddOp (val 2)) (If (val 1) (val 2) (val 3)))
    AddOp (Var (Ident.ofString "x"))))) =
    CResult 4 (fun e =>
      let rest := LLetE (tmp 3) (LBinOp (t 2) AddOp x) e
      let join₂ := LLetE (tmp 2) (LVarVal (t 1)) rest
      LIf (LVarVal (num 1))
        (LLetE (tmp 0) (LBinOp (num 1) AddOp (num 2))
          (LLetE (tmp 2) (LVarVal (t 0)) rest))
        (LIf (LVarVal (num 1))
          (LLetE (tmp 1) (LVarVal (num 2)) join₂)
          (LLetE (tmp 1) (LVarVal (num 3)) join₂))) (CSuccess (t 3)) := by cbv

example : pass_fn (fndef_to_static_fndef test_fn_1) =
    CSuccess ⟨[Ident.ofString "x"], [], [], code (LEnd (LVarVal (t 3)))⟩ := by cbv

#print axioms DimSum.Examples.tmp_var_inj
#print axioms cr2a_linearize.pass_state_mono
#print axioms cr2a_linearize.pass_correct
#print axioms cr2a_linearize.pass_fn_args
#print axioms cr2a_linearize.pass_fn_statics
#print axioms cr2a_linearize.pass_fn_vars
#print axioms cr2a_linearize.pass_fn_correct

end DimSumTest.Compiler.Linearize
