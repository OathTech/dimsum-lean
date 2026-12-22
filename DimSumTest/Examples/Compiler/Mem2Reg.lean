module

import DimSum.Examples.Compiler.Mem2Reg

namespace DimSumTest.Compiler.Mem2Reg
open DimSum DimSum.Examples

open cr2a_mem2reg
attribute [local instance] default_rec_label_params
local notation "idn" => Ident.ofString

private def l (x : String) := VVar (idn x)
private def n (z : Int) := VVal (StaticValNum z)
private def b (x : String) (v : VarVal) := LLetE (idn x) (LVarVal v)
private def finish (x : String) := LEnd (LVarVal (l x))

-- Computations at 141–236, all aborted in the reference.
example : test_opt_fn test_fn_1 = CSuccess
    ⟨[idn "y"], [(idn "static", 42)], [],
      b "x" (n 0) (b "$0$" (n 1) (b "x" (n 1)
        (b "_" (l "$0$") (b "$1$" (l "x") (finish "$1$")))))⟩ := by cbv

example : test_opt_fn test_fn_2 = CSuccess
    ⟨[idn "y"], [(idn "static", 42)], [(idn "z", 4)],
      b "x" (n 0) (b "$0$" (n 1) (b "x" (n 1) (b "_" (l "$0$")
        (LLetE (idn "$1$") (LStore (l "z") (n 1)) (b "_" (l "$1$")
          (b "$2$" (l "x") (LLetE (idn "$3$") (LBinOp (l "$2$") AddOp (l "z"))
            (finish "$3$"))))))))⟩ := by cbv

example : test_opt_fn test_fn_3 = CSuccess
    ⟨[idn "y"], [(idn "static", 42)], [],
      b "x" (n 0) (LLetE (idn "$0$") (LBinOp (l "y") OffsetOp (n 2))
        (b "$1$" (l "x") (LLetE (idn "$2$")
          (LCall (VVal (StaticValFn (idn "f"))) [l "$1$", n 1])
          (LLetE (idn "$3$") (LBinOp (l "$0$") AddOp (l "$2$")) (finish "$3$")))))⟩ := by cbv

example : test_opt_fn test_fn_4 = CSuccess
    ⟨[idn "x"], [(idn "static", 42)], [],
      b "y" (n 0) (b "$0$" (l "x") (b "y" (l "x") (b "_" (l "$0$")
        (b "$1$" (l "y") (b "$2$" (l "y") (LLetE (idn "$3$")
          (LBinOp (l "$1$") AddOp (l "$2$")) (finish "$3$")))))))⟩ := by cbv

-- Extra checks for both error constructors and the fallback.
example : (crun () (lexpr_op_pass (idn "x") (LCall (l "f") [l "x"]))).c_result =
    CError UsedAsLoc := by cbv

private def moved := LLetE (idn "v") (LStore (l "x") (l "v")) (finish "v")

example : (crun () (pass (idn "x") moved)).c_result = CError NotSupported := by cbv
example : pass_single_var (idn "x") moved [(idn "x", 1)] = (moved, [(idn "x", 1)]) := by cbv

#print axioms cr2a_mem2reg.is_var_dec
#print axioms cr2a_mem2reg.pass_fn_args
#print axioms cr2a_mem2reg.pass_fn_statics

-- A real function can promote x while the address of z escapes.
private def mixed : LFnDef :=
  ⟨[idn "arg"], [(idn "s", 1)], [(idn "x", 1), (idn "z", 2)],
    LLetE (idn "t") (LStore (l "x") (l "arg"))
      (LLetE (idn "u") (LLoad (l "x")) (LIf (LVarVal (l "u")) (finish "z") (finish "u")))⟩

example : (pass_fn mixed).lfd_vars = [(idn "z", 2)] := by cbv

open Iris.Std Iris.Std.PartialMap

example (f : Ident) : trefines (linear_rec_mod.{1} (<[f := pass_fn mixed]>∅))
    (rec_heap_bij_N 2 (fd_init_heap f mixed.lfd_static_vars) (linear_rec_mod (<[f := mixed]>∅))) :=
  pass_fn_correct f mixed (by decide)

#print axioms cr2a_mem2reg.lexpr_tsim_var_val
#print axioms cr2a_mem2reg.lexpr_tsim_var_val_call
#print axioms cr2a_mem2reg.pass_lexpr_op_correct
#print axioms cr2a_mem2reg.LLetM_sim
#print axioms cr2a_mem2reg.pass_correct
#print axioms cr2a_mem2reg.heap_bij_alloc_elim
#print axioms cr2a_mem2reg.heap_bij_free_elim
#print axioms cr2a_mem2reg.pass_correct_refines
#print axioms cr2a_mem2reg.pass_single_var_correct
#print axioms cr2a_mem2reg.pass_body_correct
#print axioms cr2a_mem2reg.NoDup_pass_fn
#print axioms cr2a_mem2reg.pass_fn_correct

end DimSumTest.Compiler.Mem2Reg
