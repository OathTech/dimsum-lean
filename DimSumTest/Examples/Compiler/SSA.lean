module

import DimSum.Examples.Compiler.SSA

namespace DimSumTest.Compiler.SSA
open DimSum DimSum.Examples Iris.Std Iris.Std.PartialMap

open cr2a_ssa
attribute [local instance] default_rec_label_params
local notation "idn" => Ident.ofString

-- Both partial applications inherit injectivity from the binary instance.
example (v : Ident) : Inj Eq Eq (ssa_var v) := inferInstance
example (n : Nat) : Inj Eq Eq (fun v => ssa_var v n) := inferInstance

-- The two source computations are separate from the proved declarations.
example : pass ∅ (expr_to_static_expr test_fn_1.fd_body) 0 =
    (4, SLetE (idn "x$0") (SLetE (idn "x$1") (SVar (idn "y")) (SVar (idn "x$1")))
      (SLetE (idn "y$2") (SVar (idn "x$0")) (SLetE (idn "x$3") (SVar (idn "x$0"))
        (SVar (idn "x$3"))))) := by cbv

example : pass_fn (fndef_to_static_fndef test_fn_1) =
    ⟨[idn "x$0"], [(idn "y$1", 1)], [(idn "y$2", 1)],
      SLetE (idn "x$3") (SLetE (idn "x$4") (SVar (idn "y$1")) (SVar (idn "x$4")))
        (SLetE (idn "y$5") (SVar (idn "x$3")) (SLetE (idn "x$6") (SVar (idn "x$3"))
          (SVar (idn "x$6"))))⟩ := by cbv

example (f : Ident) (fn : StaticFnDef) :
    trefines (rec_static_mod.{1} (<[f := pass_fn fn]>∅))
      (rec_static_mod (<[f := fn]>∅)) := pass_fn_correct f fn

#print axioms DimSum.pretty_N_inj
#print axioms DimSum.Examples.ssa_var_inj
#print axioms cr2a_ssa.pass_state
#print axioms cr2a_ssa.pass_vars
#print axioms cr2a_ssa.pass_correct
#print axioms cr2a_ssa.pass_fn_statics_eq_snd
#print axioms cr2a_ssa.pass_fn_args_NoDup
#print axioms cr2a_ssa.pass_fn_vars
#print axioms cr2a_ssa.pass_fn_correct

end DimSumTest.Compiler.SSA
