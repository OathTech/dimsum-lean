module

import DimSum.Examples.Compiler.LinearRec

namespace DimSumTest.Compiler.LinearRec
open DimSum DimSum.Examples Iris.Std

variable [RecLabelParams]

example (fns : GMap Ident LFnDef) :
    linear_rec_mod.{1} fns = rec_mod (PartialMap.map lfndef_to_fndef fns) := rfl

example (vs : GMap Ident RecVal) (f : VarVal) (args : List VarVal) (vf : RecVal)
    (vs' : List RecVal) (hf : lookup_var_val vs f = some vf)
    (hargs : List.Forall₂ (fun x y => lookup_var_val vs x = some y) args vs') :
    subst_map vs (lexpr_to_expr (LEnd (LCall f args))) = Call (Val vf) (vs'.map Val) := by
  rw [lexpr_to_expr, lexpr_op_to_expr, subst_map, lookup_var_val_to_expr _ _ _ hf,
    subst_map_mapArgs, lookup_var_val_to_expr_fmap _ _ _ hargs]

#print axioms DimSum.Examples.lookup_var_val_to_expr_fmap
#print axioms DimSum.Examples.lookup_var_val_mono
#print axioms DimSum.Examples.lexpr_is_static
#print axioms DimSum.Examples.lfndef_to_fndef

end DimSumTest.Compiler.LinearRec
