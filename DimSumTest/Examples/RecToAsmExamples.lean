module

import DimSum.Examples.RecToAsmExamples

namespace DimSumTest.RecToAsmExamples
open DimSum DimSum.Examples Iris.Std Iris.Std.PartialMap
attribute [local instance] default_rec_label_params

example :
    trefines (asm_mod.{1} full_asm_add)
      (rec_to_asm (LawfulSet.ofList [100,101,200,201,202,203,204,205])
        (<[Ident.ofString "add_client" := 200]>(<[Ident.ofString "add" := 100]>∅))
        ∅ ∅ (rec_mod full_rec_add_prog)) :=
  full_add_stack

#print axioms DimSum.Examples.asm_add_refines_rec_add
#print axioms DimSum.Examples.asm_add_client_refines_rec_add_client
#print axioms DimSum.Examples.full_add_stack

end DimSumTest.RecToAsmExamples
