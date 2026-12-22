module

import DimSum.Examples.Print

namespace DimSumTest.Print
open DimSum DimSum.Examples

example (z : Int) : print_args z [z,0,0,0,0,0,0,0,8] := ⟨rfl,rfl,rfl⟩

#print axioms print_asm_refines_spec

end DimSumTest.Print
