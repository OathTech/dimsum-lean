module

import DimSum.LRefines
import DimSumTest.TRefines

namespace DimSumTest.LRefines

open DimSum DimSumTest.TRefines

example : false ~{two, [7]}~>ₗ - := by
  refine LTraceStep (xs := [7]) delay ?_ rfl
  rintro _ rfl
  refine LTraceStep (xs := []) emit ?_ rfl
  rintro _ rfl
  exact LTraceEnd trivial

example : lrefines stop run := by
  constructor
  intro xs h
  cases h with
  | LTraceEnd => exact LTraceEnd trivial
  | LTraceStep hs => exact False.elim hs

#print axioms DimSum.lhas_trace_cons_iff
#print axioms DimSum.lrefines_preorder

end DimSumTest.LRefines
