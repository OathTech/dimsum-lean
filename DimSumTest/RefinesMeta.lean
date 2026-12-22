module

import DimSum.RefinesMeta
import DimSum.RefinementExamples

namespace DimSumTest.RefinesMeta

open DimSum

example : lrefines mod12_ang mod3' ∧ ¬trefines mod12_ang mod3' :=
  ⟨mod12_ang_lrefines_mod3',fun h => mod12_ang_not_srefines_mod3' (trefines_srefines _ _ h)⟩

example (m₁ m₂ : DemModule.{1} Nat) :
    dem_refines m₁ m₂ ↔ srefines (EV := Nat) m₁ m₂ :=
  ⟨dem_refines_srefines _ _,srefines_dem_refines _ _⟩

example (m₁ m₂ : Module.{1,1} Type) (h : trefines m₁ m₂) :
    srefines m₁ m₂ ∧ lrefines m₁ m₂ :=
  ⟨trefines_srefines _ _ h,trefines_lrefines _ _ h⟩

#print axioms DimSum.shas_trace_thas_trace
#print axioms DimSum.trefines_srefines
#print axioms DimSum.srefines_not_trefines
#print axioms DimSum.dem_refines_srefines
#print axioms DimSum.srefines_dem_refines
#print axioms DimSum.srefines_lrefines
#print axioms DimSum.lrefines_not_srefines
#print axioms DimSum.lhas_trace_thas_trace
#print axioms DimSum.trefines_lrefines
#print axioms DimSum.lrefines_not_trefines

end DimSumTest.RefinesMeta
