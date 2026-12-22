module

public import DimSum.DemModule

@[expose] public section

namespace DimSumTest.DemModule

open DimSum

abbrev failAfter : DemModTrans Nat :=
  ⟨Bool, fun x k y => x = false ∧ k = some 4 ∧ y = true, (· = true)⟩

theorem visible : failAfter.dem_step false (some 4) true := ⟨rfl,rfl,rfl⟩

-- Once the demonic module reaches undefined behavior the suffix is unconstrained.
example (xs : List (DemEvent Nat)) :
    false ~{failAfter, DVis 4 :: xs}~>ₘ (fun _ => False) :=
  DTraceStepSome xs _ _ _ _ _ visible (DTraceUb rfl)

example : false ~{failAfter, [DVis 4]}~>ₘ (fun _ => False) :=
  dem_has_trace_ub_app_inv [DVis 4] failAfter false (fun _ => True)
    (DTraceStepSome [DUb] _ _ _ _ _ visible (DTraceUb rfl))

example : (failAfter : ModTrans Nat).m_step false (some 4) (· = true) := MStepStep visible
example : (failAfter : ModTrans Nat).m_step true none (fun _ => False) := MStepUb rfl

example (m : DimSum.DemModule Nat) : m ⊑ m := dem_refines.refl m
example (m : DimSum.DemModule Nat) : (m : Module Nat).m_init = m.dem_init := rfl

#print axioms DimSum.dem_has_trace_inv
#print axioms DimSum.dem_has_trace_ub_app_inv
#print axioms DimSum.dem_refines_preserves_safe

end DimSumTest.DemModule
