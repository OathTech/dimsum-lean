module

public import DimSum.SpecMod

@[expose] public section

namespace DimSumTest.SpecMod
open DimSum
open DimSum.spec_test (test_spec)

/-- Additional Lean proof for the goal aborted at spec_mod.v 580. -/
theorem test_spec_self : trefines (spec_mod test_spec 0) (spec_mod test_spec 0) := by
  apply tsim_implies_trefines
  intro n
  change (test_spec,0) ⪯{spec_trans Nat Nat,spec_trans Nat Nat,n,false} (test_spec,0)
  unfold test_spec
  tstep_i; apply spec_rel_tsim_l
  tstep_i; apply spec_rel_tsim_l
  tstep_i; apply spec_rel_tsim_l
  tstep_i; apply spec_rel_tsim_l
  tstep_i; apply spec_rel_tsim_l
  tstep_s; apply spec_rel_tsim_r
  tstep_s; apply spec_rel_tsim_r
  tstep_s; apply spec_rel_tsim_r
  tstep_s; apply spec_rel_tsim_r
  tstep_s
  refine ⟨rfl,?_⟩
  apply spec_rel_tsim_r
  tstep_s; apply spec_rel_tsim_r
  tstep_i

theorem no_silent_transition : ¬ ∃ Q, spec_step Nat Nat (STau TNb,0) none Q := by
  rintro ⟨Q,h⟩
  have hs := spec_step_mono _ (TNb,0) _ _ h (stau_equiv _) rfl
  obtain ⟨_,x,_⟩ := spec_step_inv_Exist hs
  nomatch x

example (o : Option Nat) (s : Unit) (k : Nat → spec Nat Unit void) :
    SpecTStepS (Spec.bind (TAssumeOpt o) k) s none (fun G => ∀ x, o = some x → G (k x) s) :=
  inferInstance

example (P : Prop) (s : Unit) (k : Unit → spec Nat Unit void) :
    SpecTStepI (Spec.bind (TAssert P) k) s
      (fun G => P → G true none (fun G' => G' (k ()) s)) := inferInstance

#print axioms spec_step_mono
#print axioms steps_impl_spec_equiv_mono
#print axioms steps_spec_spec_equiv_mono
#print axioms tnhas_trace_spec_equiv_mono
#print axioms thas_trace_spec_equiv_mono
#print axioms tsim_spec_l_proper
#print axioms tsim_spec_r_proper
#print axioms spec_tstep_s
#print axioms spec_tstep_i
#print axioms spec_step_All_i
#print axioms spec_step_Exist_s
#print axioms test_spec_self
#print axioms no_silent_transition

end DimSumTest.SpecMod
