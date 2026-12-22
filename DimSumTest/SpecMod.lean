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
  tstep_i; clear_spec
  tstep_i; clear_spec
  tstep_i; clear_spec
  tstep_i; clear_spec
  tstep_i; clear_spec
  tstep_s; clear_spec
  tstep_s; clear_spec
  tstep_s; clear_spec
  tstep_s; clear_spec
  tstep_s; clear_spec
  refine ⟨rfl,?_⟩
  clear_spec
  tstep_s; clear_spec
  tstep_i

example (x y z : spec Nat Nat Nat) (h : x ≈ y) (k : y ≈ z) :
    x ≈ z ∧ y ≈ z := by
  constructor
  clear_spec
  have _ : SpecEq x z := inferInstance
  exact k
  exact k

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

section
variable (k : Unit → spec Nat Unit void) (e : Nat)
local notation "prog" => Spec.bind (TVis e) k

example : SpecTStepS (STau prog) () none (fun G => G prog ()) := inferInstance
example : SpecTStepS (STau prog) () (some e) (fun G => G (k ()) ()) := inferInstance
example : SpecTStepI (STau prog) () (fun G => G false none (fun Q => Q prog ())) := inferInstance
example : SpecTStepI (STau prog) () (fun G => G true (some e) (fun Q => Q (k ()) ())) := inferInstance

-- Supply either output, or ask for the preferred step with neither one.
example : SpecTStepS (STau prog) () none (fun G => G prog ()) := by
  have byEvent := (inferInstance : SpecTStepS (STau prog) () none _)
  fail_if_success have : SpecTStepS (STau prog) () (some e) (fun G => G prog ()) := inferInstance
  exact byEvent

example : SpecTStepS (STau prog) () none (fun G => G prog ()) := by
  have byPost := (inferInstance : SpecTStepS (STau prog) () _ (fun G => G prog ()))
  exact byPost

example : SpecTStepS (STau prog) () (some e) (fun G => G (k ()) ()) := by
  have automatic := (inferInstance : SpecTStepS (STau prog) () _ _)
  exact automatic

example : SpecTStepI (STau prog) () (fun G => G true (some e) (fun Q => Q (k ()) ())) := by
  have automatic := (inferInstance : SpecTStepI (STau prog) () _)
  exact automatic

example (t : spec Nat Unit void) : SpecEq (STau t) (STau t) ∧ SpecEq (STau t) t := by
  letI : SpecEq (STau t) t := ⟨stau_equiv _⟩
  exact ⟨inferInstance,inferInstance⟩

example (t : spec Nat Unit void) :
    SpecTStep true (STau t) (STau t) ∧ SpecTStep true (STau t) t := by
  letI : SpecTStep true (STau t) (STau t) := ⟨spec_equiv_equiv.refl _⟩
  exact ⟨inferInstance,inferInstance⟩
end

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
