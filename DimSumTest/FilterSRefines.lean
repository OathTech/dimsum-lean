module

public import DimSum.FilterSRefines

@[expose] public section

namespace DimSumTest.FilterSRefines
open DimSum DimSum.filter_example

theorem nondeterministic :
    srefines mod_ang_comm2 mod_ang_comm1 ∧
    ¬srefines (filter_mod mod_ang_comm2 test_filter) (filter_mod mod_ang_comm1 test_filter) :=
  ⟨mod_ang_comm_sequiv.2,mod_ang_comm2_filter_not_refines_mod_ang_comm1_filter⟩

def erase (_ : Nat) (k : Option Bool) : Prop := k = none

example : filter_trace_rel erase [Vis 1,Nb] [Nb] :=
  FTRStep 1 none _ _ rfl FTREnd

example : filter_trace_rel erase [Ub] [Vis true,Vis false] := FTRUb _

example : srefines (filter_mod mod_ang_comm2 erase) (filter_mod mod_ang_comm1 erase) :=
  mod_filter_srefines _ _ _ (fun _ _ _ h g => h.trans g.symm) mod_ang_comm_sequiv.2

#print axioms DimSum.filter_example.mod_ang_comm1_filter_traces
#print axioms DimSum.filter_example.mod_ang_comm2_filter_traces
#print axioms nondeterministic
#print axioms DimSum.mod_filter_to_mod
#print axioms DimSum.mod_to_mod_filter
#print axioms DimSum.mod_filter_srefines

end DimSumTest.FilterSRefines
