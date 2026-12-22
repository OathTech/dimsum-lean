module

import DimSum.RefinementExamples

namespace DimSumTest.RefinementExamples

open DimSum

-- The missing reverse inclusion in the aborted lines 303–319 would
-- force a terminal marker immediately after event 1.
example : ¬srefines mod2 mod1 := by
  rintro ⟨hr⟩
  let K := fun xs : List (Event Nat) => xs ≠ [Nb] ∧ xs ≠ [Vis 1,Nb]
  have h := (mod2_straces K).mpr (.inr (.inr (by simp [K])))
  rcases (mod1_straces K).mp (hr K h) with ⟨_,hn⟩ | ⟨_,_,hn⟩
  · exact hn.1 rfl
  · exact hn.2 rfl

example : ¬srefines (mod_ub Empty) (mod_nb Empty) := by
  rintro ⟨hr⟩
  have h := (modub_straces Empty (· = [])).mpr rfl
  have hn := ((modnb_straces Empty _).mp (hr _ h)).2
  cases hn

example : srefines mod_ang_comm2 mod_ang_comm1 ∧ ¬trefines mod_ang_comm2 mod_ang_comm1 :=
  ⟨mod_ang_comm_sequiv.2,mod_ang_comm_not_trefines⟩

#print axioms DimSum.mod1_ttraces
#print axioms DimSum.mod1_trefines_mod2
#print axioms DimSum.mod12_ang_not_srefines_mod3'
#print axioms DimSum.mod12_ang_lrefines_mod3'
#print axioms DimSum.mod_ang_comm_sequiv
#print axioms DimSum.mod_ang_comm_not_trefines

end DimSumTest.RefinementExamples
