module

public import DimSum.ProductSRefines

@[expose] public section

namespace DimSumTest.ProductSRefines

open DimSum DimSum.product_example DimSum.failed_product_proof_attempts

-- Exercise only the completed positive theorem with the set suggested at lines 213–214.
def both (xs : List (Event Nat)) : Prop :=
  xs = [] ∨ xs = [Vis 1] ∨ xs = [Vis 1,Vis 3] ∨ xs = [Vis 1,Vis 3,Nb] ∨
  xs = [Vis 2] ∨ xs = [Vis 2,Vis 4] ∨ xs = [Vis 2,Vis 4,Nb]

theorem filteredPair : prod_mod.m_init ~{prod_mod.m_trans, both}~>ₛ (fun _ => True) := by
  apply prod_mod1_srefines_prod_mod.sref_subset
  refine STraceStep PM1S0 ?_ ⟨.inl rfl,.inl rfl⟩
  rintro _ (rfl | rfl)
  · refine STraceStep PM1S1 ?_ (by simp [both])
    rintro _ rfl
    refine STraceStep PM1S2 ?_ (by simp [both])
    rintro _ rfl
    exact STraceEnd trivial (by simp [both])
  · refine STraceStep PM1S4 ?_ (by simp [both])
    rintro _ rfl
    refine STraceStep PM1S5 ?_ (by simp [both])
    rintro _ rfl
    exact STraceEnd trivial (by simp [both])

example : ¬mod_product_rel1 prod_modB_trans [Vis 1] 0 [] := by
  intro h
  cases h

example (P : List (Event (Option Nat × Option Bool)) → Prop) :
    ¬mod_product_rel2 P (fun _ => True) (fun _ => True) := by
  intro h
  cases h

#print axioms DimSum.product_example.prod_mod1_srefines_prod_mod
#print axioms filteredPair

end DimSumTest.ProductSRefines
