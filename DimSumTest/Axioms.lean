module

import DimSum.Axioms

open scoped DimSum

example {A : Type _} {B : A → Type _} {a : A} (x y z : B a)
    (h₁ : Sigma.mk (β := B) a x = ⟨a,y⟩)
    (h₂ : Sigma.mk (β := B) a y = ⟨a,z⟩) : x = z := by
  simplify_K
  rfl

example (h : (⟨Nat,0⟩ : (Σ S : Type, S)) = ⟨Bool,false⟩) : Nat = Bool := by
  simplify_K
  exact congrArg Sigma.fst h

#print axioms DimSum.Ax.eq_rect_eq
#print axioms DimSum.UIPM.inj_pair2
#print axioms DimSum.AxChoice
#print axioms DimSum.AxClassic
#print axioms DimSum.AxProofIrrelevance
#print axioms DimSum.AxFunctionalExtensionality
#print axioms DimSum.AxChoice1
#print axioms DimSum.AxChoice2
