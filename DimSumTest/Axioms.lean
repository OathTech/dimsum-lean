module

import DimSum.Axioms

example {A : Type _} {B : A → Type _} {a : A} (x y z : B a)
    (h₁ : Sigma.mk (β := B) a x = ⟨a,y⟩)
    (h₂ : Sigma.mk (β := B) a y = ⟨a,z⟩) : x = z := by
  exact (DimSum.UIPM.mk_eq.mp h₁).trans (DimSum.UIPM.mk_eq.mp h₂)

example (h : (⟨Nat,0⟩ : (Σ S : Type, S)) = ⟨Bool,false⟩) : Nat = Bool := by
  exact congrArg Sigma.fst h

section
open DimSum

example (x : Nat) (P : x = x → Prop) (h : P rfl) : ∀ p, P p :=
  Streicher_K _ x P h

example (x y : Nat) (h k : x = y) : h = k := UIP _ x y h k

-- Agreement of values alone cannot identify indices of a constant family.
example (h : UIPM.EqDep Nat (fun _ => Unit) 0 () 1 ()) : False := by
  have he : 0 = (1 : Nat) := UIPM.EqDep.rec (motive := fun j _ _ => 0 = j) rfl h
  cases he

end

#print axioms DimSum.Ax.eq_rect_eq
#print axioms DimSum.UIPM.eq_rect_eq
#print axioms DimSum.UIPM.eq_rec_eq
#print axioms DimSum.UIPM.eq_dep_eq
#print axioms DimSum.UIPM.UIP
#print axioms DimSum.UIPM.UIP_refl
#print axioms DimSum.UIPM.Streicher_K
#print axioms DimSum.UIPM.inj_pair2
#print axioms DimSum.AxChoice
#print axioms DimSum.AxClassic
#print axioms DimSum.AxProofIrrelevance
#print axioms DimSum.AxFunctionalExtensionality
#print axioms DimSum.AxChoice1
#print axioms DimSum.AxChoice2
