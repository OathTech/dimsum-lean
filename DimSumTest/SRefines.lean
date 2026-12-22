module

public import DimSum.SRefines

@[expose] public section

namespace DimSumTest.SRefines

open DimSum

def stop : Module Empty := ⟨⟨fun (_ : Unit) _ _ => False⟩,()⟩
def emptyChoice : Module Empty :=
  ⟨⟨fun (_ : Unit) k Q => k = none ∧ Q = fun _ => False⟩,()⟩

theorem justNil : () ~{emptyChoice.m_trans, (· = [])}~>ₛ (fun _ => True) := by
  refine STraceStep (κ := none) (Q := fun _ => False) ⟨rfl,rfl⟩ ?_ ⟨rfl,rfl⟩
  intro _ h
  cases h

example : ¬srefines emptyChoice stop := by
  intro h
  cases h.sref_subset _ justNil with
  | STraceEnd _ he => cases he.2
  | STraceStep hs _ _ => cases hs

example : ssafe stop (fun K => K [Nb]) := by
  intro K h
  cases h with
  | STraceEnd _ he => exact he.2
  | STraceStep hs _ _ => cases hs

example : (Nb : Event Empty) ≠ Ub := by intro h; cases h

#print axioms DimSum.shas_trace_mono
#print axioms DimSum.srefines_preserves_safe
#print axioms DimSum.srefines_preorder

end DimSumTest.SRefines
