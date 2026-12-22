module

import DimSum.Iris.WeakEmbed
import DimSum.Iris.OrdLater

open DimSum DimSum.IrisAdapter Iris Iris.BI Iris.ProofMode
local stepindex Nat

section
variable {A : Type _} {B : Type _} [BI A] [BI B] (W : BiWeakEmbed A B)

example : MakeWeakEmbed W emp emp := inferInstance
example : MakeWeakEmbed W emp ⌈emp @ᵂ W⌉ := inferInstance

example (P : A) : MakeWeakEmbed W P ⌈P @ᵂ W⌉ := by
  fail_if_success have _bad := (inferInstance : MakeWeakEmbed W _ emp)
  have h := (inferInstance : MakeWeakEmbed W _ ⌈P @ᵂ W⌉)
  exact h

example (P : A) (Q : B) (h : ⌈P @ᵂ W⌉ ⊣⊢ Q) :
    MakeWeakEmbed W P Q ∧ MakeWeakEmbed W P ⌈P @ᵂ W⌉ := by
  haveI : KnownMakeWeakEmbed W P Q := { make_weak_embed := h }
  exact ⟨inferInstance,inferInstance⟩
end

section
universe s
variable {GF : BundledGFunctors.{s+1,s+1,s+1}} [OrdLaterGS GF]
local bi (IProp GF)

example (P : IProp GF) : MaybeIntoOrdLater iprop(▷ₒ P) P := inferInstance
example (P : IProp GF) : MaybeIntoOrdLater iprop(▷ₒ P) iprop(▷ₒ P) := inferInstance
example (P : IProp GF) : MaybeIntoOrdLater iprop(▷ₒ P) P := by
  have h := (inferInstance : MaybeIntoOrdLater iprop(▷ₒ P) _)
  exact h
end
