module

import DimSum.Iris.WeakEmbed
import DimSum.Iris.OrdLater

open DimSum DimSum.IrisAdapter Iris Iris.BI Iris.ProofMode
local stepindex Nat

section
variable {A : Type _} {B : Type _} [BI A] [BI B] (W : BiWeakEmbed A B)

example : MakeWeakEmbed W emp emp := inferInstance
example (P : A) (Q : B) (h : ⌈P @ᵂ W⌉ ⊣⊢ Q) :
    MakeWeakEmbed W P Q ∧ MakeWeakEmbed W P ⌈P @ᵂ W⌉ := by
  haveI : KnownMakeWeakEmbed W P Q := { make_weak_embed := h }
  exact ⟨inferInstance,make_weak_embed_default W P⟩
end

section
universe s
variable {GF : BundledGFunctors.{s+1,s+1,s+1}} [OrdLaterGS GF]
local bi (IProp GF)

example (P : IProp GF) : MaybeIntoOrdLater iprop(▷ₒ P) P := inferInstance
example (P : IProp GF) : MaybeIntoOrdLater iprop(▷ₒ P) iprop(▷ₒ P) :=
  maybe_into_ord_later_default _
end
