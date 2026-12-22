module

public import DimSum.Iris.OrdLater

@[expose] public section

noncomputable section
namespace DimSumTest.OrdLater

open DimSum DimSum.IrisAdapter Iris Iris.BI Iris.ProofMode
local stepindex Nat
universe s

example : OrdLaterPreG (toBundled «ord_laterΣ».{1}) := inferInstance

example : GFunctor.{2,2,2} := by
  fail_if_success exact ⟨constOF mono_ordR.{1}⟩
  exact ⟨constantRF mono_ordR.{1}⟩

variable {GF : BundledGFunctors.{s+1,s+1,s+1}}
local bi (IProp GF)

section
variable [OrdLaterGS GF]

example (P : IProp GF) : MaybeIntoOrdLater iprop(▷ₒ P) P := inferInstance
example (P : IProp GF) : MaybeIntoOrdLater iprop(▷ₒ P) iprop(▷ₒ P) := inferInstance
example (P : IProp GF) : MaybeIntoOrdLater iprop(▷ₒ P) P := by
  have h := (inferInstance : MaybeIntoOrdLater iprop(▷ₒ P) _)
  exact h

example (P Q : IProp GF) : ▷ₒ P ∗ Q ⊢ ▷ₒ (P ∗ Q) := by
  iintro ⟨hp,hq⟩
  imodintro
  iframe

example (P Q : IProp GF) : □ ▷ₒ P ∗ Q ⊢ ▷ₒ (□ P ∗ Q) := by
  iintro ⟨#hp,hq⟩
  imodintro
  iframe hq
  imodintro
  iexact hp

example (P Q : IProp GF) : ▷ₒ P ∗ (P -∗ Q) ⊢ ▷ₒ Q := by
  iintro ⟨hp,hq⟩
  imod hp with hp
  iapply hq $$ hp

theorem spend (P : IProp GF) (n : Ordinal.{s}) :
    ▷ₒ P ∗ ord_later_auth (OrdMax (oS n)) ⊢ |==> (P ∗ ord_later_auth (OrdMax n)) := by
  iintro ⟨hp,ha⟩
  iapply ord_later_elim $$ hp ha
  iintro ha
  imod ord_later_update _ (OrdMax n) (o_le_S n) $$ ha with ha
  imodintro
  iexists OrdMax n
  iframe ha
  isplit
  · ipureintro
    exact o_le.refl (oS n)
  iintro ha hp
  imodintro
  iframe

end

theorem allocateAndSpend [OrdLaterPreG GF] (P : IProp GF) (n : Ordinal.{s}) :
    (∀ _ : OrdLaterGS GF, ord_later_ctx -∗ ▷ₒ P) ⊢ |==> P := by
  iintro hp
  imod ord_later_alloc (GF := GF) (OrdMax (oS n)) with ⟨%H,ha⟩
  ihave #hc := ord_later_ctx_alloc _ $$ ha
  ihave hp := hp $$ %H hc
  imod spend P n $$ [$hp $ha] with ⟨hp,-⟩
  imodintro
  iexact hp

#print axioms DimSum.ord_later_alloc
#print axioms DimSum.ord_later_update
#print axioms DimSum.ord_loeb
#print axioms DimSum.ord_later_elim
#print axioms DimSum.modality_ord_later_mixin
#print axioms allocateAndSpend

end DimSumTest.OrdLater
