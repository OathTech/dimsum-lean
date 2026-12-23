module

import DimSum.Iris.WeakEmbed

namespace DimSumTest.WeakEmbed

open DimSum Iris Iris.BI Iris.ProofMode
local stepindex Nat

section laws
variable {A : Type _} {B : Type _} [BI A] [BI B] (W : BiWeakEmbed A B)

example : MakeWeakEmbed W emp emp := inferInstance
example (P : A) (Q : B) (h : ⌈P @ᵂ W⌉ ⊣⊢ Q) :
    MakeWeakEmbed W P Q ∧ MakeWeakEmbed W P ⌈P @ᵂ W⌉ := by
  haveI : KnownMakeWeakEmbed W P Q := { make_weak_embed := h }
  exact ⟨inferInstance,make_weak_embed_default W P⟩

example (P : A) [Persistent P] : Persistent ⌈P @ᵂ W⌉ := inferInstance

example (P Q : A) : ⌈P ∗ Q @ᵂ W⌉ ⊢ ⌈Q ∗ P @ᵂ W⌉ := by
  iintro ⟨hp,hq⟩
  iframe hp
  iframe hq

example (P : Type 2 → A) : ⌈∃ x, P x @ᵂ W⌉ ⊢ ∃ x, ⌈P x @ᵂ W⌉ := by
  iintro ⟨%x,h⟩
  iexists x
  iexact h

example (P Q : A) : ⌈P -∗ Q @ᵂ W⌉ ∗ ⌈P @ᵂ W⌉ ⊢ ⌈Q @ᵂ W⌉ := by
  iintro ⟨h,hp⟩
  iapply h $$ hp

example (P : A) (φ : Prop) : ⌈⌜φ⌝ ∗ P @ᵂ W⌉ ⊢ ⌜φ⌝ ∗ ⌈P @ᵂ W⌉ := by
  iintro ⟨h,hp⟩
  icases h with %h
  iframe
  ipureintro
  exact h

example (P Q : A) (h : P ⊢ Q) : ⌈P @ᵂ W⌉ ⊢ ⌈Q @ᵂ W⌉ := by
  iintro hp
  iapply h $$ hp

example (P : A) (Q : B) [BIUpdate A] [BIUpdate B] [BiWeakEmbedBUpd W] :
    ⌈|==> P @ᵂ W⌉ ∗ (|==>⌈W⌉ Q) ⊢ |==>⌈W⌉ ⌈P @ᵂ W⌉ ∗ Q := by
  iintro ⟨hp,hq⟩
  imod hp
  imod hq
  imodintro
  iframe

example [BIUpdate B] (P : B) :
    ⌈{W}⌉ ∗ P ⊢ ⌈{W}⌉ ∗ |==>⌈W⌉ P := by
  iintro ⟨htok,hp⟩
  iframe htok
  imodintro
  iexact hp

example (P : A) : ⌈P @ᵂ weak_embed_id⌉ = P := rfl

example {C : Type _} [BI C] (V : BiWeakEmbed B C) :
    ⌈{weak_embed_embed W V}⌉ = iprop(⌈⌈{W}⌉ @ᵂ V⌉ ∗ ⌈{V}⌉) := rfl

end laws

example {A B : Type u} [BI A] [BI B] [BIAffine A] [BIAffine B]
    (W : BiWeakEmbed A B) (P Q : A) [Persistent P] :
    ⌈P @ᵂ W⌉ ∗ ⌈Q @ᵂ W⌉ ⊢ ⌈Q ∗ P @ᵂ W⌉ := by
  iintro ⟨#hp,hq⟩
  imodintro
  iframe hq
  iexact hp

example {A : Type} {B : Type 1} [BI A] [BI B] (W : BiWeakEmbed A B) (P Q : A) :
    ⌈P @ᵂ W⌉ ∗ ⌈Q @ᵂ W⌉ ⊢ ⌈P ∗ Q @ᵂ W⌉ := by
  iintro ⟨hp,hq⟩
  fail_if_success imodintro
  imodintro @ᵂ
  isplitl [hp]
  · iexact hp
  · iexact hq

example {A : Type 2} {B : Type} [BI A] [BIAffine A] [BI B] [BIAffine B] (W : BiWeakEmbed A B)
    (P Q : A) [Persistent P] :
    ⌈P @ᵂ W⌉ ∗ ⌈Q @ᵂ W⌉ ⊢ ⌈Q ∗ P @ᵂ W⌉ := by
  iintro ⟨#hp,hq⟩
  imodintro @ᵂ
  iframe hq
  iexact hp

example {A : Type u} {B : Type v} [BI A] [BI B] (W : BiWeakEmbed A B) :
    ⊢ ⌈emp @ᵂ W⌉ := by
  imodintro @ᵂ
  itrivial

example {A : Type} {B : Type 1} [BI A] [BI B] (W : BiWeakEmbed A B) (Q : B) :
    Q ⊢ ⌈True @ᵂ W⌉ := by
  iintro h
  fail_if_success imodintro @ᵂ
  rw [(weak_embed_pure W True).to_eq]
  itrivial

example {B : Type 1} [BI B] (Q : B) : Q ⊢ Q := by
  iintro h
  fail_if_success imodintro @ᵂ
  iexact h

-- Leave a witness open with iexists. A known embedding can still carry it.
section
variable {A : Type} {B : Type 1} [BI A] [BI B] (W : BiWeakEmbed A B) (P : A)

example : ⌈P @ᵂ W⌉ ⊢ ∃ Q : B, Q := by
  iintro hp
  iexists _
  fail_if_success imodintro @ᵂ
  iexact hp

example : ⌈P @ᵂ W⌉ ⊢ ∃ V : BiWeakEmbed A B, ⌈P @ᵂ V⌉ := by
  iintro hp
  iexists _
  fail_if_success imodintro @ᵂ
  iexact hp

example : ⌈P @ᵂ W⌉ ⊢ ∃ Q : A, ⌈Q @ᵂ W⌉ := by
  iintro hp
  iexists _
  imodintro @ᵂ
  iexact hp

-- With an empty context, the rewrite explicitly supplies the missing embedding.
example : ⊢ ∃ V : BiWeakEmbed A B, ⌈emp @ᵂ V⌉ ∗ ⌜V = W⌝ := by
  iexists _
  isplitl
  · fail_if_success imodintro @ᵂ
    rw [(weak_embed_emp W).to_eq]
    itrivial
  · ipureintro
    rfl

example : ⊢ ∃ V : BiWeakEmbed A B, ⌈P @ᵂ V⌉ -∗ ⌈P @ᵂ W⌉ := by
  iexists _
  iintro hp
  fail_if_success imodintro @ᵂ
  iexact hp

example : ⊢ ∃ Q : B, Q -∗ ⌈P @ᵂ W⌉ := by
  iexists _
  iintro hp
  fail_if_success imodintro @ᵂ
  iexact hp

example : ⊢ ∃ Q : A, ⌈Q @ᵂ W⌉ -∗ ⌈P @ᵂ W⌉ := by
  iexists _
  iintro hp
  imodintro @ᵂ
  iexact hp

end

#print axioms DimSum.weak_embed_exist
#print axioms DimSum.weak_embed_sep_homomorphism
#print axioms DimSum.weak_embed_big_sepMS
#print axioms DimSum.modality_weak_embed
#print axioms DimSum.elim_modal_weak_embed_bupd_bupd
#print axioms DimSum.big_sepL_impl_weak_bupd_frame
#print axioms DimSum.big_sepM_impl_weak_bupd_frame
#print axioms DimSum.weak_embed_id_bupd
#print axioms DimSum.weak_embed_embed_mixin

end DimSumTest.WeakEmbed
