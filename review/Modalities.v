From dimsum.core.iris Require Import weak_embed ord_later.

Section embed.
Context {SI : sidx} {A B : bi} (W : BiWeakEmbed A B).

Example preserve : MakeWeakEmbed W emp emp.
Proof. typeclasses eauto. Qed.
Example wrap_emp : MakeWeakEmbed W emp (⌈emp @ W⌉).
Proof. typeclasses eauto. Qed.

Definition backwards (P : A) : { R : A & MakeWeakEmbed W R (⌈P @ W⌉) }.
Proof.
  Fail assert (bad : exists R : A, MakeWeakEmbed W R emp) by (eexists; typeclasses eauto).
  eexists. typeclasses eauto.
Defined.
Example original (P : A) : projT1 (backwards P) = P := eq_refl.

Context (P : A) (Q : B) (h : ⌈P @ W⌉ ⊣⊢ Q).
Local Instance eqv : KnownMakeWeakEmbed W P Q := h.
Example either : MakeWeakEmbed W P Q /\ MakeWeakEmbed W P (⌈P @ W⌉).
Proof. split; typeclasses eauto. Qed.
End embed.

Section later.
Context `{!ord_laterGS Σ} (P : iProp Σ).

Example spend : MaybeIntoOrdLater (▷ₒ P) P.
Proof. typeclasses eauto. Qed.
Example keep : MaybeIntoOrdLater (▷ₒ P) (▷ₒ P).
Proof. typeclasses eauto. Qed.
Definition preferred : { Q : iProp Σ & MaybeIntoOrdLater (▷ₒ P) Q }.
Proof. eexists. typeclasses eauto. Defined.
Example spend_first : projT1 preferred = P := eq_refl.
End later.
