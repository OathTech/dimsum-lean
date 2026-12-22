From dimsum.core Require Import base.
From iris.proofmode Require Import proofmode.

Section pure.
Context (P Q : Prop) (h : P → Q) (p : P).
Example fallback : Q ∧ (True → Q).
Proof. split_tac ltac:(apply h). Qed.

Example late (n : nat) (f : nat → Prop) (H : f n) : ∃ m, f m ∧ m = n.
Proof. split_tac ltac:(fail). Qed.

Example pick (f : nat → Prop) (H : f 4) : ∃ m, f m ∧ True.
Proof. split_tac ltac:(exact H). Qed.
Example opaque_or (R : Prop) : Q ∨ R.
Proof. Fail solve [split_tac ltac:(left; apply h)]. left. exact (h p). Qed.
End pure.

Section spatial.
Context {SI : sidx} {PROP : bi} `{!BiAffine PROP} (P Q : PROP).

Example apply_spatial (n : nat) (h : P ⊢ Q) : P ⊢ ∃ m : nat, ⌜n = m⌝ ∗ Q.
Proof. iIntros "hp". iSplit_tac ltac:(iApply h; iAssumption). Qed.
Example partition : P ∗ Q ⊢ Q ∗ P.
Proof. iIntros "h". Fail iSplit_step ltac:(iDestruct "h" as "[hp hq]"; iFrame).
  iDestruct "h" as "[hp hq]". iFrame. Qed.
End spatial.
