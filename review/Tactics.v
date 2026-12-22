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

Inductive emits : nat → nat → Prop := next n : emits n (S n).
Example both i j k (h : emits i j) (h' : emits j k) : k = S (S i).
Proof. inv_all emits. reflexivity. Qed.
Example only_first i j k (h : emits i j) (h' : emits j k) : emits (S i) k.
Proof. inv_all (emits i). exact h'. Qed.
Example choose (P Q : Prop) (h : Q) : P ∨ Q.
Proof. Fail econs 3. econs 2. exact h. Qed.

Example matched (P Q : nat → Prop) (p q : nat * nat)
    (h : match p with (i,j) => P i ∧ Q j end) : P p.1 ∧ q = q.
Proof.
  destruct!.
  Fail pose proof p.
  pose proof q.
  split; [assumption|reflexivity].
Qed.
Example refute (P Q R : Prop) (h : ¬P) (hr : R) : (P ∧ Q) ∨ R.
Proof. split!. Qed.

Section decisions.
Context (x y z : Z) (f : bool → Prop)
  (h : f (bool_decide (y < z)%Z)) (ht : f true) (hf : f false).
Example filtered : f (bool_decide (x < z)%Z).
Proof.
  Fail case_bool_decide (x = _).
  case_bool_decide (x < _)%Z as hx.
  - assert (x < z)%Z by exact hx. exact ht.
  - assert (¬ (x < z)%Z) by exact hx. exact hf.
Qed.
Example first_hyp : f (bool_decide (x < z)%Z).
Proof.
  case_bool_decide (_ < _)%Z as hy.
  - assert (y < z)%Z by exact hy. assert (f true) by exact h.
    case_bool_decide; assumption.
  - assert (¬ (y < z)%Z) by exact hy. assert (f false) by exact h.
    case_bool_decide; assumption.
Qed.
End decisions.

Section reorder.
Context (m : gmap nat nat) (P : gmap nat nat → Prop).
Example reorder (h : P (<[0:=4]>(<[1:=2]>(<[2:=8]>m)))) :
    P (<[2:=8]>(<[1:=2]>(<[0:=4]>m))).
Proof. sort_map_insert. exact h. Qed.

Example stable (h : P (<[0:=4]>(<[1:=2]>(<[1:=3]>m)))) :
    P (<[1:=2]>(<[0:=4]>(<[1:=3]>m))).
Proof. sort_map_insert. exact h. Qed.

Example symbolic i (h : i = 2) (h' : P (<[i:=4]>(<[1:=2]>m))) :
    P (<[i:=4]>(<[1:=2]>m)).
Proof. sort_map_insert. exact h'. Qed.
End reorder.

Example binder (R : (nat → gmap nat nat) → Prop)
    (m : gmap nat nat) (h : R (fun x => <[2:=x]>(<[0:=4]>m))) :
    R (fun x => <[2:=x]>(<[0:=4]>m)).
Proof. sort_map_insert. exact h. Qed.
