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

Section domain.
Context (m : gmap nat bool) (s t : gset nat) (i : nat).
Example hit v (h : m !! i = Some v) : bool_decide (i ∈ dom m) = true.
Proof. by simpl_map_decide. Qed.
Example miss (h : m !! i = None) : bool_decide (i ∈ dom m) = false.
Proof. by simpl_map_decide. Qed.
Example exclude v (hd : s ## dom m) (h : m !! i = Some v) : bool_decide (i ∈ s) = false.
Proof. by simpl_map_decide. Qed.
Example unknown (h : i ∉ s) (hd : s ## t) :
    bool_decide (i ∈ t) = false ∨ i ∈ t.
Proof.
  Fail solve [simpl_map_decide; done].
  case_bool_decide; auto.
Qed.
Example indirect (h : i ∈ s) (hh : i ∈ s → i ∈ t) : bool_decide (i ∈ t) = true.
Proof. Fail solve [simpl_map_decide; done]. apply bool_decide_true. exact (hh h). Qed.
Example subset_disjoint (u : gset nat) (hd : s ## t) (hu : u ⊆ t) : u ## s.
Proof. fast_set_solver. Qed.
Example append_one (l : list nat) (j : nat) (h : i ≠ j) :
  i ∈ l ++ [j] ↔ i ∈ l.
Proof. fast_set_solver. Qed.
End domain.

Section cases.
Variable (P : nat → Prop) (i j : nat).
Example eq_dom (h : ∀ x, x = i → P x) : P i.
Proof. specialize_hyps. exact h. Qed.
Example eq_dom_rev (h : ∀ x, i = x → P x) : P i.
Proof. specialize_hyps. exact h. Qed.
Example conjunction (h : ∀ x, x = i ∧ True → P x) : P i.
Proof. specialize_hyps. exact h. Qed.
Example unavailable_uniqueness (R : nat → Prop) (h : ∀ x, R x → P x) (hr : R i) (u : ∀ y, R y → y = i) : P i.
Proof. specialize_hyps. exact (h i hr). Qed.
Example repeated (h : ∀ x, i = x → ∀ y, y = x → P y) : P i.
Proof. specialize_hyps. exact h. Qed.
Example competing (he : i = j) (h : ∀ x, i = x → P x) : P j.
Proof. specialize_hyps. exact (h j he). Qed.
Example both_successors (h : ∀ x, x = i ∨ x = j → P x) : P i ∧ P j.
Proof. specialize_hyps. split; apply h; auto. Qed.
End cases.

Section application.
Variable (P Q R : nat → Prop).
Example open_argument (h : ∀ i, P i → Q i) (p : P 4) : Q 4.
Proof. exploit h. exact p. intros q. exact q. Qed.
Example premises (h : ∀ i, P i → Q i → R i) (p : P 0) (q : Q 0) : R 0.
Proof. Fail exploit (h _ _). exploit h. exact p. exact q. intros hr. exact hr. Qed.
Example generalize_term (f : nat → nat) i : f i = f i.
Proof. exploit (f i). intros n. change (n = n). reflexivity. Qed.
Example deferred (h : ∀ i, P i) : P 42.
Proof. exploit h. intros hp. exact hp. Qed.
End application.
