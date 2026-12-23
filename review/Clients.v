(* Data-valued premises, proof_techniques.v 686 and 723. *)
From dimsum.core Require Import proof_techniques pseudo.

Example nonempty_fiber (X : nat -> Type) (hx : forall i, X i) :
    forall i, inhabited (X i) :=
  fun i => forall_to_ex1 unit nat (fun _ => True)
    (fun _ => X) (fun j => inhabited (X j))
    (ex_intro _ tt (conj I (fun _ x => inhabits x))) i (fun _ _ => hx i).

Example product_fiber (X Y : nat -> Type) (hx : forall i, X i) (hy : forall j, Y j) :
    forall i j, inhabited (X i * Y j) :=
  fun i j => forall_to_ex2 unit nat nat (fun _ => True)
    (fun _ a _ => X a) (fun a b => inhabited (X a * Y b)) (fun _ b => Y b)
    (ex_intro _ tt (conj I (fun _ _ y x => inhabits (x, y)))) i j (hy j) (fun _ _ => hx i).

(* A variable right argument delays the inner fixpoint, ordinal.v 71–87. *)
Example left_choice (f : nat -> ordinal) (n : ordinal) :
    o_min (oChoice nat f) n = oChoice nat (fun i => o_min (f i) n).
Proof. Fail reflexivity. destruct n; reflexivity. Qed.

Section competing.
Context {Σ : gFunctors} (P Q : unit -> iProp Σ).
Local Instance entries : inStateGlobalPreG Σ unit.
Proof.
  refine {| ins_global_invs := <[ nroot := InStateGlobalEntry inState_id P ]>
    (<[ (Namespace [1%positive]) := InStateGlobalEntry inState_id Q ]> ∅) |}.
  intros n1 n2 e1 e2 _ _ _ f s.
  assert (H : ins_modify (ins_entry_ins e1) f s = s) by
    (destruct s; destruct (ins_modify _ _ _); reflexivity).
  by rewrite H.
Defined.
Local Instance first : inStateG Σ inState_id nroot P.
Proof. constructor. simpl. apply lookup_insert_eq. Qed.
Local Instance second : inStateG Σ inState_id (Namespace [1%positive]) Q.
Proof. constructor. simpl. rewrite lookup_insert_ne; [apply lookup_insert_eq|discriminate]. Qed.
Example both : inStateG Σ inState_id nroot P /\ inStateG Σ inState_id (Namespace [1%positive]) Q.
Proof.
  Fail assert (wrong : inStateG Σ inState_id nroot Q) by typeclasses eauto.
  split; typeclasses eauto.
Qed.
End competing.
