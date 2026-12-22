(* Data-valued premises, proof_techniques.v 686 and 723. *)
From dimsum.core Require Import proof_techniques.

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
