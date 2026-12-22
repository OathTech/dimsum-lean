From dimsum.core Require Import link.
From dimsum.core.itree.program_logic Require Import language.
From dimsum.examples Require Import rec rec_to_asm2 rec_heap_bij2.
From dimsum.core.iris Require Import biown.
From iris.algebra Require Import agree.
Local Open Scope Z_scope.
Local Existing Instance default_rec_label_params.

Example allocate : heap_fresh_list [3; 1; 2] {[(-3);4]} ∅ =
  [(ProvBlock 5,0); (ProvBlock 6,0); (ProvBlock 7,0)] := eq_refl.
Example negative : heap_fresh {[(-3);(-1)]} ∅ = (ProvBlock 0,0) := eq_refl.
Example after_free :
    let l := (ProvBlock 4,0) in
    heap_fresh ∅ (heap_free (heap_alloc ∅ l 1) l) = (ProvBlock 5,0) := eq_refl.
Example offset (p : prov) : ((p, 5) +ₗ (-2) +ₗ 4)%L = (p, 7) := eq_refl.

Example table (t : gmap string Z) :
    (r2a_f2i_inj t).2.1 = Some (to_agree (t : leibnizO (gmap string Z))) := eq_refl.
Example scheduler (L : language) (n : nat) (pool : list (language.expr L)) (s : language.state L) :
    ((n,pool,s) : cfg L).1.2 = pool := eq_refl.

Section Link.
Context (R : seq_product_case -> bool -> nat -> seq_product_case -> bool -> nat -> bool -> Prop)
    (m : mod_trans (io_event nat)) (x y : m.(m_state)).
Example receive :
    link_state_trans R m m (MLFRecv SPRight 4%nat,true,x,y) =
      (Some SPRight,x,y,(MLFRecv SPRight 4%nat,true,true)) := eq_refl.
Example ub :
    link_state_trans R m m (MLFUb (Some SPLeft),true,x,y) =
      (Some SPLeft,x,y,(MLFUb (Some SPLeft),true,false)) := eq_refl.
Fail Definition swapped_sides :
    link_state_trans R m m (MLFRecv SPRight 4%nat,true,x,y) =
      (Some SPRight,y,x,(MLFRecv SPRight 4%nat,true,true)) := eq_refl.
End Link.

Example switch (m : mod_trans nat) (f : mod_trans (sm_event nat bool))
    (x : m.(m_state)) (y : f.(m_state)) :
    seq_map_state_trans m f (SMFilterRecv 9%nat,x,y) =
      (Some SPRight,x,y,(SMFilterRecv 9%nat,true)) := eq_refl.

Example wrap (m : module rec_event) :
  (rec_to_asm ∅ ∅ ∅ ∅ m).(m_init).1 = (SMFilter,m.(m_init)) := eq_refl.
Example wrap_filter (m : module rec_event) :
  (rec_to_asm ∅ ∅ ∅ ∅ m).(m_init).2.1 = (PPOutside,R2A [] ∅) := eq_refl.
Example bij_filter (m : module rec_event) :
  (rec_heap_bij ∅ m).(m_init).2.1 = (PPOutside,tt) := eq_refl.

Example source_cell (r : heapUR) :
  bi_own own_heap_s r = uPred_ownM (M := heap_bijUR) (ε, (r, ε)) := eq_refl.
Example impl_cell (r : heapUR) :
  bi_own own_heap_i r = uPred_ownM (M := heap_bijUR) (ε, (ε, r)) := eq_refl.
Fail Definition swapped (r : heapUR) :
  bi_own own_heap_i r = uPred_ownM (M := heap_bijUR) (ε, (r, ε)) := eq_refl.
