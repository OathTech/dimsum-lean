From dimsum.core Require Import proof_techniques lrefines srefines dem_module.
Section Relations.
Context {E : Type} (m : mod_trans E) (x : m.(m_state)) (P : m.(m_state) -> Prop)
    (xs : trace E) (n : ordinal) (k : option E).

Example tree : x ~{m,xs}~>ₜ P = thas_trace m x xs P.
Proof. reflexivity. Qed.
Example tree_n : x ~{m,xs,n}~>ₜ P = tnhas_trace m x xs n P.
Proof. reflexivity. Qed.
Example spec_steps : x -{m,k}->ₛ P = steps_spec m x k P.
Proof. reflexivity. Qed.
Example impl_steps (Q : bool -> option E -> (m.(m_state) -> Prop) -> Prop) :
    x -{m}-> Q = steps_impl m x Q.
Proof. reflexivity. Qed.
Example linear (ys : list E) : x ~{m,ys}~>ₗ P = lhas_trace m x ys P.
Proof. reflexivity. Qed.
Example simple : x ~{m,xs}~>ₜₛ P = thas_trace_simple m x xs P.
Proof. reflexivity. Qed.
Example set_trace (K : list (event E) -> Prop) : x ~{m,K}~>ₛ P = shas_trace m x K P.
Proof. reflexivity. Qed.
Example demonic_trace (d : dem_mod_trans E) (y : d.(dem_state)) (ys : list (dem_event E))
    (R : d.(dem_state) -> Prop) : y ~{d,ys}~>ₘ R = dem_has_trace d y ys R.
Proof. reflexivity. Qed.
Example chained (b c : bool) : oS? b oS? c n = oS_maybe b (oS_maybe c n).
Proof. reflexivity. Qed.
Example input (f : E -> E) (e : E) : ¿ f e = Some (Incoming, f e).
Proof. reflexivity. Qed.
Example output (f : E -> E) (e : E) : ¡ f e = Some (Outgoing, f e).
Proof. reflexivity. Qed.
End Relations.

From dimsum.core Require Import spec.
Import SpecNotations.
Section Syntax.
Context (t : spec nat bool nat) (f : nat -> spec nat bool nat).
Example infix_spec : (f ≫= t)%spec = Spec.bind t f.
Proof. reflexivity. Qed.
Fail Check (t ≫= f)%spec.
Example double (g : nat -> spec nat bool nat) :
    (f ≫= g ≫= t)%spec = Spec.bind (Spec.bind t g) f.
Proof. reflexivity. Qed.
Example sequence : (t;; t;; t)%spec = Spec.bind t (fun _ => Spec.bind t (fun _ => t)).
Proof. reflexivity. Qed.
Example choose : (∀ (x : bool) y, ∃ z, (TRet (x,y,z) : spec nat bool (bool * nat * nat)))%spec =
    Spec.bind (TAll bool) (fun x => Spec.bind (TAll nat) (fun y =>
      Spec.bind (TExist nat) (fun z => TRet (x,y,z)))).
Proof. reflexivity. Qed.
Example choose_group : (∀ (x y : nat), ∃ z, (TRet (x+y+z) : spec nat bool nat))%spec =
    Spec.bind (TAll nat) (fun x => Spec.bind (TAll nat) (fun y =>
      Spec.bind (TExist nat) (fun z => TRet (x+y+z)))).
Proof. reflexivity. Qed.
End Syntax.
From dimsum.core.itree Require Import upstream.
Import ITreeStdppNotations.
Section Trees.
Context (E : Type -> Type) (t : itree E nat) (f : nat -> itree E nat).
Example infix_tree : (f ≫= t)%itree = ITree.bind t f.
Proof. reflexivity. Qed.
Fail Check (t ≫= f)%itree.
Example double_tree (g : nat -> itree E nat) :
    (f ≫= g ≫= t)%itree = ITree.bind (ITree.bind t g) f.
Proof. reflexivity. Qed.
Example sequence_tree : (t;; t;; t)%itree = ITree.bind t (fun _ => ITree.bind t (fun _ => t)).
Proof. reflexivity. Qed.
Example delayed (b : bool) (n : nat) : (Tau? b Ret n : itree E nat) = Tau_maybe b (Ret n).
Proof. reflexivity. Qed.
Example delayed_twice (b c : bool) : Tau? b Tau? c t = Tau_maybe b (Tau_maybe c t).
Proof. reflexivity. Qed.
End Trees.

From dimsum.core.itree Require Import events small_itree.
Section Events.
Local Abbreviation M := (moduleE nat nat).
Example assume_some (x : option nat) :
    ((x ?)%itree : itree M nat) = assume_option x.
Proof. reflexivity. Qed.
Example assert_some (x : option nat) :
    ((x !)%itree : itree M nat) = assert_option x.
Proof. reflexivity. Qed.
Example lower (ts : list (itree M nat)) :
    List.map (↓ᵢ) ts = List.map SmallITree.from_itree ts.
Proof. reflexivity. Qed.
Example raise (ts : list (SmallITree.itree M nat)) :
    List.map (↑ᵢ) ts = List.map SmallITree.to_itree ts.
Proof. reflexivity. Qed.
End Events.

From dimsum.core.iris Require Import sim.
Section state.
Context {Σ} {S : TypeState} `{!mstateG Σ} (a : mname S) (x : S).
Example half : (a ⤳ x = mstate_var a x)%I.
Proof. reflexivity. Qed.
Example full : (a ⤳@{S} - = mstate_var_full a)%I.
Proof. reflexivity. Qed.
End state.

Section sides.
Context `{!dimsumGS Σ} (P Q R : iProp Σ) (ts : tgt_src).
Example ord_later_eq : (▷ₒ P = ord_later P)%I.
Proof. reflexivity. Qed.
Example opt_later_eq : (▷ₒ? ts P = if ts is Tgt then ord_later P else P)%I.
Proof. reflexivity. Qed.
Example opt_later_mix : (▷ₒ? ts ▷ₒ P = if ts is Tgt then ord_later (ord_later P) else ord_later P)%I.
Proof. reflexivity. Qed.
Example side_right : (P ∗/-∗{ts} Q ∗/-∗{ts} R)%I = ts_star_wand ts P (ts_star_wand ts Q R).
Proof. reflexivity. Qed.
Example stars : (P ∗ Q ∗/-∗{ts} R)%I = (P ∗ (ts_star_wand ts Q R))%I.
Proof. reflexivity. Qed.
Example star_then : (P ∗/-∗{ts} Q ∗ R)%I = ts_star_wand ts P (Q ∗ R)%I.
Proof. reflexivity. Qed.
Example options : (P ∧ Q ∨/∧{ts} R)%I = (P ∧ ts_or_and ts Q R)%I.
Proof. reflexivity. Qed.
Example group (F : nat -> nat -> iProp Σ) :
    (∀/∃{ts} (x y : nat), F x y)%I = ts_all_ex ts (fun x => ts_all_ex ts (fun y => F x y)).
Proof. reflexivity. Qed.
Example negated : (P ∧/∨{ts} Q ∨ R)%I = (ts_and_or ts P Q ∨ R)%I.
Proof. reflexivity. Qed.
(* In the pinned notation the inner side is captured. *)
Example inner_side (F : tgt_src -> nat -> iProp Σ) :
    (∀/∃{ts} (ts : tgt_src) y, F ts y)%I =
      ts_all_ex ts (fun x => ts_all_ex x (fun y => F x y)).
Proof. reflexivity. Qed.
Fail Definition fixed_side (F : tgt_src -> nat -> iProp Σ) :
    (∀/∃{ts} (ts : tgt_src) y, F ts y)%I =
      ts_all_ex ts (fun x => ts_all_ex ts (fun y => F x y)) := eq_refl.
Example inner_ex_side (F : tgt_src -> nat -> iProp Σ) :
    (∃/∀{ts} (ts : tgt_src) y, F ts y)%I =
      ts_ex_all ts (fun x => ts_ex_all x (fun y => F x y)).
Proof. reflexivity. Qed.
Fail Definition shadow (F : nat -> nat -> iProp Σ) :
    (∀/∃{ts} (ts : nat) y, F ts y)%I =
      ts_all_ex ts (fun x => ts_all_ex ts (fun y => F x y)) := eq_refl.
End sides.
