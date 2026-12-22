From dimsum.core Require Import spec_mod.

Section SpecChoices.
Context (k : unit -> spec nat unit void) (e : nat).
Local Abbreviation prog := (Spec.bind (TVis e) k).

Example stop_s : SpecTStepS (STau prog) tt None (fun G => G prog tt).
Proof. typeclasses eauto. Qed.
Example continue_s : SpecTStepS (STau prog) tt (Some e) (fun G => G (k tt) tt).
Proof. typeclasses eauto. Qed.
Example stop_i : SpecTStepI (STau prog) tt (fun G => G false None (fun Q => Q prog tt)).
Proof. typeclasses eauto. Qed.
Example continue_i : SpecTStepI (STau prog) tt (fun G => G true (Some e) (fun Q => Q (k tt) tt)).
Proof. typeclasses eauto. Qed.

Context (t : spec nat unit void).
Local Instance moved : SpecEq (STau t) t.
Proof. constructor. by rewrite stau_equiv. Qed.
Example equalities : SpecEq (STau t) (STau t) /\ SpecEq (STau t) t.
Proof. split; typeclasses eauto. Qed.

Local Instance same : SpecTStep true (STau t) (STau t).
Proof. constructor. reflexivity. Qed.
Example rewrites : SpecTStep true (STau t) (STau t) /\ SpecTStep true (STau t) t.
Proof. split; typeclasses eauto. Qed.

Example chain_spec (x y z : spec nat nat nat) (h : x ≡ y) (hz : y ≡ z) :
    x ≡ z /\ y ≡ z.
Proof.
  split.
  - clear_spec. assert (SpecEq x z) by typeclasses eauto. exact hz.
  - exact hz.
Qed.
End SpecChoices.

From dimsum.core Require Import itree_mod.

Section ITreeChoices.
Local Abbreviation E := (moduleE nat nat).
Context (k : unit -> itree E void) (e : nat).
Local Abbreviation prog := (ITree.bind (visible e) k).
Local Definition emit (_ : unit) : itree E void := prog.
Local Abbreviation start := (ITree.bind (Ret tt) emit).

Example istop_s : ITreeTStepS start 0 None (fun G => G (emit tt) 0).
Proof. typeclasses eauto. Qed.
Example icontinue_s : ITreeTStepS start 0 (Some e) (fun G => G (k tt) 0).
Proof. typeclasses eauto. Qed.
Example istop_i : ITreeTStepI start 0 (fun G => G false None (fun Q => Q (emit tt) 0)).
Proof. typeclasses eauto. Qed.
Example icontinue_i : ITreeTStepI start 0 (fun G => G true (Some e) (fun Q => Q (k tt) 0)).
Proof. typeclasses eauto. Qed.

Example iequalities (x : SmallITree.itree E nat) (t t' : itree E nat)
    (h : x ⊒ ↓ᵢ t) (h' : x ⊒ ↓ᵢ t') : ITreeModEq x t /\ ITreeModEq x t'.
Proof. split; typeclasses eauto. Qed.

Context (l r : nat -> itree E nat) (a : nat).
Example inner : ITreeTStep true (ITree.bind (ITree.bind (Ret a) l) r) (ITree.bind (l a) r).
Proof. typeclasses eauto. Qed.
Example outer : ITreeTStep true (ITree.bind (ITree.bind (Ret a) l) r)
    (ITree.bind (Ret a) (fun v => ITree.bind (l v) r)).
Proof. typeclasses eauto. Qed.
Example inner_eq : ITreeTStepEq true (ITree.bind (ITree.bind (Ret a) l) r) (ITree.bind (l a) r).
Proof. typeclasses eauto. Qed.
Example outer_eq : ITreeTStepEq true (ITree.bind (ITree.bind (Ret a) l) r)
    (ITree.bind (Ret a) (fun v => ITree.bind (l v) r)).
Proof. typeclasses eauto. Qed.

Example backtrack (t : itree E nat) (x y : SmallITree.itree E nat)
    (h : x ⊒ ↓ᵢ (ITree.bind (Ret tt) (fun _ => t)))
    (h' : y ⊒ ↓ᵢ (ITree.bind (Ret tt) (fun _ => t)))
    (Q : (y ⊒ ↓ᵢ (ITree.bind (Ret tt) (fun _ => t))) -> Prop) (hq : Q h') :
    x ⊒ ↓ᵢ t /\ Q h'.
Proof.
  Fail itree_step_hyp h'.
  itree_step. split; [exact h|exact hq].
Qed.

Example chain (t : itree E nat) (x y : SmallITree.itree E nat)
    (h : x ⊒ y) (hz : y ⊒ ↓ᵢ t) : x ⊒ ↓ᵢ t.
Proof.
  clear_itree.
  assert (ITreeModEq x t) by typeclasses eauto.
  exact hz.
Qed.

Example replace_hint (t : itree E nat) (x : SmallITree.itree E nat)
    (h : x ⊒ ↓ᵢ (ITree.bind (Ret tt) (fun _ => t))) : x ⊒ ↓ᵢ t.
Proof.
  clear_itree. itree_step_hyp h.
  Fail assert (ITreeModEq x (ITree.bind (Ret tt) (fun _ => t))) by typeclasses eauto.
  exact h.
Qed.
End ITreeChoices.
