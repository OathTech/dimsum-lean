From dimsum.core Require Import proof_techniques.

Section steps.
Context (m : mod_trans nat) (x : m.(m_state)).

Local Instance here_s : TStepS m x (fun G => G None (fun Q => Q x)).
Proof. constructor. intros G h. exists None, (fun Q => Q x).
  split; [exact h|intros Q hQ; exact (steps_spec_end m x Q hQ)]. Qed.

Local Instance here_i : TStepI m x (fun G => G false None (fun Q => Q x)).
Proof. constructor. intros G h. apply steps_impl_end.
  exists false, (fun Q => Q x). split; [exact h|].
  split; [auto|intros Q hQ; exists x; auto]. Qed.

Example implicit_s : x -{m, None}->ₛ (fun y => x = y).
Proof. tstep_s. split; reflexivity. Qed.
Example implicit_i : x -{m}-> (fun _ _ _ => True).
Proof. tstep_i. intros b R _ _. exact I. Qed.

Example explicit_s : TStepS m x (fun G => exists k, G k (fun Q => x -{m, k}->ₛ Q)).
Proof.
  Fail assert (wrong : TStepS m x (fun G => G (Some 3) (fun Q => Q x))) by eauto_tstep.
  eauto_tstep.
Qed.
Example explicit_i : TStepI m x (fun G =>
    x -{m}-> (fun b k Q => G b k (fun R => exists y, Q y /\ R y))).
Proof.
  Fail assert (wrong : TStepI m x (fun G => G true None (fun Q => Q x))) by eauto_tstep.
  eauto_tstep.
Qed.
End steps.

From dimsum.examples Require Import rec.
Local Open Scope Z_scope.

Section nested.
Context {params : RecLabelParams}.
Example nested (f : string) (v : val) (a b : Z) (K : list expr_ectx)
    (fns : gmap string fndef) (h : heap_state) (s : label_state) :
    TStepI rec_trans
      (Rec (expr_fill K (Call (Val (ValFn f)) [Val v;BinOp (Val (ValNum a)) AddOp (Val (ValNum b))])) h s fns)
      (fun G => G true None (fun G' =>
        G' (Rec (expr_fill (([] ++ [CallCtx (ValFn f) [v] []]) ++ K) (Val (ValNum (a + b)))) h s fns))).
Proof. eauto_tstep. Qed.

Example filled (f : string) (v : val) (a b : Z) (K : list expr_ectx)
    (fns : gmap string fndef) (h : heap_state) (s : label_state) :
    TStepI rec_trans
      (Rec (expr_fill K (Call (Val (ValFn f)) [Val v;BinOp (Val (ValNum a)) AddOp (Val (ValNum b))])) h s fns)
      (fun G => G true None (fun G' =>
        G' (Rec (expr_fill K (Call (Val (ValFn f)) [Val v;Val (ValNum (a + b))])) h s fns))).
Proof.
  Fail eauto_tstep.
  exact (nested f v a b K fns h s).
Qed.
End nested.

Section frames.
Context {params : RecLabelParams} (v : val).
Example before_left :
    RecExprFill (Store (Val v) (Val v)) ([] ++ [StoreLCtx (Val v)]) (Val v).
Proof. typeclasses eauto. Qed.
Example before_right :
    RecExprFill (Store (Val v) (Val v)) ([] ++ [StoreRCtx v]) (Val v).
Proof. typeclasses eauto. Qed.
Example neutral :
    RecExprFill (Store (Val v) (Val v)) [] (Store (Val v) (Val v)).
Proof. typeclasses eauto. Qed.

Definition preferred : { K : list expr_ectx & RecExprFill (Store (Val v) (Val v)) K (Val v) }.
Proof. eexists. typeclasses eauto. Defined.
Example selected_right : projT1 preferred = [StoreRCtx v].
Proof. reflexivity. Qed.

Example reconstructed :
    RecExprFill (Store (Val v) (Val v)) [StoreLCtx (Val v)] (Val v).
Proof.
  Fail assert (wrong : RecExprFill (Store (Val v) (Val v)) [LoadCtx] (Val v)) by typeclasses eauto.
  Fail typeclasses eauto.
  exact before_left.
Qed.
End frames.
