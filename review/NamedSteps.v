From dimsum.examples Require Import rec.
Local Open Scope Z_scope.
Section named.
Context {params : RecLabelParams} (a b : Z) (fns : gmap string fndef) (h : heap_state) (s : label_state).
Definition myAdd := AddOp.
Example redex : RecExprFill (BinOp (Val (ValNum a)) myAdd (Val (ValNum b))) []
    (BinOp (Val (ValNum a)) AddOp (Val (ValNum b))).
Proof. typeclasses eauto. Qed.
Example add_i : TStepI rec_trans
    (Rec (BinOp (Val (ValNum a)) myAdd (Val (ValNum b))) h s fns)
    (fun G => G true None (fun G' => G' (Rec (expr_fill [] (Val (ValNum (a + b)))) h s fns))).
Proof. typeclasses eauto. Qed.
Definition preferred_add : { post : _ & TStepI rec_trans
    (Rec (BinOp (Val (ValNum a)) myAdd (Val (ValNum b))) h s fns) post }.
Proof. eexists. eauto_tstep. Defined.
Example chose_add : projT1 preferred_add =
    (fun G => G true None (fun G' => G' (Rec (expr_fill [] (Val (ValNum (a + b)))) h s fns))).
Proof. reflexivity. Qed.

Definition preferred_add_s : { post : _ & TStepS rec_trans
    (Rec (BinOp (Val (ValNum a)) myAdd (Val (ValNum b))) h s fns) post }.
Proof. eexists. eauto_tstep. Defined.
Example chose_add_s : projT1 preferred_add_s =
    (fun G => G None (fun G' => forall x y, ValNum a = ValNum x -> ValNum b = ValNum y ->
          G' (Rec (expr_fill [] (Val (ValNum (x + y)))) h s fns))).
Proof. reflexivity. Qed.
Definition myOffset := OffsetOp.
Definition myVal (z : Z) := Val (ValNum z).
Definition myFn (f : string) := ValFn f.

Example through_call (f : string) (K : list expr_ectx) :
    TStepI rec_trans
      (Rec (expr_fill K (Call (Val (myFn f)) [myVal 1;BinOp (myVal a) myAdd (myVal b)])) h s fns)
      (fun G => G true None (fun G' =>
        G' (Rec (expr_fill (([] ++ [CallCtx (ValFn f) [ValNum 1] []]) ++ K)
          (Val (ValNum (a + b)))) h s fns))).
Proof. eauto_tstep. Qed.

Example named_offset (l : loc) (i : label) :
    TStepI rec_trans (Rec (BinOp (Val (ValLoc l i)) myOffset (myVal b)) h s fns)
      (fun G => G true None (fun G' => G' (Rec (expr_fill [] (Val (ValLoc (l +ₗ b) i))) h s fns))).
Proof. eauto_tstep. Qed.
End named.

From dimsum.examples Require Import asm.
Local Open Scope Z_scope.
Definition namedWrite (r : string) (f : gmap string Z -> Z) := WriteReg r f.
Definition runWrite (r : string) (f : gmap string Z -> Z) := ARunning [namedWrite r f].
Example choose_write rs mem ins r f : TStepI asm_trans (AsmState (runWrite r f) rs mem ins)
    (fun G => G true None (fun Q => Q (AsmState (ARunning []) (<[r:=f rs]>rs) mem ins))).
Proof. eauto_tstep. Qed.
Example choose_write_s rs mem ins r f : TStepS asm_trans (AsmState (ARunning [namedWrite r f]) rs mem ins)
    (fun G => G None (fun Q => Q (AsmState (ARunning []) (<[r:=f rs]>rs) mem ins))).
Proof. eauto_tstep. Qed.
Example reduced_write rs mem ins r : TStepI asm_trans
    (AsmState (runWrite r (fun _ => 5)) rs mem ins)
    (fun G => G true None (fun Q => Q (AsmState (ARunning []) (<[r:=5]>rs) mem ins))).
Proof.
  Fail eauto_tstep.
  exact (choose_write rs mem ins r (fun _ => 5)).
Qed.
