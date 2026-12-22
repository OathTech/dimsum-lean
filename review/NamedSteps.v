From dimsum.examples Require Import rec.
Local Open Scope Z_scope.
Section named.
Context {params : RecLabelParams} (a b : Z) (fns : gmap string fndef) (h : heap_state) (s : label_state).
Definition myAdd := AddOp.
Example add_i : TStepI rec_trans
    (Rec (BinOp (Val (ValNum a)) myAdd (Val (ValNum b))) h s fns)
    (fun G => G true None (fun G' => G' (Rec (expr_fill [] (Val (ValNum (a + b)))) h s fns))).
Proof. typeclasses eauto. Qed.
Context (r : rec_state).
Definition add_left : {post : _ & TStepI (rec_link_trans ∅ ∅ rec_trans rec_trans)
    (MLFRun (Some SPLeft),[],Rec (BinOp (Val (ValNum a)) myAdd (Val (ValNum b))) h s fns,r) post}.
Proof. eexists. eauto_tstep. Defined.
Example adds : projT1 add_left =
    (fun G => G true None (fun Q => Q (MLFRun (Some SPLeft),[],Rec (Val (ValNum (a+b))) h s fns,r))).
Proof. reflexivity. Qed.
End named.

From dimsum.examples Require Import asm.
Local Open Scope Z_scope.
Definition namedWrite (r : string) (f : gmap string Z -> Z) := WriteReg r f.
Example choose_write_s rs mem ins r f : TStepS asm_trans (AsmState (ARunning [namedWrite r f]) rs mem ins)
    (fun G => G None (fun Q => Q (AsmState (ARunning []) (<[r:=f rs]>rs) mem ins))).
Proof. eauto_tstep. Qed.
