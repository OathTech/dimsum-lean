From dimsum.core.itree Require Import upstream.
Inductive Ask : Type -> Type := ask (flag : bool) : Ask bool.
Definition drop_tag : Ask -< Ask :=
  fun X e => match e in Ask Y return Ask Y with ask _ => ask false end.

Lemma send_tag (tag : bool) :
    ITreeToTranslate (ITree.trigger (ask false)) drop_tag (ITree.trigger (ask tag)).
Proof.
  exact (ITreeToTranslate_trigger bool Ask Ask Ask (ask tag)
    drop_tag (fun _ e => e) drop_tag eq_refl).
Qed.
Local Instance tag_true : ITreeToTranslate (ITree.trigger (ask false)) drop_tag
    (ITree.trigger (ask true)) := send_tag true.
Local Instance tag_false : ITreeToTranslate (ITree.trigger (ask false)) drop_tag
    (ITree.trigger (ask false)) := send_tag false.

Example distinguish :
    ITreeToTranslate (ITree.trigger (ask false)) drop_tag (ITree.trigger (ask true)) /\
    ITreeToTranslate (ITree.trigger (ask false)) drop_tag (ITree.trigger (ask false)).
Proof.
  Fail assert (wrong : ITreeToTranslate (ITree.trigger (ask true)) drop_tag
        (ITree.trigger (ask false))) by typeclasses eauto.
  split; typeclasses eauto.
Qed.

From dimsum.core.itree.program_logic Require Import language.

Section counts.
Context {L : language} {e f : expr L} (P : Prop) (h : P -> pure_step e f).
Local Instance bypass : PureExec True 0 e e := fun _ => nsteps_O _ _.
Local Instance advance : PureExec P 1 e f.
Proof. intros hp. econstructor; [exact (h hp)|constructor]. Qed.

Example both : PureExec True 0 e e /\ PureExec P 1 e f.
Proof.
  Fail assert (wrong : PureExec P 0 e f) by typeclasses eauto.
  split; typeclasses eauto.
Qed.
End counts.
