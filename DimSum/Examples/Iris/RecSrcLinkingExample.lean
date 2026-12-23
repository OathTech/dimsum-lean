/-
DimSum, dimsum_examples/iris/rec_src_linking_example.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

import DimSum.Iris.Spec
import DimSum.Examples.Iris.Rec
public import DimSum.Examples.Iris.Echo.EchoProgs
import DimSum.Examples.Iris.Echo.Proofs

/-! Call selectors and an exercise in linking two source specifications. -/

@[expose] public section

namespace DimSum.Examples

noncomputable section
namespace RecSrcLinkingExample

open Iris Iris.Std Iris.ORA Iris.BI Iris.BI.BIBase Iris.Std.PartialMap
  Iris.Std.LawfulPartialMap Iris.Std.LawfulFiniteMap Iris.Std.LawfulFiniteSet
  BigSepL BigSepL2 BigSepM BigSepM2 BigSepS DimSum.IrisAdapter
open scoped DimSum.Hotpot
local stepindex Nat
attribute [local instance] default_rec_label_params
local prefix:max "ι" => Ident.ofString

open EchoProofs
universe b

section Selector
variable [params : RecLabelParams]

@[rocq_alias dimsum.examples.iris.rec_src_linking_example.TCallRetSel]
def TCallRetSel {S : Type b} (f : Ident) (vs : List RecVal) (h : HeapState) (ς : label_state) (sel : RecEvent → Prop) :
    spec rec_event S ((RecVal × HeapState) × label_state) :=
  Spec.bind (TVis (Outgoing,ERCall f vs h ς)) fun _ =>
    Spec.bind (TExist RecEvent) fun e =>
      Spec.bind (TAssert (sel e)) fun _ =>
      Spec.bind (TVis (Incoming,e)) fun _ =>
        match e with
        | ERReturn v h' ς' => TRet ((v,h'),ς')
        | _ => TUb


variable {G : BundledGFunctors.{b+2,b+2,b+2}} [DimsumGS G] {S : Type b} [SpecGS S]
local bi (IProp G)
local notation "SpecLang" => spec_mod_lang (GF := G) rec_event S
local notation "SpecPostR" => spec rec_event S void → IProp G

@[rocq_alias dimsum.examples.iris.rec_src_linking_example.sim_src_TCallRetSel]
theorem sim_src_TCallRetSel (f : Ident) (vs : List RecVal) (h : HeapState) (ς : label_state) (sel : RecEvent → Prop)
    (k : (RecVal × HeapState) × label_state → spec rec_event S void)
    (π : DSHandler (GF := G) true Src (mtrans SpecLang)) (Φ : SpecPostR) :
    ⊢ (|~[(¡ ERCall f vs h ς) @ π]~>
        |~[- @ π]~> (∃ e, ⌜sel e⌝ ∗ |~[(¿ e) @ π]~>
          ∀ v h' ς', ⌜e = ERReturn v h' ς'⌝ -∗ SRC (k ((v,h'),ς')) @ π {{ Φ }})) -∗
      SRC (Spec.bind (TCallRetSel f vs h ς sel) k) @ π {{ Φ }} := by
  iintro hs
  unfold TCallRetSel
  iapply sim_gen_spec_bind_bind
  iapply sim_gen_TVis
  simp only [ts_ord_later]
  imod hs with hs
  imod hs with ⟨%e, %hsel,hs⟩
  iapply sim_gen_spec_bind_bind
  iapply sim_src_TExist e
  iapply sim_gen_spec_bind_bind
  iapply sim_src_TAssert _ π _ _ hsel
  iapply sim_gen_spec_bind_bind
  iapply sim_gen_TVis
  simp only [ts_ord_later]
  imod hs with hs
  cases e with
  | ERCall => iapply sim_src_TUb
  | ERReturn v h' ς' =>
    iapply (sim_gen_expr_spec_proper π (bind_ret_l _ _) rfl).mpr
    iapply hs $$ %v %h' %ς' %rfl

@[rocq_alias dimsum.examples.iris.rec_src_linking_example.sim_tgt_TCallRetSel]
theorem sim_tgt_TCallRetSel (f : Ident) (vs : List RecVal) (h : HeapState) (ς : label_state) (sel : RecEvent → Prop)
    (k : (RecVal × HeapState) × label_state → spec rec_event S void)
    (π : DSHandler (GF := G) true Tgt (mtrans SpecLang)) (Φ : SpecPostR) :
    ⊢ (|~[(¡ ERCall f vs h ς) @ π]~> ∀ e, ⌜sel e⌝ -∗ |~[(¿ e) @ π]~>
          ∃ v h' ς', ⌜e = ERReturn v h' ς'⌝ ∗ TGT (k ((v,h'),ς')) @ π {{ Φ }}) -∗
      TGT (Spec.bind (TCallRetSel f vs h ς sel) k) @ π {{ Φ }} := by
  iintro hs
  unfold TCallRetSel
  iapply sim_gen_spec_bind_bind
  iapply sim_gen_TVis
  imodintro
  imod hs with hs
  iapply sim_gen_spec_bind_bind
  iapply sim_tgt_TExist
  iintro %e !>
  iapply sim_gen_spec_bind_bind
  iapply sim_tgt_TAssert
  iintro %hsel !>
  iapply sim_gen_spec_bind_bind
  iapply sim_gen_TVis
  imodintro
  imod hs $$ %e %hsel with ⟨%v,%h',%ς',%he,hs⟩
  subst e
  iapply (sim_gen_expr_spec_proper π (bind_ret_l _ _) rfl).mpr $$ hs

end Selector

section Playground
variable {GF : BundledGFunctors.{2,2,2}} [DimsumGS GF]
local bi (IProp GF)
local notation "Input" => (Ident × List RecVal) × HeapState
local notation "Lang" => spec_mod_lang (GF := GF) rec_event Unit
local notation "SPi" γ:max => sim_src_handler (GF := GF) γ
local notation "TPi" γ:max => sim_tgt_handler (GF := GF) γ

@[rocq_alias dimsum.examples.iris.rec_src_linking_example.getc_spec]
def getc_spec : spec rec_event Unit void :=
  Spec.forever (
    Spec.bind (TReceive (fun x : Input => (Incoming,ERCall x.1.1 x.1.2 x.2 ()))) fun x =>
    Spec.bind (TAssume (x.1.1 = ι"getc")) fun _ =>
    Spec.bind (TAssume (x.1.2 = [])) fun _ =>
    Spec.bind (TExist (HeapState × Loc)) fun y =>
    Spec.bind (TCallRet ι"read" [ValNum 0,ValLoc y.2 (),ValNum 1] y.1 ()) fun r =>
    Spec.bind (TAll Int) fun v =>
    Spec.bind (TAssume (r.1.2 = heap_update y.1 y.2 (ValNum v))) fun _ =>
    Spec.bind (TExist HeapState) fun h => TVis (Outgoing,ERReturn (ValNum v) h ()))

@[rocq_alias dimsum.examples.iris.rec_src_linking_example.putc_spec]
def putc_spec : spec rec_event Unit void :=
  Spec.forever (
    Spec.bind (TReceive (fun x : Input => (Incoming,ERCall x.1.1 x.1.2 x.2 ()))) fun x =>
    Spec.bind (TAssume (x.1.1 = ι"putc")) fun _ =>
    Spec.bind (TAll Int) fun v =>
    Spec.bind (TAssume (x.1.2 = [ValNum v])) fun _ =>
    Spec.bind (TExist (HeapState × Loc)) fun y =>
    Spec.bind (TAssert (y.1.h_heap !! y.2 = some (ValNum v))) fun _ =>
    Spec.bind (TCallRet ι"write" [ValNum 0,ValLoc y.2 (),ValNum 1] y.1 ()) fun r =>
    Spec.bind (TAssume (r.1.2 = y.1)) fun _ =>
    Spec.bind (TExist (RecVal × HeapState)) fun z => TVis (Outgoing,ERReturn z.1 z.2 ()))

@[rocq_alias dimsum.examples.iris.rec_src_linking_example.getc_refines]
theorem getc_refines [RecPreGS GF] :
    ⊢ rec_mod.{1} getc_prog ⪯¿¡ spec_mod getc_spec () := by
  iapply sim_io_intro (mt := rec_mod.{1} getc_prog) (ms := spec_mod getc_spec ())
  simp only [spec_mod,rec_mod,rec_init]
  iintro %γ hs ht %e hγ
  imod alloc_spec () with ⟨%g,hσ,-⟩
  letI : SpecGS Unit := g
  let πs : DSHandler (GF := GF) true Src (mtrans Lang) := SPi γ
  let πt := TPi γ
  iapply sim_gen_ctx
  iintro #hc
  let P := iprop(∀ e, Γ_tgt γ (some e) -∗ (πs ⤆ (SRC getc_spec @ πs {{ sim_post () πs }})) -∗
    πt.ds_handler_name ⤳ - -∗ ∀ h s, Rec (Waiting false) h s getc_prog ≈≈> πt)
  ihave h := ord_loeb P $$ hc []
  rotate_left
  · unfold P
    iapply h $$ %e hγ [hs hσ] ht %∅ %initial_label_state
    iapply sim_suspended_mono $$ hs
    iintro hw hv
    iapply sim_gen_expr_elim (Λ := Lang) () getc_spec πs (getc_spec,())
      (spec_equiv_equiv.refl _) $$ hv [hσ] hw
    simp only [spec_mod_lang]
    iexact hσ
  unfold P
  iintro !> #ih %e hγ hs ht %h₀ %s
  cases s
  imod recgs_alloc getc_prog with ⟨%gs,hi,#hf⟩
  letI : RecGS GF := gs
  ihave hstart := sim_tgt_rec_init πt [] h₀ () getc_prog $$ ht hf
  ieval (simp only [expr_fill_nil]) at hstart
  iapply hstart
  iintro %f %vs %h %fn %s -
  cases s
  iapply switch_mod_bupd
  iapply switch_mod_redirect $$ hs
  iintro ht
  iapply sim_tgt_switch_in_continue γ $$ hγ
  iintro %he hγ
  subst e
  imod heapUR_alloc_blocks rec_heap_own (h_blocks h) ∅ LawfulSet.disjoint_empty_right $$ hi with ⟨hi,-⟩
  rw [heap_merge_right_id.right_id,heap_from_blocks_h_blocks]
  conv => rhs; arg -2; unfold getc_spec
  iapply (sim_gen_expr_spec_proper πs (unfold_forever _) rfl).mpr
  iapply sim_gen_spec_bind_bind
  conv => rhs; arg -2; arg -2; unfold TReceive
  iapply sim_gen_spec_bind_bind
  iapply sim_src_TExist ((f,vs),h)
  iapply sim_gen_spec_bind_bind
  iapply sim_gen_TVis
  simp only [ts_ord_later]
  imod hγ with hγ
  iapply sim_gen_spec_bind_ret
  iapply sim_gen_spec_bind_bind
  iapply sim_src_TAssume
  iintro %he
  iapply sim_gen_spec_bind_bind
  iapply sim_src_TAssume
  iintro %hv
  dsimp only at he hv
  subst f vs
  iapply sim_gen_spec_bind_bind
  iapply sim_gen_expr_None
  iapply switch_mod_redirect $$ ht
  iintro hs
  iapply sim_src_switch_None γ $$ hγ
  iintro hγ !>
  iframe hi
  ihave hf' := sim_getc πt $$ []
  · iapply rec_fn_intro _ _ getc_prog _ $$ hf
    exact get?_insert_eq rfl
  ieval (unfold getc_hoare) at hf'
  iapply invoke $$ hf'
  isplit
  · ipureintro; rfl
  ieval (unfold read_hoare rec_hoare)
  iintro %es %Φ ⟨%l,%vs,%he,hv,%hl,hΦ⟩
  obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp (show vs.length = 1 by omega)
  subst es
  iapply sim_gen_rec_Call_external πt _ _ _ [ValNum 0,ValLoc l (),ValNum 1] $$ []
  · iapply rec_fn_intro _ _ getc_prog _ $$ hf
    rw [getc_prog,get?_insert_ne (by decide),get?_empty]
  iintro %h %s hi !>
  cases s
  iapply switch_mod_redirect $$ hs
  iintro ht
  iapply sim_tgt_switch_out γ $$ hγ
  iintro hγ
  iapply sim_src_TExist (h,l)
  iapply sim_gen_spec_bind_bind
  rw [(single_cell _ _).to_eq]
  iapply sim_src_TCallRet
  iapply switch_mod_redirect $$ ht
  iintro hs
  iapply sim_src_switch_out γ $$ hγ
  iintro %a hγ
  iapply rec_gen_waiting_mod_intro_Return
  simp only [ts_all_ex,ts_wand_star]
  iintro %e -
  iapply switch_mod_redirect $$ hs
  iintro ht
  iapply sim_tgt_switch_in_continue γ $$ hγ
  iintro %he hγ !>
  subst a
  iexists e
  imod hγ with hγ
  iintro %r %h' %s %he
  subst e
  iapply sim_gen_spec_bind_bind
  iapply sim_src_TAll
  iintro %z
  iapply sim_gen_spec_bind_bind
  iapply sim_src_TAssume
  iintro %he
  subst h'
  iapply sim_gen_expr_None
  iapply switch_mod_redirect $$ ht
  iintro hs
  iapply sim_src_switch_None γ $$ hγ
  iintro hγ
  imod heapUR_update rec_heap_own (ValNum z) h l v $$ hi hv with ⟨hi,hv⟩
  imodintro
  iexists r,heap_update h l (ValNum z),s
  iframe hi
  isplit
  · ipureintro; rfl
  iapply hΦ
  iexists [z]
  ieval (simp only [List.map_cons,List.map_nil,(single_cell _ _).to_eq])
  iframe hv
  isplit
  · ipureintro; rfl
  iintro %w %hw
  have hzw : ValNum z = w := (List.cons.inj hw).1
  subst w
  iexists ValNum z
  isplit
  · ipureintro; rfl
  iintro %h'' %s -
  cases s
  iapply switch_mod_redirect $$ hs
  iintro ht
  iapply sim_tgt_switch_out γ $$ hγ
  iintro hγ
  iapply sim_gen_spec_bind_bind
  iapply sim_src_TExist h''
  iapply sim_gen_TVis
  simp only [ts_ord_later]
  iapply switch_mod_redirect $$ ht
  iintro hs
  iapply sim_src_switch_out γ $$ hγ
  iintro %e hγ ht
  ieval (unfold getc_spec) at ih
  iapply ih $$ %e hγ hs ht %h'' %()

@[rocq_alias dimsum.examples.iris.rec_src_linking_example.putc_refines]
theorem putc_refines [RecPreGS GF] :
    ⊢ rec_mod.{1} putc_prog ⪯¿¡ spec_mod putc_spec () := by
  iapply sim_io_intro (mt := rec_mod.{1} putc_prog) (ms := spec_mod putc_spec ())
  simp only [spec_mod,rec_mod,rec_init]
  iintro %γ hs ht %e hγ
  imod alloc_spec () with ⟨%g,hσ,-⟩
  letI : SpecGS Unit := g
  let πs : DSHandler (GF := GF) true Src (mtrans Lang) := SPi γ
  let πt := TPi γ
  iapply sim_gen_ctx
  iintro #hc
  let P := iprop(∀ e, Γ_tgt γ (some e) -∗ (πs ⤆ (SRC putc_spec @ πs {{ sim_post () πs }})) -∗
    πt.ds_handler_name ⤳ - -∗ ∀ h s, Rec (Waiting false) h s putc_prog ≈≈> πt)
  ihave h := ord_loeb P $$ hc []
  rotate_left
  · unfold P
    iapply h $$ %e hγ [hs hσ] ht %∅ %initial_label_state
    iapply sim_suspended_mono $$ hs
    iintro hw hv
    iapply sim_gen_expr_elim (Λ := Lang) () putc_spec πs (putc_spec,())
      (spec_equiv_equiv.refl _) $$ hv [hσ] hw
    simp only [spec_mod_lang]
    iexact hσ
  unfold P
  iintro !> #ih %e hγ hs ht %h₀ %s
  cases s
  imod recgs_alloc putc_prog with ⟨%gs,hi,#hf⟩
  letI : RecGS GF := gs
  ihave hstart := sim_tgt_rec_init πt [] h₀ () putc_prog $$ ht hf
  ieval (simp only [expr_fill_nil]) at hstart
  iapply hstart
  iintro %f %vs %h %fn %s -
  cases s
  iapply switch_mod_bupd
  iapply switch_mod_redirect $$ hs
  iintro ht
  iapply sim_tgt_switch_in_continue γ $$ hγ
  iintro %he hγ
  subst e
  imod heapUR_alloc_blocks rec_heap_own (h_blocks h) ∅ LawfulSet.disjoint_empty_right $$ hi with ⟨hi,-⟩
  rw [heap_merge_right_id.right_id,heap_from_blocks_h_blocks]
  conv => rhs; arg -2; unfold putc_spec
  iapply (sim_gen_expr_spec_proper πs (unfold_forever _) rfl).mpr
  iapply sim_gen_spec_bind_bind
  conv => rhs; arg -2; arg -2; unfold TReceive
  iapply sim_gen_spec_bind_bind
  iapply sim_src_TExist ((f,vs),h)
  iapply sim_gen_spec_bind_bind
  iapply sim_gen_TVis
  simp only [ts_ord_later]
  imod hγ with hγ
  iapply sim_gen_spec_bind_ret
  iapply sim_gen_spec_bind_bind
  iapply sim_src_TAssume
  iintro %he
  iapply sim_gen_spec_bind_bind
  iapply sim_src_TAll
  iintro %z
  iapply sim_gen_spec_bind_bind
  iapply sim_src_TAssume
  iintro %hv
  dsimp only at he hv
  subst f vs
  iapply sim_gen_spec_bind_bind
  iapply sim_gen_expr_None
  iapply switch_mod_redirect $$ ht
  iintro hs
  iapply sim_src_switch_None γ $$ hγ
  iintro hγ !>
  iframe hi
  ihave hf' := sim_putc πt $$ []
  · iapply rec_fn_intro _ _ putc_prog _ $$ hf
    exact get?_insert_eq rfl
  ieval (unfold putc_hoare) at hf'
  iapply invoke $$ hf'
  iexists z
  isplit
  · ipureintro; rfl
  ieval (unfold write_hoare rec_hoare)
  iintro %es %Φ ⟨%l,%he,hv,hΦ⟩
  simp only [List.map_cons,List.map_nil,List.length_cons,List.length_nil] at *
  subst es
  iapply sim_gen_rec_Call_external πt _ _ _ [ValNum 0,ValLoc l (),ValNum 1] $$ []
  · iapply rec_fn_intro _ _ putc_prog _ $$ hf
    rw [putc_prog,get?_insert_ne (by decide),get?_empty]
  iintro %h %s hi !>
  cases s
  iapply switch_mod_redirect $$ hs
  iintro ht
  iapply sim_tgt_switch_out γ $$ hγ
  iintro hγ
  iapply sim_src_TExist (h,l)
  iapply sim_gen_spec_bind_bind
  rw [(single_cell _ _).to_eq]
  ihave %hlook := heapUR_lookup rec_heap_own _ _ _ _ $$ hi hv
  iapply sim_src_TAssert _ πs _ _ hlook
  iapply sim_gen_spec_bind_bind
  iapply sim_src_TCallRet
  iapply switch_mod_redirect $$ ht
  iintro hs
  iapply sim_src_switch_out γ $$ hγ
  iintro %a hγ
  iapply rec_gen_waiting_mod_intro_Return
  simp only [ts_all_ex,ts_wand_star]
  iintro %e -
  iapply switch_mod_redirect $$ hs
  iintro ht
  iapply sim_tgt_switch_in_continue γ $$ hγ
  iintro %he hγ !>
  subst a
  iexists e
  imod hγ with hγ
  iintro %r %h' %s %he
  subst e
  iapply sim_gen_spec_bind_bind
  iapply sim_src_TAssume
  iintro %he
  subst h'
  iapply sim_gen_expr_None
  iapply switch_mod_redirect $$ ht
  iintro hs
  iapply sim_src_switch_None γ $$ hγ
  iintro hγ
  imodintro
  iexists r,h,s
  iframe hi
  isplit
  · ipureintro; rfl
  iapply hΦ
  iexists [ValNum z]
  rw [(single_cell _ _).to_eq]
  iframe hv
  isplit
  · ipureintro; rfl
  iintro %w -
  iexists w
  isplit
  · ipureintro; rfl
  iintro %h'' %s -
  cases s
  iapply switch_mod_redirect $$ hs
  iintro ht
  iapply sim_tgt_switch_out γ $$ hγ
  iintro hγ
  iapply sim_gen_spec_bind_bind
  iapply sim_src_TExist (w,h'')
  iapply sim_gen_TVis
  simp only [ts_ord_later]
  iapply switch_mod_redirect $$ ht
  iintro hs
  iapply sim_src_switch_out γ $$ hγ
  iintro %e hγ ht
  ieval (unfold putc_spec) at ih
  iapply ih $$ %e hγ hs ht %h'' %()

@[rocq_alias dimsum.examples.iris.rec_src_linking_example.foo_spec]
def foo_spec : spec rec_event Unit void :=
  Spec.forever (
    Spec.bind (TReceive (fun x : Input => (Incoming,ERCall x.1.1 x.1.2 x.2 ()))) fun x =>
    Spec.bind (TAssume (x.1.1 = ι"foo")) fun _ =>
    Spec.bind (TAssume (x.1.2 = [])) fun _ =>
    Spec.bind (TCallRet ι"getc" [] x.2 ()) fun r =>
    TVis (Outgoing,ERReturn r.1.1 r.1.2 ()))

@[rocq_alias dimsum.examples.iris.rec_src_linking_example.exercise_sel]
def exercise_sel : RecEvent → Prop
  | ERCall .. => False
  | ERReturn .. => True

@[rocq_alias dimsum.examples.iris.rec_src_linking_example.linking_exercise]
def linking_exercise : spec rec_event Unit void :=
  Spec.forever (
    Spec.bind (TExist Input) fun x =>
    Spec.bind (TAssert (x.1.1 = ι"foo")) fun _ =>
    Spec.bind (TVis (Incoming,ERCall x.1.1 x.1.2 x.2 ())) fun _ =>
    Spec.bind (TAssume (x.1.2 = [])) fun _ =>
    Spec.bind (TExist (HeapState × Loc)) fun y =>
    Spec.bind (TCallRetSel ι"read" [ValNum 0,ValLoc y.2 (),ValNum 1] y.1 () exercise_sel) fun r =>
    Spec.bind (TAll Int) fun v =>
    Spec.bind (TAssume (r.1.2 = heap_update y.1 y.2 (ValNum v))) fun _ =>
    Spec.bind (TExist HeapState) fun h => TVis (Outgoing,ERReturn (ValNum v) h ()))

local notation "Source" => rec_link {ι"foo"} {ι"getc"} (spec_mod foo_spec ()) (spec_mod getc_spec ())
local notation "Target" => spec_mod linking_exercise ()
local notation "LPi" γ:max δ:max => link_left_handler (SPi γ) δ
local notation "RPi" γ:max δ:max => link_right_handler (SPi γ) δ
local notation "SLang" g:max => @spec_mod_lang GF rec_event Unit _ g

private theorem ready_spec [SpecGS Unit] (π : DSHandler (GF := GF) true Src (mtrans Lang))
    (t : spec rec_event Unit void) :
    ⊢ spec_state.{0,1} () -∗ π.ds_handler_name ⤳ (t,()) -∗
      π ⤆ (SRC t @ π {{ sim_post () π }}) := by
  iintro hσ hl
  iapply sim_suspended_intro
  iintro %σ hv hw
  ihave ⟨%he,hl⟩ := mstate_var_merge _ _ _ $$ hl hv
  subst σ
  iapply sim_gen_expr_elim (Λ := Lang) () t π (t,()) (spec_equiv_equiv.refl _) $$ hl [hσ] hw
  simp only [spec_mod_lang]
  iexact hσ

@[rocq_alias dimsum.examples.iris.rec_src_linking_example.src_linking_test_refinement]
theorem src_linking_test_refinement [RecPreGS GF] : ⊢ Target ⪯¿¡ Source := by
  iapply sim_io_intro (mt := Target) (ms := Source)
  simp only [rec_link,rec_link_trans,spec_mod]
  iintro %γ hs ht %e hγ
  imod sim_gen_link_alloc_state (spec_trans rec_event Unit) (spec_trans rec_event Unit) with ⟨%δ,hl,hr⟩
  imod alloc_spec () with ⟨%gt,hσ,-⟩
  imod alloc_spec () with ⟨%gl,hσl,-⟩
  imod alloc_spec () with ⟨%gr,hσr,-⟩
  let πs := SPi γ
  let πt := TPi γ
  let πl := LPi γ δ
  let πr := RPi γ δ
  iapply sim_gen_expr_elim (Λ := SLang gt) () linking_exercise πt (linking_exercise,())
    (spec_equiv_equiv.refl _) $$ ht [hσ]
  · simp only [spec_mod_lang]
    iexact hσ
  iapply sim_gen_expr_ctx
  iintro #hc
  let P := iprop(∀ Φ₁ Φ₂ Φ₃ e, Γ_tgt γ (some e) -∗
    (πl ⤆ sim_gen_expr (Λ := SLang gl) πl foo_spec Φ₂) -∗
    (πr ⤆ sim_gen_expr (Λ := SLang gr) πr getc_spec Φ₃) -∗
    (πs ⤆ link_waiting πs δ []) -∗ sim_gen_expr (Λ := SLang gt) πt linking_exercise Φ₁)
  ihave h := ord_loeb P $$ hc []
  rotate_left
  · unfold P
    imod mstate_var_split δ.mnLσl (foo_spec,()) $$ hl with ⟨hl,hl'⟩
    imod mstate_var_split δ.mnLσr (getc_spec,()) $$ hr with ⟨hr,hr'⟩
    rw [← show (LPi γ δ).ds_handler_name = δ.mnLσl from by unfold link_left_handler; rfl,
      ← show (RPi γ δ).ds_handler_name = δ.mnLσr from by unfold link_right_handler; rfl]
    ihave hl := @ready_spec GF _ gl πl foo_spec $$ hσl hl
    ihave hr := @ready_spec GF _ gr πr getc_spec $$ hσr hr
    iapply h $$ %_ %_ %_ %e hγ hl hr
    iapply sim_suspended_mono $$ hs
    iintro hw hv
    iapply sim_gen_rec_link_init_waiting (π := SPi γ) (γ := δ) _ _ _ $$ hl' hr' hv hw
  unfold P
  iintro !> #ih %Φ₁ %Φ₂ %Φ₃ %e hγ hl hr hs
  letI : SpecGS Unit := gt
  conv => rhs; arg -2; unfold linking_exercise
  iapply (sim_gen_expr_spec_proper πt (unfold_forever _) rfl).mpr
  iapply sim_gen_spec_bind_bind
  iapply sim_tgt_TExist
  iintro %x !>
  obtain ⟨⟨f,vs⟩,h⟩ := x
  iapply sim_gen_spec_bind_bind
  iapply sim_tgt_TAssert
  iintro %he !>
  dsimp only at he
  subst f
  iapply sim_gen_spec_bind_bind
  iapply sim_gen_TVis
  imodintro
  iapply switch_mod_redirect $$ hs
  iintro ht
  iapply sim_tgt_switch_in_continue γ $$ hγ
  iintro %he hγ
  subst e
  iapply src_rec_link_waiting_intro_Call
  iexists ι"foo",vs,h,()
  isplit
  · ipureintro
    exact Or.inl (by decide)
  imod hγ with hγ
  imodintro
  iapply rec_link_recv_intro_Call_left (π := SPi γ) (γ := δ) _ _ _ _ _ _ (by decide) $$ hl
  iintro hL
  letI : SpecGS Unit := gl
  conv => rhs; arg -2; unfold foo_spec
  iapply (sim_gen_expr_spec_proper πl (unfold_forever _) rfl).mpr
  iapply sim_gen_spec_bind_bind
  conv => rhs; arg -2; arg -2; unfold TReceive
  iapply sim_gen_spec_bind_bind
  iapply sim_src_TExist ((ι"foo",vs),h)
  iapply sim_gen_spec_bind_bind
  iapply sim_gen_TVis
  simp only [ts_ord_later]
  imod hL with hL
  iapply sim_gen_spec_bind_ret
  iapply sim_gen_spec_bind_bind
  iapply sim_src_TAssume
  iintro -
  iapply sim_gen_spec_bind_bind
  iapply sim_src_TAssume
  iintro %hvs
  dsimp only at hvs
  subst vs
  iapply sim_gen_spec_bind_bind
  iapply sim_gen_expr_None
  iapply link_left_handler_None πs δ $$ hL
  iapply switch_mod_redirect $$ ht
  iintro hs
  iapply sim_src_switch_None γ $$ hγ
  iintro hγ
  letI : SpecGS Unit := gt
  iapply sim_gen_spec_bind_bind
  iapply sim_tgt_TAssume _ πt _ _ rfl
  imodintro
  iapply sim_gen_spec_bind_bind
  iapply sim_tgt_TExist
  iintro %y !>
  obtain ⟨h',l⟩ := y
  iapply sim_gen_spec_bind_bind
  iapply sim_tgt_TCallRetSel
  iapply switch_mod_redirect $$ hs
  iintro ht
  iapply sim_tgt_switch_out γ $$ hγ
  iintro hγ hL
  letI : SpecGS Unit := gl
  iapply sim_src_TCallRet
  iapply switch_mod_redirect $$ hr
  iintro hl
  iapply rec_link_left_handler_Call_right (π := SPi γ) (γ := δ) _ _ _ _ _ _ (by decide) (by decide) $$ hL
  iintro hL
  letI : SpecGS Unit := gr
  conv => rhs; arg -2; unfold getc_spec
  iapply (sim_gen_expr_spec_proper πr (unfold_forever _) rfl).mpr
  iapply sim_gen_spec_bind_bind
  conv => rhs; arg -2; arg -2; unfold TReceive
  iapply sim_gen_spec_bind_bind
  iapply sim_src_TExist ((ι"getc",[]),h)
  iapply sim_gen_spec_bind_bind
  iapply sim_gen_TVis
  simp only [ts_ord_later]
  imod hL with hL
  iapply sim_gen_spec_bind_ret
  iapply sim_gen_spec_bind_bind
  iapply sim_src_TAssume
  iintro -
  iapply sim_gen_spec_bind_bind
  iapply sim_src_TAssume
  iintro -
  iapply sim_gen_spec_bind_bind
  iapply sim_src_TExist (h',l)
  iapply sim_gen_spec_bind_bind
  iapply sim_src_TCallRet
  iintro hr
  iapply rec_link_right_handler_Call_external (π := SPi γ) (γ := δ) _ _ _ _ _ (by decide) (by decide) $$ hL
  iintro hs
  iapply sim_src_switch_out γ $$ hγ [hl hr hs] ht
  iintro %e' hγ %a %hsel
  iapply switch_mod_redirect $$ hs
  iintro ht
  iapply sim_tgt_switch_in_continue γ $$ hγ
  iintro %he hγ
  subst a
  cases e' with
  | ERCall => exact False.elim hsel
  | ERReturn v h'' s =>
    cases s
    iapply src_rec_link_waiting_intro_Return
    iexists v,h'',()
    imod hγ with hγ
    imodintro
    iapply rec_link_recv_intro_Return_right (π := SPi γ) (γ := δ) $$ hr
    iintro hL !>
    iexists ERReturn v h'' ()
    imod hL with hL
    iintro %w %h₁ %s %he
    cases he
    iapply sim_gen_spec_bind_bind
    iapply sim_src_TAll
    iintro %z
    iapply sim_gen_spec_bind_bind
    iapply sim_src_TAssume
    iintro %he
    dsimp only at he
    subst h''
    iapply sim_gen_spec_bind_bind
    iapply sim_gen_expr_None
    iapply link_right_handler_None πs δ $$ hL
    iapply switch_mod_redirect $$ ht
    iintro hs
    iapply sim_src_switch_None γ $$ hγ
    iintro hγ
    iexists v,heap_update h' l (ValNum z),()
    isplit
    · ipureintro; rfl
    letI : SpecGS Unit := gt
    iapply sim_gen_spec_bind_bind
    iapply sim_tgt_TAll z
    imodintro
    iapply sim_gen_spec_bind_bind
    iapply sim_tgt_TAssume _ πt _ _ rfl
    imodintro
    iapply sim_gen_spec_bind_bind
    iapply sim_tgt_TExist
    iintro %h₂ !>
    iapply sim_gen_TVis
    imodintro
    iapply switch_mod_redirect $$ hs
    iintro ht
    iapply sim_tgt_switch_out γ $$ hγ
    iintro hγ hL
    letI : SpecGS Unit := gr
    iapply sim_src_TExist h₂
    iapply sim_gen_TVis
    simp only [ts_ord_later]
    iapply switch_mod_redirect $$ hl
    iintro hr
    iapply rec_link_right_handler_Return_left (π := SPi γ) (γ := δ) $$ hL
    iintro hL !>
    iexists ERReturn (ValNum z) h₂ ()
    imod hL with hL
    iintro %w %h₃ %s %he
    cases he
    letI : SpecGS Unit := gl
    iapply sim_gen_TVis
    simp only [ts_ord_later]
    iintro hl
    iapply rec_link_left_handler_Return_external (π := SPi γ) (γ := δ) $$ hL
    iapply switch_mod_redirect $$ ht
    iintro hs
    iapply sim_src_switch_out γ $$ hγ
    iintro %e hγ
    ieval (unfold foo_spec getc_spec linking_exercise) at ih
    iapply ih $$ %Φ₁ %Φ₂ %Φ₃ %e hγ hl hr hs

end Playground

end RecSrcLinkingExample

end

end DimSum.Examples
