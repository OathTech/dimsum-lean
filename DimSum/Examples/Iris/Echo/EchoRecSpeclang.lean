/-
DimSum, dimsum_examples/iris/echo/echo_rec_speclang.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.Iris.Spec
public import DimSum.Examples.Iris.Rec
public import DimSum.Examples.Iris.Echo.EchoProgs

/-! Echo in Rec, with a choice of linked putc implementations, against Spec. -/

@[expose] public section

namespace DimSum.Examples

noncomputable section
namespace EchoRecSpeclang

open Iris Iris.Std Iris.ORA Iris.BI Iris.BI.BIBase Iris.Std.PartialMap
  Iris.Std.LawfulPartialMap Iris.Std.LawfulFiniteMap Iris.Std.LawfulFiniteSet
  BigSepL BigSepL2 BigSepM BigSepM2 BigSepS DimSum.IrisAdapter
open scoped DimSum.Hotpot
local stepindex Nat
attribute [local instance] default_rec_label_params
local prefix:max "ι" => Ident.ofString

local notation "Bufs" => List Int × List Int

@[rocq_alias dimsum.examples.iris.echo.echo_rec_speclang.linked_prog]
def linked_prog : GMap Ident FnDef := (echo_prog ∪ₘ getc_prog) ∪ₘ putc_prog

section Refinements
variable {GF : BundledGFunctors.{2,2,2}} [DimsumGS GF]
local bi (IProp GF)

private theorem alloc_spec {S : Type} [Inhabited S] (s : S) :
    ⊢ |==> ∃ g : SpecGS S, @spec_state.{0,1} S GF g _ s ∗ @spec_state.{0,1} S GF g _ s := by
  imod mstate_var_alloc (ULift.{1} S) with ⟨%γ,h⟩
  imod mstate_var_split γ (.up s) $$ h with ⟨hl,hr⟩
  imodintro
  iexists (⟨⟨γ.mname_gname⟩⟩ : SpecGS S)
  simp only [spec_state,MName.up]
  iframe

private theorem unfold_suspended {S : Type} (π : DSHandler GF true Src (spec_trans rec_event S))
    {A : Type} (body : (A → IProp GF) → A → IProp GF) (a : A) :
    (π ⤆ bi_loop body a) ⊢ π ⤆ body (bi_loop body) a := by
  iintro hs
  iapply sim_suspended_mono $$ hs
  iapply bi_loop_unfold

private theorem echo_coind {m : ModTrans.{1,0} rec_event} (π : DSHandler GF true Src m)
    {A : Type} (a : A) (P : IProp GF) (body : (A → IProp GF) → A → IProp GF)
    (target : (Unit → IProp GF) → Unit → IProp GF) :
    ⊢ ord_later_ctx -∗
      (□ ∀ u Φ, ▷ₒ (∀ x, (P ∗ (π ⤆ bi_loop body a)) -∗ Φ x) -∗
        (P ∗ (π ⤆ bi_loop body a)) -∗ target Φ u) -∗
      (π ⤆ bi_loop body a) -∗ P -∗ bi_loop target () := by
  iintro #hc #h hs hp
  iapply bi_loop_coind (fun _ => iprop(P ∗ (π ⤆ bi_loop body a))) target $$ hc h %()
  iframe

variable [RecGS GF]
local notation "RecLang" => rec_mod_lang (GF := GF)
local notation "SpecLang" S:max => spec_mod_lang (GF := GF) rec_event S
local notation "SPi" γ:max => sim_src_handler (GF := GF) γ
local notation "TPi" γ:max => sim_tgt_handler (GF := GF) γ

private theorem invoke {A : Type} (π : DSHandler GF true Tgt (mtrans RecLang))
    (f : Ident) (P : List RecExpr → (A → IProp GF) → IProp GF) (Q : A → RecVal → IProp GF)
    (es : List RecExpr) (Φ : RecExpr → IProp GF) :
    ⊢ rec_hoare π f P Q -∗
      P es (fun a => iprop(∀ v, Q a v -∗ Φ (Val v))) -∗
      TGT (Call (Val (ValFn f)) es) @ π {{ Φ }} := by
  unfold rec_hoare
  iintro h
  iapply h

local notation "Source" => spec_mod echo_rw_spec_prog ()

@[rocq_alias dimsum.examples.iris.echo.echo_rec_speclang.full_rec_refines_echo_rw]
theorem full_rec_refines_echo_rw :
    ⊢ rec_state_interp (rec_init.{1} linked_prog) none -∗ rec_mod.{1} linked_prog ⪯¿¡ Source := by
  simp only [rec_state_interp,rec_init]
  iintro ⟨#hf,hi⟩
  letI : Inhabited (Source).m_trans.m_state := ⟨(Source).m_init⟩
  letI : Inhabited (rec_mod.{1} linked_prog).m_trans.m_state := ⟨(rec_mod linked_prog).m_init⟩
  iapply sim_io_intro
  simp only [spec_mod,rec_mod,rec_init]
  iintro %γ hs ht %e hγ
  imod alloc_spec () with ⟨%g,hσ,hσ'⟩
  letI : SpecGS Unit := g
  ihave hstart := sim_tgt_rec_init (TPi γ) [] ∅ initial_label_state linked_prog $$ ht hf
  ieval (simp only [expr_fill_nil]) at hstart
  iapply hstart
  iintro %f %vs %h %fn %s -
  cases s
  iapply switch_mod_redirect $$ hs
  iintro ht
  iapply sim_tgt_switch_in γ $$ hγ
  iintro %he hγ hst
  subst e
  iapply sim_gen_expr_elim (Λ := SpecLang Unit) () echo_rw_spec_prog (SPi γ) (echo_rw_spec_prog,())
    (spec_equiv_equiv.refl _) $$ hst [hσ]
  · simp only [spec_mod_lang]
    iexact hσ
  iapply sim_echo_rw_spec_prog rec_heap_own (SPi γ) $$ hσ'
  iexists f,vs,h
  iapply switch_mod_redirect $$ ht
  iintro hs
  iapply switch_mod_bupd
  iapply sim_src_switch_in γ $$ hγ
  iintro hγ
  imod heapUR_alloc_blocks rec_heap_own (h_blocks h) ∅ LawfulSet.disjoint_empty_right $$ hi with ⟨hi,-⟩
  rw [heap_merge_right_id.right_id,heap_from_blocks_h_blocks]
  imodintro
  iframe hi
  iapply sim_gen_expr_None
  iapply switch_mod_redirect $$ hs
  iintro ht
  iapply sim_tgt_switch_None γ none $$ hγ
  iintro hγ %he %hv
  subst f vs
  iapply switch_mod_redirect $$ ht
  iintro hs
  iapply sim_src_switch_None γ $$ hγ
  iintro hγ
  iapply sim_gen_expr_ctx
  iintro #hc
  ihave he := sim_echo (TPi γ) $$ []
  · iapply rec_fn_intro _ _ linked_prog _ $$ hf
    simp only [linked_prog,echo_prog,getc_prog,putc_prog,lookup_union,get?_insert,ite_true]
    rfl
  ieval (unfold echo_hoare) at he
  iapply invoke $$ he
  isplit
  · ipureintro; rfl
  iapply echo_coind (SPi γ) () (Γ_tgt γ none) _ _ $$ hc [] hs hγ
  iintro !> %u %Φ hloop ⟨hγ,hs⟩
  ihave hs := unfold_suspended (SPi γ) _ () $$ hs
  ihave hg := sim_getc (TPi γ) $$ []
  · iapply rec_fn_intro _ _ linked_prog _ $$ hf
    simp only [linked_prog,echo_prog,getc_prog,putc_prog,lookup_union,get?_insert,ite_true]
    rfl
  ieval (unfold getc_hoare) at hg
  iapply rec_hoare_wand $$ hg
  iintro %Φ₁ %es ⟨%he,hΦ₁⟩
  subst es
  isplit
  · ipureintro; rfl
  ieval (unfold read_hoare rec_hoare)
  iintro %es %Φr ⟨%l,%vs,%he,hvs,%hl,hΦr⟩
  subst es
  iapply sim_gen_rec_Call_external (TPi γ) _ _ _ [ValNum 0,ValLoc l (),ValNum 1] $$ []
  · iapply rec_fn_intro _ _ linked_prog _ $$ hf
    simp only [linked_prog,echo_prog,getc_prog,putc_prog,lookup_union,get?_insert]
    rfl
  iintro %h %s hi !>
  cases s
  iapply switch_mod_redirect $$ hs
  iintro ht
  iapply sim_tgt_switch_out γ $$ hγ
  iintro hγ
  iexists l, (1 : Nat), h, vs
  iframe hi hvs
  isplit
  · ipureintro; omega
  iapply switch_mod_redirect $$ ht
  iintro hs
  iapply sim_src_switch_out γ $$ hγ
  iintro %a hγ
  iapply rec_gen_waiting_mod_intro_Return
  simp only [ts_all_ex,ts_wand_star]
  iintro %e -
  iapply switch_mod_redirect $$ hs
  iintro ht
  iapply sim_tgt_switch_in γ $$ hγ
  iintro %he hγ
  subst a
  iexists e
  iapply switch_mod_redirect $$ ht
  iintro hs
  iapply sim_src_switch_in γ $$ hγ
  iintro hγ
  iapply switch_mod_redirect $$ hs
  iintro ht
  iapply sim_tgt_switch_None γ none $$ hγ
  iintro hγ
  iintro %ret %zs %h' %he %hzs hi hzs'
  subst e
  iapply switch_mod_redirect $$ ht
  iintro hs
  iapply sim_src_switch_None γ $$ hγ
  iintro hγ
  iexists ret,h',()
  iframe hi
  isplit
  · ipureintro; rfl
  iapply hΦr
  iexists zs
  iframe hzs'
  isplit
  · ipureintro; omega
  iintro %v %hev
  iapply hΦ₁
  ihave hp := sim_putc (TPi γ) $$ []
  · iapply rec_fn_intro _ _ linked_prog _ $$ hf
    simp only [linked_prog,echo_prog,getc_prog,putc_prog,lookup_union,get?_insert,ite_true]
    rfl
  ieval (unfold putc_hoare) at hp
  iapply rec_hoare_wand $$ hp
  iintro %Φ₂ %es ⟨%he,hΦ₂⟩
  subst es
  obtain ⟨z,rfl⟩ := List.length_eq_one_iff.mp hzs.symm
  have hv : ValNum z = v := List.cons.inj hev |>.1
  subst v
  iexists z
  isplit
  · ipureintro; rfl
  unfold write_hoare rec_hoare
  iintro %es %Φw ⟨%l',%he,hvs,hΦw⟩
  subst es
  simp only [List.length_cons,List.length_nil,Nat.zero_add,List.map_cons,List.map_nil]
  iapply sim_gen_rec_Call_external (TPi γ) _ _ _ [ValNum 0,ValLoc l' (),ValNum 1] $$ []
  · iapply rec_fn_intro _ _ linked_prog _ $$ hf
    simp only [linked_prog,echo_prog,getc_prog,putc_prog,lookup_union,get?_insert]
    rfl
  iintro %h %s hi !>
  cases s
  iapply switch_mod_redirect $$ hs
  iintro ht
  iapply sim_tgt_switch_out γ $$ hγ
  iintro hγ
  iexists h,l'
  iframe hi hvs
  iapply switch_mod_redirect $$ ht
  iintro hs
  iapply sim_src_switch_out γ $$ hγ
  iintro %a hγ
  iapply rec_gen_waiting_mod_intro_Return
  simp only [ts_all_ex,ts_wand_star]
  iintro %e -
  iapply switch_mod_redirect $$ hs
  iintro ht
  iapply sim_tgt_switch_in γ $$ hγ
  iintro %he hγ
  subst a
  iexists e
  iapply switch_mod_redirect $$ ht
  iintro hs
  iapply sim_src_switch_in γ $$ hγ
  iintro hγ
  iapply switch_mod_redirect $$ hs
  iintro ht
  iapply sim_tgt_switch_None γ none $$ hγ
  iintro hγ
  iintro %w %h' %he hi hvs
  subst e
  iapply switch_mod_redirect $$ ht
  iintro hs
  iapply sim_src_switch_None γ $$ hγ
  iintro hγ
  iexists w,h',()
  iframe hi
  isplit
  · ipureintro; rfl
  iapply hΦw
  iexists [ValNum z]
  iframe hvs
  isplit
  · ipureintro; rfl
  iintro %v -
  iapply hΦ₂
  iapply hloop
  iframe

@[rocq_alias dimsum.examples.iris.echo.echo_rec_speclang.small_linked_prog]
def small_linked_prog : GMap Ident FnDef := echo_prog ∪ₘ getc_prog

local notation "Lefts" => (({ι"echo"} ∪ {ι"getc"}) : GSet Ident)
local notation "Rights" => ({ι"putc"} : GSet Ident)
local notation "LPi" γ:max δ:max => link_left_handler (TPi γ) δ
local notation "RPi" γ:max δ:max => link_right_handler (TPi γ) δ

local instance : Inhabited rec_trans.{1}.m_state := ⟨rec_init small_linked_prog⟩

omit [DimsumGS GF] in
private theorem single_cell (l : Loc) (v : RecVal) :
    ([∗map] k ↦ w ∈ array l [v], k ↦ w) ⊣⊢ l ↦ v := by
  rw [array_singleton]
  exact bigSepM_singleton

private theorem ready_rec (π : DSHandler GF true Tgt (mtrans RecLang)) :
    ⊢ rec_fn_auth small_linked_prog -∗ π.ds_handler_name ⤳ rec_init small_linked_prog -∗
      π ⤆ (∀ f vs h fn ς, f ↪ some fn ~[(¿ERCall f vs h ς) @ π]~> rec_inv h ∗
        WP (Call (Val (ValFn f)) (vs.map Val)) @ π {{ e', ∃ v, ⌜e' = Val v⌝ ∗
          ∀ h' ς', rec_inv h' ~[(¡ERReturn v h' ς') @ π]~>
            π.ds_handler_name ⤳ - -∗ Rec (Waiting false) h' ς' small_linked_prog ≈≈> π }}) := by
  iintro #hf hl
  iapply sim_suspended_intro
  iintro %σ hv hk
  ihave ⟨%he,hl⟩ := mstate_var_merge _ _ _ $$ hl hv
  subst σ
  ihave hs := sim_tgt_rec_init π [] ∅ initial_label_state small_linked_prog $$ hl hf
  simp only [expr_fill_nil,rec_init]
  iapply hs $$ hk

abbrev smallLinkedModule : Module.{1,0} rec_event := rec_mod small_linked_prog
local notation "Target" => rec_link Lefts Rights smallLinkedModule (spec_mod putc_spec_prog ())

@[rocq_alias dimsum.examples.iris.echo.echo_rec_speclang.echo_linked_putc_refines_echo_rw]
theorem echo_linked_putc_refines_echo_rw :
    ⊢ rec_state_interp (rec_init.{1} small_linked_prog) none -∗ Target ⪯¿¡ Source := by
  simp only [rec_state_interp,rec_init]
  iintro ⟨#hf,hi⟩
  letI : Inhabited (Source).m_trans.m_state := ⟨(Source).m_init⟩
  letI : Inhabited (Target).m_trans.m_state := ⟨(Target).m_init⟩
  letI : Inhabited (spec_trans rec_event Unit).m_state := ⟨(putc_spec_prog,())⟩
  iapply sim_io_intro
  simp only [rec_link,rec_link_trans,smallLinkedModule,spec_mod,rec_mod]
  iintro %γ hs ht %e hγ
  imod sim_gen_link_alloc_state rec_trans (spec_trans rec_event Unit) with ⟨%δ,hl,hr⟩
  imod alloc_spec () with ⟨%g,hσ,hσ'⟩
  letI : SpecGS Unit := g
  imod mstate_var_split δ.mnLσl (rec_init small_linked_prog) $$ hl with ⟨hl,hl'⟩
  imod mstate_var_split δ.mnLσr (putc_spec_prog,()) $$ hr with ⟨hr,hr'⟩
  let πl := link_left_handler (TPi γ) δ
  let πr := link_right_handler (TPi γ) δ
  rw [← show (LPi γ δ).ds_handler_name = δ.mnLσl from by unfold link_left_handler; rfl,
    ← show (RPi γ δ).ds_handler_name = δ.mnLσr from by unfold link_right_handler; rfl]
  iapply sim_gen_rec_link_init (π := TPi γ) (γ := δ) _ _ $$ hl hr ht
  simp only [ts_all_ex,ts_wand_star]
  iintro %f %vs %h %s -
  cases s
  iapply switch_mod_redirect $$ hs
  iintro ht
  iapply sim_tgt_switch_in_continue γ $$ hγ
  iintro %he hγ hst
  subst e
  iapply sim_gen_expr_elim (Λ := SpecLang Unit) () echo_rw_spec_prog (SPi γ) (echo_rw_spec_prog,())
    (spec_equiv_equiv.refl _) $$ hst [hσ]
  · simp only [spec_mod_lang]
    iexact hσ
  iapply sim_echo_rw_spec_prog rec_heap_own (SPi γ) $$ hσ'
  iexists f,vs,h
  imod hγ with hγ
  iintro %he %hv
  subst f vs
  iapply switch_mod_redirect $$ ht
  iintro hs
  iapply sim_src_switch_None γ $$ hγ
  iintro hγ !>
  ihave hl := ready_rec πl $$ hf hl'
  iapply rec_link_recv_intro_Call_left (π := TPi γ) (γ := δ) _ _ _ _ _ _ (by decide) $$ hl
  iintro hL %f %vs %h' %fn %s -
  cases s
  iapply switch_mod_bupd
  imod hL with hL
  iintro %he
  cases he
  imod heapUR_alloc_blocks rec_heap_own (h_blocks h) ∅ LawfulSet.disjoint_empty_right $$ hi with ⟨hi,-⟩
  rw [heap_merge_right_id.right_id,heap_from_blocks_h_blocks]
  imodintro
  iframe hi
  iapply sim_gen_expr_ctx
  iintro #hc
  ihave he := sim_echo πl $$ []
  · iapply rec_fn_intro _ _ small_linked_prog _ $$ hf
    simp only [small_linked_prog,echo_prog,getc_prog,lookup_union,get?_insert,ite_true]
    rfl
  ieval (unfold echo_hoare) at he
  iapply invoke $$ he
  isplit
  · ipureintro; rfl
  ihave hr : (πr ⤆ putc_loop rec_heap_own πr ()) $$ [hr']
  · iapply sim_suspended_intro
    iintro %σ hv h
    ihave ⟨%he,hr⟩ := mstate_var_merge _ _ _ $$ hr' hv
    subst σ
    imod alloc_spec () with ⟨%gt,hσ,hσ'⟩
    letI : SpecGS Unit := gt
    iapply sim_gen_expr_elim (Λ := SpecLang Unit) () putc_spec_prog πr (putc_spec_prog,())
      (spec_equiv_equiv.refl _) $$ hr [hσ]
    · simp only [spec_mod_lang]
      iexact hσ
    iapply sim_putc_spec_prog rec_heap_own gt πr $$ hσ' h
  iapply echo_coind (SPi γ) ()
    (iprop(Γ_tgt γ none ∗ Γ_link_in (TPi γ) [none] ∗ (πr ⤆ putc_loop rec_heap_own πr ())))
    _ _ $$ hc [] hs [hγ hL hr]
  rotate_left
  · iframe
  iintro !> %u %Φ hloop ⟨⟨hγ,hL,hr⟩,hs⟩
  ihave hg := sim_getc πl $$ []
  · iapply rec_fn_intro _ _ small_linked_prog _ $$ hf
    simp only [small_linked_prog,echo_prog,getc_prog,lookup_union,get?_insert,ite_true]
    rfl
  ieval (unfold getc_hoare) at hg
  iapply rec_hoare_wand $$ hg
  iintro %Φ₁ %es ⟨%he,hΦ₁⟩
  subst es
  isplit
  · ipureintro; rfl
  unfold read_hoare rec_hoare
  iintro %es %Φr ⟨%l,%vs,%he,hvs,%hl,hΦr⟩
  subst es
  iapply sim_gen_rec_Call_external πl _ _ _ [ValNum 0,ValLoc l (),ValNum 1] $$ []
  · iapply rec_fn_intro _ _ small_linked_prog _ $$ hf
    simp only [small_linked_prog,echo_prog,getc_prog,lookup_union,get?_insert]
    rfl
  iintro %h %s hi !>
  cases s
  iintro hl
  iapply rec_link_left_handler_Call_external (π := TPi γ) (γ := δ) _ _ _ _ _ (by decide) (by decide) $$ hL
  iapply switch_mod_redirect $$ hs
  iintro ht
  iapply sim_tgt_switch_out γ $$ hγ
  iintro hγ
  iapply bi_loop_unfold
  iexists l, (1 : Nat), h, vs
  iframe hi hvs
  isplit
  · ipureintro; omega
  iapply switch_mod_redirect $$ ht
  iintro hs
  iapply sim_src_switch_out γ $$ hγ
  iintro %a hγ
  iapply tgt_rec_link_waiting_intro_Return
  iintro %e
  iapply switch_mod_redirect $$ hs
  iintro ht
  iapply sim_tgt_switch_in_continue γ $$ hγ
  iintro %he hγ
  subst a
  iexists e
  imod hγ with hγ
  iintro %ret %zs %h' %he %hzs hi hzs'
  subst e
  iapply switch_mod_redirect $$ ht
  iintro hs
  iapply sim_src_switch_None γ $$ hγ
  iintro hγ !>
  iexists ret,h',()
  isplit
  · ipureintro; rfl
  iapply rec_link_recv_intro_Return_left (π := TPi γ) (γ := δ) $$ hl
  iintro hL
  iapply rec_gen_waiting_mod_intro_Return
  simp only [ts_all_ex,ts_wand_star]
  iintro %e -
  imod hL with hL
  iintro %he !>
  subst e
  iexists ret,h',()
  iframe hi
  isplit
  · ipureintro; rfl
  iapply hΦr
  iexists zs
  iframe hzs'
  isplit
  · ipureintro; omega
  iintro %v %hev
  iapply hΦ₁
  obtain ⟨z,rfl⟩ := List.length_eq_one_iff.mp hzs.symm
  have hv : ValNum z = v := List.cons.inj hev |>.1
  subst v
  iintro %es %Φ₃ ⟨%he,hΦ₃⟩
  subst es
  iapply sim_gen_rec_Call_external πl _ _ _ [ValNum z] $$ []
  · iapply rec_fn_intro _ _ small_linked_prog _ $$ hf
    simp only [small_linked_prog,echo_prog,getc_prog,lookup_union,get?_insert]
    rfl
  iintro %h %s hi !>
  cases s
  iapply switch_mod_redirect $$ hr
  iintro hl
  iapply rec_link_left_handler_Call_right (π := TPi γ) (γ := δ) _ _ _ _ _ _ (by decide) (by decide) $$ hL
  iintro hL
  unfold putc_loop
  iapply bi_loop_unfold
  iintro %f %vs %h'
  imod hL with hL
  iintro %he
  cases he
  iexists z
  iframe hi
  isplit
  · ipureintro; rfl
  isplit
  · ipureintro; rfl
  iintro %l %h' hi hpt hr
  iapply rec_link_right_handler_Call_external (π := TPi γ) (γ := δ) _ _ _ _ _ (by decide) (by decide) $$ hL
  iapply switch_mod_redirect $$ hs
  iintro ht
  iapply sim_tgt_switch_out γ $$ hγ
  iintro hγ
  iexists h',l
  iframe hi
  simp only [List.map_cons,List.map_nil,(single_cell _ _).to_eq]
  iframe hpt
  iapply switch_mod_redirect $$ ht
  iintro hs
  iapply sim_src_switch_out γ $$ hγ
  iintro %a hγ
  iapply tgt_rec_link_waiting_intro_Return
  iintro %e
  iapply switch_mod_redirect $$ hs
  iintro ht
  iapply sim_tgt_switch_in_continue γ $$ hγ
  iintro %he hγ
  subst a
  iexists e
  imod hγ with hγ
  iintro %w %h'' %he hi hpt
  subst e
  iapply switch_mod_redirect $$ ht
  iintro hs
  iapply sim_src_switch_None γ $$ hγ
  iintro hγ !>
  iexists w,h'',()
  isplit
  · ipureintro; rfl
  iapply rec_link_recv_intro_Return_right (π := TPi γ) (γ := δ) $$ hr
  iintro hL %e
  imod hL with hL
  iintro %he
  subst e
  iexists w,h''
  iframe hi hpt
  isplit
  · ipureintro; rfl
  iintro %h₃ hi
  iapply switch_mod_redirect $$ hl
  iintro hr
  iapply rec_link_right_handler_Return_left (π := TPi γ) (γ := δ) $$ hL
  iintro hL
  iapply rec_gen_waiting_mod_intro_Return
  simp only [ts_all_ex,ts_wand_star]
  iintro %e -
  imod hL with hL
  iintro %he !>
  subst e
  iexists ValNum 0,h₃,()
  iframe hi
  isplit
  · ipureintro; rfl
  iapply hΦ₃
  iapply hloop
  iframe

local notation "BufSource" => spec_mod echo_rw_buf_spec_prog ([],[])
local notation "BufTarget" => rec_link Lefts Rights smallLinkedModule (spec_mod putc_buf_spec_prog [])

@[rocq_alias dimsum.examples.iris.echo.echo_rec_speclang.echo_linked_putc_buf_refines_echo_rw_buf]
theorem echo_linked_putc_buf_refines_echo_rw_buf :
    ⊢ rec_state_interp (rec_init.{1} small_linked_prog) none -∗ BufTarget ⪯¿¡ BufSource := by
  simp only [rec_state_interp,rec_init]
  iintro ⟨#hf,hi⟩
  letI : Inhabited (BufSource).m_trans.m_state := ⟨(BufSource).m_init⟩
  letI : Inhabited (BufTarget).m_trans.m_state := ⟨(BufTarget).m_init⟩
  letI : Inhabited (spec_trans rec_event (List Int)).m_state := ⟨(putc_buf_spec_prog,[])⟩
  iapply sim_io_intro
  simp only [rec_link,rec_link_trans,smallLinkedModule,spec_mod,rec_mod]
  iintro %γ hs ht %e hγ
  imod sim_gen_link_alloc_state rec_trans (spec_trans rec_event (List Int)) with ⟨%δ,hl,hr⟩
  imod alloc_spec (([],[]) : Bufs) with ⟨%g,hσ,hσ'⟩
  letI : SpecGS Bufs := g
  imod mstate_var_split δ.mnLσl (rec_init small_linked_prog) $$ hl with ⟨hl,hl'⟩
  imod mstate_var_split δ.mnLσr (putc_buf_spec_prog,[]) $$ hr with ⟨hr,hr'⟩
  let πl := link_left_handler (TPi γ) δ
  let πr := link_right_handler (TPi γ) δ
  rw [← show (LPi γ δ).ds_handler_name = δ.mnLσl from by unfold link_left_handler; rfl,
    ← show (RPi γ δ).ds_handler_name = δ.mnLσr from by unfold link_right_handler; rfl]
  iapply sim_gen_rec_link_init (π := TPi γ) (γ := δ) _ _ $$ hl hr ht
  simp only [ts_all_ex,ts_wand_star]
  iintro %f %vs %h %s -
  cases s
  iapply switch_mod_redirect $$ hs
  iintro ht
  iapply sim_tgt_switch_in_continue γ $$ hγ
  iintro %he hγ hst
  subst e
  iapply sim_gen_expr_elim (Λ := SpecLang Bufs) () echo_rw_buf_spec_prog (SPi γ) (echo_rw_buf_spec_prog,([],[]))
    (spec_equiv_equiv.refl _) $$ hst [hσ]
  · simp only [spec_mod_lang]
    iexact hσ
  iapply sim_echo_rw_buf_spec_prog rec_heap_own (SPi γ) $$ hσ'
  iexists f,vs,h
  imod hγ with hγ
  iintro %he %hv
  subst f vs
  iapply switch_mod_redirect $$ ht
  iintro hs
  iapply sim_src_switch_None γ $$ hγ
  iintro hγ !>
  ihave hl := ready_rec πl $$ hf hl'
  iapply rec_link_recv_intro_Call_left (π := TPi γ) (γ := δ) _ _ _ _ _ _ (by decide) $$ hl
  iintro hL %f %vs %h' %fn %s -
  cases s
  iapply switch_mod_bupd
  imod hL with hL
  iintro %he
  cases he
  imod heapUR_alloc_blocks rec_heap_own (h_blocks h) ∅ LawfulSet.disjoint_empty_right $$ hi with ⟨hi,-⟩
  rw [heap_merge_right_id.right_id,heap_from_blocks_h_blocks]
  imodintro
  iframe hi
  iapply sim_gen_expr_ctx
  iintro #hc
  ihave he := sim_echo πl $$ []
  · iapply rec_fn_intro _ _ small_linked_prog _ $$ hf
    simp only [small_linked_prog,echo_prog,getc_prog,lookup_union,get?_insert,ite_true]
    rfl
  ieval (unfold echo_hoare) at he
  iapply invoke $$ he
  isplit
  · ipureintro; rfl
  ihave hr : (πr ⤆ putc_buf_loop rec_heap_own πr []) $$ [hr']
  · iapply sim_suspended_intro
    iintro %σ hv h
    ihave ⟨%he,hr⟩ := mstate_var_merge _ _ _ $$ hr' hv
    subst σ
    imod alloc_spec ([] : List Int) with ⟨%gt,hσ,hσ'⟩
    letI : SpecGS (List Int) := gt
    iapply sim_gen_expr_elim (Λ := SpecLang (List Int)) () putc_buf_spec_prog πr (putc_buf_spec_prog,[])
      (spec_equiv_equiv.refl _) $$ hr [hσ]
    · simp only [spec_mod_lang]
      iexact hσ
    iapply sim_putc_buf_spec_prog gt πr _ rec_heap_own $$ hσ' h
  let inv (_ : Unit) := iprop(∃ rb wb pbuf : List Int,
    Γ_tgt γ none ∗ Γ_link_in (TPi γ) [none] ∗ ⌜rb = pbuf ++ wb⌝ ∗
    (πr ⤆ putc_buf_loop rec_heap_own πr pbuf) ∗
    (SPi γ ⤆ echo_rw_buf_loop rec_heap_own (SPi γ) (rb,wb)))
  iapply bi_loop_coind inv _ $$ hc [] %() [hγ hL hr hs]
  rotate_left
  · unfold inv
    iexists [],[],[]
    iframe
    ipureintro; rfl
  unfold inv
  iintro !> %u %Φ hloop ⟨%rb,%wb,%pbuf,hγ,hL,%he,hr,hs⟩
  subst rb
  ihave hg := sim_getc πl $$ []
  · iapply rec_fn_intro _ _ small_linked_prog _ $$ hf
    simp only [small_linked_prog,echo_prog,getc_prog,lookup_union,get?_insert,ite_true]
    rfl
  ieval (unfold getc_hoare) at hg
  iapply rec_hoare_wand $$ hg
  iintro %Φ₁ %es ⟨%he,hΦ₁⟩
  subst es
  isplit
  · ipureintro; rfl
  unfold read_hoare rec_hoare
  iintro %es %Φr ⟨%l,%vs,%he,hvs,%hl,hΦr⟩
  subst es
  iapply sim_gen_rec_Call_external πl _ _ _ [ValNum 0,ValLoc l (),ValNum 1] $$ []
  · iapply rec_fn_intro _ _ small_linked_prog _ $$ hf
    simp only [small_linked_prog,echo_prog,getc_prog,lookup_union,get?_insert]
    rfl
  iintro %h %s hi !>
  cases s
  iintro hl
  iapply rec_link_left_handler_Call_external (π := TPi γ) (γ := δ) _ _ _ _ _ (by decide) (by decide) $$ hL
  iapply switch_mod_redirect $$ hs
  iintro ht
  iapply sim_tgt_switch_out γ $$ hγ
  iintro hγ
  ieval (unfold echo_rw_buf_loop)
  iapply bi_loop_unfold
  iexists true
  simp only [ite_true]
  iexists l,h,(1 : Nat),vs
  isplit
  · ipureintro; exact ⟨pbuf,rfl⟩
  iframe hi hvs
  isplit
  · ipureintro; omega
  iapply switch_mod_redirect $$ ht
  iintro hs
  iapply sim_src_switch_out γ $$ hγ
  iintro %a hγ
  iapply tgt_rec_link_waiting_intro_Return
  iintro %e
  iapply switch_mod_redirect $$ hs
  iintro ht
  iapply sim_tgt_switch_in_continue γ $$ hγ
  iintro %he hγ
  subst a
  iexists e
  imod hγ with hγ
  iintro %ret %zs %h' %he %hzs hi hzs'
  subst e
  iapply switch_mod_redirect $$ ht
  iintro hs
  iapply sim_src_switch_None γ $$ hγ
  iintro hγ !>
  iexists ret,h',()
  isplit
  · ipureintro; rfl
  iapply rec_link_recv_intro_Return_left (π := TPi γ) (γ := δ) $$ hl
  iintro hL
  iapply rec_gen_waiting_mod_intro_Return
  simp only [ts_all_ex,ts_wand_star]
  iintro %e -
  imod hL with hL
  iintro %he !>
  subst e
  iexists ret,h',()
  iframe hi
  isplit
  · ipureintro; rfl
  iapply hΦr
  iexists zs
  iframe hzs'
  isplit
  · ipureintro; omega
  iintro %v %hev
  iapply hΦ₁
  obtain ⟨z,rfl⟩ := List.length_eq_one_iff.mp hzs.symm
  have hv : ValNum z = v := List.cons.inj hev |>.1
  subst v
  iintro %es %Φ₃ ⟨%he,hΦ₃⟩
  subst es
  iapply sim_gen_rec_Call_external πl _ _ _ [ValNum z] $$ []
  · iapply rec_fn_intro _ _ small_linked_prog _ $$ hf
    simp only [small_linked_prog,echo_prog,getc_prog,lookup_union,get?_insert]
    rfl
  iintro %h %s hi !>
  cases s
  iapply switch_mod_redirect $$ hr
  iintro hl
  iapply rec_link_left_handler_Call_right (π := TPi γ) (γ := δ) _ _ _ _ _ _ (by decide) (by decide) $$ hL
  iintro hL
  ieval (unfold putc_buf_loop)
  iapply bi_loop_unfold
  iintro %f %vs %h'
  imod hL with hL
  iintro %he
  cases he
  iexists z
  isplit
  · ipureintro; rfl
  isplit
  · ipureintro; rfl
  iintro %b
  cases b
  case true =>
    simp only [ite_true]
    iframe hi
    iintro %l %h' hi hpt hr
    iapply rec_link_right_handler_Call_external (π := TPi γ) (γ := δ) _ _ _ _ _ (by decide) (by decide) $$ hL
    iapply switch_mod_redirect $$ hs
    iintro ht
    iapply sim_tgt_switch_out γ $$ hγ
    iintro hγ
    iapply bi_loop_unfold
    iexists false
    simp only [Bool.false_eq_true,ite_false]
    iexists h',l,(z :: pbuf)
    isplit
    · ipureintro; exact ⟨[],rfl⟩
    iframe hi hpt
    iapply switch_mod_redirect $$ ht
    iintro hs
    iapply sim_src_switch_out γ $$ hγ
    iintro %a hγ
    iapply tgt_rec_link_waiting_intro_Return
    iintro %e
    iapply switch_mod_redirect $$ hs
    iintro ht
    iapply sim_tgt_switch_in_continue γ $$ hγ
    iintro %he hγ
    subst a
    iexists e
    imod hγ with hγ
    iintro %w %h'' %he hi -
    subst e
    iapply switch_mod_redirect $$ ht
    iintro hs
    iapply sim_src_switch_None γ $$ hγ
    iintro hγ !>
    iexists w,h'',()
    isplit
    · ipureintro; rfl
    iapply rec_link_recv_intro_Return_right (π := TPi γ) (γ := δ) $$ hr
    iintro hL %e
    imod hL with hL
    iintro %he
    subst e
    iexists w,h''
    iframe hi
    isplit
    · ipureintro; rfl
    iintro %h₃ hi
    iapply switch_mod_redirect $$ hl
    iintro hr
    iapply rec_link_right_handler_Return_left (π := TPi γ) (γ := δ) $$ hL
    iintro hL
    iapply rec_gen_waiting_mod_intro_Return
    simp only [ts_all_ex,ts_wand_star]
    iintro %e -
    imod hL with hL
    iintro %he !>
    subst e
    iexists ValNum 0,h₃,()
    iframe hi
    isplit
    · ipureintro; rfl
    iapply hΦ₃
    iapply hloop
    iexists (z :: (pbuf ++ wb)), ((z :: pbuf) ++ wb), []
    simp only [putc_buf_loop,echo_rw_buf_loop,List.cons_append,List.nil_append]
    iframe
  case false =>
    simp only [Bool.false_eq_true,ite_false]
    iapply switch_mod_redirect $$ hl
    iintro hr
    iapply rec_link_right_handler_Return_left (π := TPi γ) (γ := δ) $$ hL
    iintro hL
    iapply rec_gen_waiting_mod_intro_Return
    simp only [ts_all_ex,ts_wand_star]
    iintro %e -
    imod hL with hL
    iintro %he !>
    subst e
    iexists ValNum 0,h,()
    iframe hi
    isplit
    · ipureintro; rfl
    iapply hΦ₃
    iapply hloop
    iexists (z :: (pbuf ++ wb)), wb, (z :: pbuf)
    simp only [putc_buf_loop,echo_rw_buf_loop,List.cons_append,List.nil_append]
    iframe

@[rocq_alias dimsum.examples.iris.echo.echo_rec_speclang.full_rec_refines_echo_rw_buf]
theorem full_rec_refines_echo_rw_buf :
    ⊢ rec_state_interp (rec_init.{1} linked_prog) none -∗ rec_mod.{1} linked_prog ⪯¿¡ BufSource := by
  simp only [rec_state_interp,rec_init]
  iintro ⟨#hf,hi⟩
  letI : Inhabited (BufSource).m_trans.m_state := ⟨(BufSource).m_init⟩
  letI : Inhabited (rec_mod.{1} linked_prog).m_trans.m_state := ⟨(rec_mod linked_prog).m_init⟩
  iapply sim_io_intro
  simp only [spec_mod,rec_mod,rec_init]
  iintro %γ hs ht %e hγ
  imod alloc_spec (([],[]) : Bufs) with ⟨%g,hσ,hσ'⟩
  letI : SpecGS Bufs := g
  ihave hstart := sim_tgt_rec_init (TPi γ) [] ∅ initial_label_state linked_prog $$ ht hf
  ieval (simp only [expr_fill_nil]) at hstart
  iapply hstart
  iintro %f %vs %h %fn %s -
  cases s
  iapply switch_mod_redirect $$ hs
  iintro ht
  iapply sim_tgt_switch_in γ $$ hγ
  iintro %he hγ hst
  subst e
  iapply sim_gen_expr_elim (Λ := SpecLang Bufs) () echo_rw_buf_spec_prog (SPi γ) (echo_rw_buf_spec_prog,([],[]))
    (spec_equiv_equiv.refl _) $$ hst [hσ]
  · simp only [spec_mod_lang]
    iexact hσ
  iapply sim_echo_rw_buf_spec_prog rec_heap_own (SPi γ) $$ hσ'
  iexists f,vs,h
  iapply switch_mod_redirect $$ ht
  iintro hs
  iapply switch_mod_bupd
  iapply sim_src_switch_in γ $$ hγ
  iintro hγ
  imod heapUR_alloc_blocks rec_heap_own (h_blocks h) ∅ LawfulSet.disjoint_empty_right $$ hi with ⟨hi,-⟩
  rw [heap_merge_right_id.right_id,heap_from_blocks_h_blocks]
  imodintro
  iframe hi
  iapply sim_gen_expr_None
  iapply switch_mod_redirect $$ hs
  iintro ht
  iapply sim_tgt_switch_None γ none $$ hγ
  iintro hγ %he %hv
  subst f vs
  iapply switch_mod_redirect $$ ht
  iintro hs
  iapply sim_src_switch_None γ $$ hγ
  iintro hγ
  iapply sim_gen_expr_ctx
  iintro #hc
  ihave he := sim_echo (TPi γ) $$ []
  · iapply rec_fn_intro _ _ linked_prog _ $$ hf
    simp only [linked_prog,echo_prog,getc_prog,putc_prog,lookup_union,get?_insert,ite_true]
    rfl
  ieval (unfold echo_hoare) at he
  iapply invoke $$ he
  isplit
  · ipureintro; rfl
  let inv (_ : Unit) := iprop(∃ buf : List Int, Γ_tgt γ none ∗
    (SPi γ ⤆ echo_rw_buf_loop rec_heap_own (SPi γ) (buf,buf)))
  iapply bi_loop_coind inv _ $$ hc [] %() [hγ hs]
  rotate_left
  · unfold inv
    iexists []
    iframe
  unfold inv echo_rw_buf_loop
  iintro !> %u %Φ hloop ⟨%buf,hγ,hs⟩
  ihave hs := unfold_suspended (SPi γ) _ (buf,buf) $$ hs
  ihave hg := sim_getc (TPi γ) $$ []
  · iapply rec_fn_intro _ _ linked_prog _ $$ hf
    simp only [linked_prog,echo_prog,getc_prog,putc_prog,lookup_union,get?_insert,ite_true]
    rfl
  ieval (unfold getc_hoare) at hg
  iapply rec_hoare_wand $$ hg
  iintro %Φ₁ %es ⟨%he,hΦ₁⟩
  subst es
  isplit
  · ipureintro; rfl
  ieval (unfold read_hoare rec_hoare)
  iintro %es %Φr ⟨%l,%vs,%he,hvs,%hl,hΦr⟩
  subst es
  iapply sim_gen_rec_Call_external (TPi γ) _ _ _ [ValNum 0,ValLoc l (),ValNum 1] $$ []
  · iapply rec_fn_intro _ _ linked_prog _ $$ hf
    simp only [linked_prog,echo_prog,getc_prog,putc_prog,lookup_union,get?_insert]
    rfl
  iintro %h %s hi !>
  cases s
  iapply switch_mod_redirect $$ hs
  iintro ht
  iapply sim_tgt_switch_out γ $$ hγ
  iintro hγ
  iexists true
  simp only [ite_true]
  iexists l,h,(1 : Nat),vs
  isplit
  · ipureintro; exact ⟨[],rfl⟩
  iframe hi hvs
  isplit
  · ipureintro; omega
  iapply switch_mod_redirect $$ ht
  iintro hs
  iapply sim_src_switch_out γ $$ hγ
  iintro %a hγ
  iapply rec_gen_waiting_mod_intro_Return
  simp only [ts_all_ex,ts_wand_star]
  iintro %e -
  iapply switch_mod_redirect $$ hs
  iintro ht
  iapply sim_tgt_switch_in γ $$ hγ
  iintro %he hγ
  subst a
  iexists e
  iapply switch_mod_redirect $$ ht
  iintro hs
  iapply sim_src_switch_in γ $$ hγ
  iintro hγ
  iapply switch_mod_redirect $$ hs
  iintro ht
  iapply sim_tgt_switch_None γ none $$ hγ
  iintro hγ
  iintro %ret %zs %h' %he %hzs hi hzs'
  subst e
  iapply switch_mod_redirect $$ ht
  iintro hs
  iapply sim_src_switch_None γ $$ hγ
  iintro hγ
  iexists ret,h',()
  iframe hi
  isplit
  · ipureintro; rfl
  iapply hΦr
  iexists zs
  iframe hzs'
  isplit
  · ipureintro; omega
  iintro %v %hev
  iapply hΦ₁
  ihave hp := sim_putc (TPi γ) $$ []
  · iapply rec_fn_intro _ _ linked_prog _ $$ hf
    simp only [linked_prog,echo_prog,getc_prog,putc_prog,lookup_union,get?_insert,ite_true]
    rfl
  ieval (unfold putc_hoare) at hp
  iapply rec_hoare_wand $$ hp
  iintro %Φ₂ %es ⟨%he,hΦ₂⟩
  subst es
  obtain ⟨z,rfl⟩ := List.length_eq_one_iff.mp hzs.symm
  have hv : ValNum z = v := List.cons.inj hev |>.1
  subst v
  iexists z
  isplit
  · ipureintro; rfl
  unfold write_hoare rec_hoare
  iintro %es %Φw ⟨%l',%he,hvs,hΦw⟩
  subst es
  simp only [List.length_cons,List.length_nil,Nat.zero_add,List.map_cons,List.map_nil]
  iapply sim_gen_rec_Call_external (TPi γ) _ _ _ [ValNum 0,ValLoc l' (),ValNum 1] $$ []
  · iapply rec_fn_intro _ _ linked_prog _ $$ hf
    simp only [linked_prog,echo_prog,getc_prog,putc_prog,lookup_union,get?_insert]
    rfl
  iintro %h %s hi !>
  cases s
  iapply switch_mod_redirect $$ hs
  iintro ht
  iapply sim_tgt_switch_out γ $$ hγ
  iintro hγ
  iapply bi_loop_unfold
  iexists false
  simp only [Bool.false_eq_true,ite_false]
  iexists h,l',[z]
  isplit
  · ipureintro; exact ⟨[],rfl⟩
  simp only [List.map_cons,List.map_nil,List.length_cons,List.length_nil]
  iframe hi hvs
  iapply switch_mod_redirect $$ ht
  iintro hs
  iapply sim_src_switch_out γ $$ hγ
  iintro %a hγ
  iapply rec_gen_waiting_mod_intro_Return
  simp only [ts_all_ex,ts_wand_star]
  iintro %e -
  iapply switch_mod_redirect $$ hs
  iintro ht
  iapply sim_tgt_switch_in γ $$ hγ
  iintro %he hγ
  subst a
  iexists e
  iapply switch_mod_redirect $$ ht
  iintro hs
  iapply sim_src_switch_in γ $$ hγ
  iintro hγ
  iapply switch_mod_redirect $$ hs
  iintro ht
  iapply sim_tgt_switch_None γ none $$ hγ
  iintro hγ
  iintro %w %h' %he hi hvs
  subst e
  iapply switch_mod_redirect $$ ht
  iintro hs
  iapply sim_src_switch_None γ $$ hγ
  iintro hγ
  iexists w,h',()
  iframe hi
  isplit
  · ipureintro; rfl
  iapply hΦw
  iexists [ValNum z]
  iframe hvs
  isplit
  · ipureintro; rfl
  iintro %v -
  iapply hΦ₂
  iapply hloop
  iexists (z :: buf)
  simp only [List.cons_append,List.nil_append]
  iframe

@[rocq_alias dimsum.examples.iris.echo.echo_rec_speclang.full_rec_trefines_echo_rw]
theorem full_rec_trefines_echo_rw :
    trefines (rec_mod.{1} linked_prog) Source := by
  let G := toBundled («dimsumΣ».{1} ++ «recΣ».{2})
  letI : VisNoAng (Source).m_trans := spec_vis_no_all rec_event Unit
  apply sim_io_adequacy G RecEvent
  intro inv ord
  letI : DimsumGS G := ⟨inv,ord,inferInstance⟩
  imod recgs_alloc linked_prog with ⟨%g,hi,hf⟩
  letI : RecGS G := g
  imodintro
  iapply full_rec_refines_echo_rw (GF := G)
  simp only [rec_state_interp,rec_init]
  iframe

@[rocq_alias dimsum.examples.iris.echo.echo_rec_speclang.echo_linked_putc_trefines_echo_rw]
theorem echo_linked_putc_trefines_echo_rw :
    trefines Target Source := by
  let G := toBundled («dimsumΣ».{1} ++ «recΣ».{2})
  letI : VisNoAng (Source).m_trans := spec_vis_no_all rec_event Unit
  apply sim_io_adequacy G RecEvent
  intro inv ord
  letI : DimsumGS G := ⟨inv,ord,inferInstance⟩
  imod recgs_alloc small_linked_prog with ⟨%g,hi,hf⟩
  letI : RecGS G := g
  imodintro
  iapply echo_linked_putc_refines_echo_rw (GF := G)
  simp only [rec_state_interp,rec_init]
  iframe

@[rocq_alias dimsum.examples.iris.echo.echo_rec_speclang.echo_linked_putc_buf_trefines_echo_rw_buf]
theorem echo_linked_putc_buf_trefines_echo_rw_buf :
    trefines BufTarget BufSource := by
  let G := toBundled («dimsumΣ».{1} ++ «recΣ».{2})
  letI : VisNoAng (BufSource).m_trans := spec_vis_no_all rec_event (Bufs)
  apply sim_io_adequacy G RecEvent
  intro inv ord
  letI : DimsumGS G := ⟨inv,ord,inferInstance⟩
  imod recgs_alloc small_linked_prog with ⟨%g,hi,hf⟩
  letI : RecGS G := g
  imodintro
  iapply echo_linked_putc_buf_refines_echo_rw_buf (GF := G)
  simp only [rec_state_interp,rec_init]
  iframe

@[rocq_alias dimsum.examples.iris.echo.echo_rec_speclang.full_rec_trefines_echo_rw_buf]
theorem full_rec_trefines_echo_rw_buf :
    trefines (rec_mod.{1} linked_prog) BufSource := by
  let G := toBundled («dimsumΣ».{1} ++ «recΣ».{2})
  letI : VisNoAng (BufSource).m_trans := spec_vis_no_all rec_event (Bufs)
  apply sim_io_adequacy G RecEvent
  intro inv ord
  letI : DimsumGS G := ⟨inv,ord,inferInstance⟩
  imod recgs_alloc linked_prog with ⟨%g,hi,hf⟩
  letI : RecGS G := g
  imodintro
  iapply full_rec_refines_echo_rw_buf (GF := G)
  simp only [rec_state_interp,rec_init]
  iframe

end Refinements

end EchoRecSpeclang

end

end DimSum.Examples
