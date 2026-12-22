/-
DimSum, dimsum_examples/iris/echo/echo_rec_pseudo.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.Iris.Spec
public import DimSum.Examples.Iris.Pseudo
public import DimSum.Examples.Iris.Echo.EchoProgs
import DimSum.Examples.Iris.Echo.Proofs

/-! Rec against Pseudo echo and two Pseudo implementations of putc against Spec. -/

@[expose] public section

namespace DimSum.Examples

noncomputable section
namespace EchoRecPseudo

open Iris Iris.Std Iris.ORA Iris.BI Iris.BI.BIBase Iris.Std.PartialMap
  Iris.Std.LawfulPartialMap Iris.Std.LawfulFiniteMap Iris.Std.LawfulFiniteSet
  BigSepL BigSepL2 BigSepM BigSepM2 BigSepS DimSum.IrisAdapter
open scoped DimSum.Hotpot
local stepindex Nat
attribute [local instance] default_rec_label_params
local prefix:max "ι" => Ident.ofString

open EchoProofs
open DimSum.ITree (Ret)
local notation "Bufs" => List Int × List Int

section Refinements
variable {GF : BundledGFunctors.{2,2,2}} [DimsumGS GF] [RecGS GF]
  {S : Type} [Inhabited S] {heapI : InState HeapState S} [rc : PseudoRecGS GF heapI]
local bi (IProp GF)
local notation "GS" => rc.pseudorec_pseudoGS.pseudogs_ins_globalg
local notation "Tok" => pseudorec_token (GF := GF) heapI
local notation "Inv" => pseudorec_inv (GF := GF) heapI
local notation "Own" => pseudorec_own (GF := GF) heapI
local notation "SpecLang" S:max => spec_mod_lang (GF := GF) rec_event S
local notation "SPi" γ:max => sim_src_handler (GF := GF) γ
local notation "TPi" γ:max => sim_tgt_handler (GF := GF) γ

@[rocq_alias dimsum.examples.iris.echo.echo_rec_pseudo.linked_prog]
def linked_prog : GMap Ident FnDef := (echo_prog ∪ₘ getc_prog) ∪ₘ putc_prog

local notation "EchoSrc" s:max => itree_mod (pseudo_itree (echo_rw_pseudo_fn heapI true)) s

@[rocq_alias dimsum.examples.iris.echo.echo_rec_pseudo.full_rec_refines_echo_rw]
theorem full_rec_refines_echo_rw (s : S) (hh : rc.pseudorec_heap_name = rec_heap_name GF)
    (hfn : rc.pseudorec_fns = <[ι"echo" := echo_rw_pseudo heapI true]>∅) :
    ⊢ ins_state_interp (ig := GS) s -∗ Tok ∅ -∗
      rec_state_interp (rec_init.{1} linked_prog) none -∗ rec_mod.{1} linked_prog ⪯¿¡ EchoSrc s := by
  have hown : Own = rec_heap_own (GF := GF) := by
    unfold pseudorec_own rec_heap_own
    rw [hh]
  have hinv : Inv = rec_inv (GF := GF) := by
    unfold pseudorec_inv rec_inv
    rw [hown]
  simp only [rec_state_interp,rec_init]
  iintro hins htok ⟨#hf,hi⟩
  letI : Inhabited (EchoSrc s).m_trans.m_state := ⟨(↓ᵢ(pseudo_itree (echo_rw_pseudo_fn heapI true)),default)⟩
  letI : Inhabited (rec_mod.{1} linked_prog).m_trans.m_state := ⟨(rec_mod linked_prog).m_init⟩
  iapply sim_io_intro
  simp only [itree_mod,echo_rw_pseudo_fn,rec_mod,rec_init]
  iintro %γ hs ht %e hγ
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
  ihave hinit := sim_gen_rec_pseudo_init (rc := rc) (SPi γ) s ∅ $$ hst hins htok
  rw [hfn]
  iapply hinit
  iapply rec_pseudo_waiting_intro
  simp only [ts_all_ex,ts_ord_later,ts_ex_all,ts_star_wand]
  iexists ERCall f vs h ()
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
  iintro hγ %fn - %hlookup ht'
  rw [hfn] at hlookup
  obtain ⟨rfl,rfl⟩ := (get?_insert_some_iff.mp hlookup).resolve_right (by
    rintro ⟨_,hx⟩; rw [get?_empty] at hx; contradiction)
  iapply sim_echo_rw_pseudo (rc := rc) (SPi γ) _ vs h
    (by rw [hfn,get?_insert_ne (by decide),get?_empty])
    (by rw [hfn,get?_insert_ne (by decide),get?_empty]) $$ ht'
  iintro %hv
  subst vs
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
  obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp (show vs.length = 1 by omega)
  simp only [(single_cell _ _).to_eq]
  iexists l,h
  isplitl [hi]
  · rw [hinv]
    iexact hi
  isplitl [hvs]
  · iexists v
    rw [hown]
    iexact hvs
  iintro hhi ⟨%v,hv⟩
  ieval (unfold ins_inv_t) at hhi
  icases hhi with ⟨htok,hi⟩
  iapply sim_gen_rec_call_ext (rc := rc) (SPi γ) _ _ _ _ _ h
    (by rw [hfn,get?_insert_ne (by decide),get?_empty]) $$ htok
  imodintro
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
  iintro %he hγ
  subst a
  iapply rec_pseudo_waiting_intro
  simp only [ts_all_ex,ts_ord_later,ts_ex_all,ts_star_wand]
  iexists e
  imod hγ with hγ
  cases e with
  | ERCall =>
    iintro %fn %hfalse
    cases hfalse
  | ERReturn ret h' s =>
    cases s
    iintro %he
    obtain ⟨v',rfl⟩ := he
    imod heapUR_update Own v' _ _ _ $$ hi hv with ⟨hi,hv⟩
    iintro !> htok
    iexists ret,v',heap_update h l v'
    isplit
    · ipureintro; rfl
    isplitl [htok hi]
    · ieval (unfold ins_inv_t)
      iframe
    iframe hv
    iintro %z %he hi hv
    subst v'
    iapply switch_mod_redirect $$ ht
    iintro hs
    iapply sim_src_switch_None γ $$ hγ
    iintro hγ !>
    iexists ret,heap_update h l (ValNum z),()
    ieval (simp only [hinv]) at hi
    ieval (simp only [hown]) at hv
    iframe hi
    isplit
    · ipureintro; rfl
    iapply hΦr
    iexists [z]
    ieval (simp only [List.map_cons,List.map_nil,(single_cell _ _).to_eq])
    iframe hv
    isplit
    · ipureintro; rfl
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
    have hv : ValNum z = v := List.cons.inj hev |>.1
    subst v
    iexists z
    isplit
    · ipureintro; rfl
    unfold write_hoare rec_hoare
    iintro %es %Φw ⟨%l',%he,hvs,hΦw⟩
    subst es
    simp only [List.length_cons,List.length_nil,Nat.zero_add,List.map_cons,List.map_nil,(single_cell _ _).to_eq]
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
    iexists l',h
    isplitl [hi]
    · rw [hinv]
      iexact hi
    isplitl [hvs]
    · rw [hown]
      iexact hvs
    iintro hhi
    ieval (unfold ins_inv_t) at hhi
    icases hhi with ⟨htok,hi⟩
    iapply sim_gen_rec_call_ext (rc := rc) (SPi γ) _ _ _ _ _ h
      (by rw [hfn,get?_insert_ne (by decide),get?_empty]) $$ htok
    imodintro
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
    iintro %he hγ
    subst a
    iapply rec_pseudo_waiting_intro
    simp only [ts_all_ex,ts_ord_later,ts_ex_all,ts_star_wand]
    iexists e
    imod hγ with hγ
    cases e with
    | ERCall =>
      iintro %fn %hfalse
      cases hfalse
    | ERReturn ret h' s =>
      cases s
      iintro %he
      subst h'
      iintro !> htok
      iexists ret,h
      isplit
      · ipureintro; rfl
      isplitl [htok hi]
      · ieval (unfold ins_inv_t)
        iframe
      iintro hi hvs
      iapply switch_mod_redirect $$ ht
      iintro hs
      iapply sim_src_switch_None γ $$ hγ
      iintro hγ !>
      iexists ret,h,()
      ieval (simp only [hinv]) at hi
      ieval (simp only [hown]) at hvs
      iframe hi
      isplit
      · ipureintro; rfl
      iapply hΦw
      iexists [ValNum z]
      rw [(single_cell _ _).to_eq]
      iframe hvs
      isplit
      · ipureintro; rfl
      iintro %v -
      iapply hΦ₂
      iapply hloop
      iframe

local notation "Small" => (echo_prog ∪ₘ getc_prog)
local notation "Lefts" => (({ι"echo"} ∪ {ι"getc"}) : GSet Ident)
local notation "Rights" => ({ι"putc"} : GSet Ident)
local notation "LPi" γ:max δ:max => link_left_handler (TPi γ) δ
local notation "RPi" γ:max δ:max => link_right_handler (TPi γ) δ

local instance : Inhabited rec_trans.{1}.m_state := ⟨rec_init Small⟩

public abbrev smallLinkedModule : Module.{1,0} rec_event := rec_mod Small
local notation "Source" => spec_mod echo_rw_spec_prog ()
local notation "Target" s:max =>
  rec_link Lefts Rights smallLinkedModule (itree_mod (pseudo_itree (putc_pseudo_fn heapI)) s)
local notation "Wait" π:max =>
  rec_pseudo_waiting (rc := rc) heapI true π (fun _ _ => iprop(False))

@[rocq_alias dimsum.examples.iris.echo.echo_rec_pseudo.echo_linked_putc_refines_echo_rw_speclang]
theorem echo_linked_putc_refines_echo_rw_speclang (s₀ : S)
    (hfn : rc.pseudorec_fns = <[ι"putc" := putc_pseudo heapI]>∅)
    (hh : rc.pseudorec_heap_name = rec_heap_name GF) :
    ⊢ ins_state_interp (ig := GS) s₀ -∗ Tok ∅ -∗
      rec_state_interp (rec_init.{1} Small) none -∗ Target s₀ ⪯¿¡ Source := by
  have hown : Own = rec_heap_own (GF := GF) := by
    unfold pseudorec_own rec_heap_own
    rw [hh]
  have hinv : Inv = rec_inv (GF := GF) := by
    unfold pseudorec_inv rec_inv
    rw [hown]
  simp only [rec_state_interp,rec_init]
  iintro hins htok ⟨#hf,hi⟩
  letI : Inhabited (Source).m_trans.m_state := ⟨(Source).m_init⟩
  letI : Inhabited (Target s₀).m_trans.m_state := ⟨(Target s₀).m_init⟩
  letI : Inhabited (itree_trans rec_event S).m_state := ⟨(↓ᵢ(pseudo_itree (putc_pseudo_fn heapI)),default)⟩
  iapply sim_io_intro
  simp only [rec_link,rec_link_trans,smallLinkedModule,spec_mod,rec_mod,itree_mod]
  iintro %γ hs ht %e hγ
  imod sim_gen_link_alloc_state rec_trans (itree_trans rec_event S) with ⟨%δ,hl,hr⟩
  imod alloc_spec () with ⟨%g,hσ,hσ'⟩
  letI : SpecGS Unit := g
  imod mstate_var_split δ.mnLσl (rec_init Small) $$ hl with ⟨hl,hl'⟩
  imod mstate_var_split δ.mnLσr (↓ᵢ(pseudo_itree (putc_pseudo_fn heapI)),s₀) $$ hr with ⟨hr,hr'⟩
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
  · iapply rec_fn_intro _ _ Small _ $$ hf
    simp only [echo_prog,getc_prog,lookup_union,get?_insert,ite_true]
    rfl
  ieval (unfold echo_hoare) at he
  iapply invoke $$ he
  isplit
  · ipureintro; rfl
  ihave hr : (πr ⤆ Wait πr) $$ [hr' hins htok]
  · iapply sim_suspended_intro
    iintro %σ hv h
    ihave ⟨%he,hr⟩ := mstate_var_merge _ _ _ $$ hr' hv
    subst σ
    ihave hinit := sim_gen_rec_pseudo_init (rc := rc) πr s₀ ∅ $$ hr hins htok
    simp only [ts_false_true,putc_pseudo_fn,hfn]
    iapply hinit $$ h
  iapply echo_coind (SPi γ) ()
    (iprop(Γ_tgt γ none ∗ Γ_link_in (TPi γ) [none] ∗ (πr ⤆ Wait πr)))
    _ _ $$ hc [] hs [hγ hL hr]
  rotate_left
  · iframe
  iintro !> %u %Φ hloop ⟨⟨hγ,hL,hr⟩,hs⟩
  ihave hg := sim_getc πl $$ []
  · iapply rec_fn_intro _ _ Small _ $$ hf
    simp only [echo_prog,getc_prog,lookup_union,get?_insert,ite_true]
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
  · iapply rec_fn_intro _ _ Small _ $$ hf
    simp only [echo_prog,getc_prog,lookup_union,get?_insert]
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
  · iapply rec_fn_intro _ _ Small _ $$ hf
    simp only [echo_prog,getc_prog,lookup_union,get?_insert]
    rfl
  iintro %h %s hi !>
  cases s
  iapply switch_mod_redirect $$ hr
  iintro hl
  iapply rec_link_left_handler_Call_right (π := TPi γ) (γ := δ) _ _ _ _ _ _ (by decide) (by decide) $$ hL
  iintro hL
  iapply rec_pseudo_waiting_intro
  simp only [ts_all_ex,ts_ord_later,ts_ex_all,ts_star_wand]
  iintro %e !>
  imod hL with hL
  iintro %he
  subst e
  iexists putc_pseudo heapI
  isplit
  · itrivial
  isplit
  · ipureintro; rw [hfn,get?_insert_eq rfl]
  iintro htok
  iapply sim_putc_pseudo (rc := rc) πr _ z $$ [hi htok]
  · ieval (unfold pseudorec_ins ins_inv)
    iexists h
    iframe htok
    rw [hinv]
    iexact hi
  iintro %l hhi hpt
  ieval (unfold pseudorec_ins ins_inv) at hhi
  icases hhi with ⟨%h',htok,hi⟩
  iapply sim_gen_rec_call_ext (rc := rc) πr _ _ _ _ _ h'
    (by rw [hfn,get?_insert_ne (by decide),get?_empty]) $$ htok
  iintro !> hr
  iapply rec_link_right_handler_Call_external (π := TPi γ) (γ := δ) _ _ _ _ _ (by decide) (by decide) $$ hL
  iapply switch_mod_redirect $$ hs
  iintro ht
  iapply sim_tgt_switch_out γ $$ hγ
  iintro hγ
  iexists h',l
  ieval (simp only [hinv]) at hi
  ieval (simp only [hown]) at hpt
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
  iintro hL
  iapply rec_pseudo_waiting_intro_return
  simp only [ts_all_ex,ts_ord_later,ts_star_wand]
  iintro %e !>
  imod hL with hL
  iintro %he
  subst e
  iexists w,h''
  isplit
  · ipureintro; rfl
  isplit
  · itrivial
  iintro !> htok
  iexists w
  isplit
  · ipureintro; rfl
  isplitl [htok hi]
  · ieval (unfold pseudorec_ins ins_inv)
    iexists h''
    iframe htok
    rw [hinv]
    iexact hi
  isplitl [hpt]
  · rw [hown]
    iexact hpt
  iintro hhi
  ieval (unfold pseudorec_ins ins_inv) at hhi
  icases hhi with ⟨%h₃,htok,hi⟩
  ieval (simp only [hinv]) at hi
  iexists ValNum 0,h₃
  iframe htok
  isplit
  · ipureintro; rfl
  iapply switch_mod_redirect $$ hl
  iintro hr
  iapply rec_link_right_handler_Return_left (π := TPi γ) (γ := δ) $$ hL
  iintro hL
  iapply rec_gen_waiting_mod_intro_Return
  simp only [ts_wand_star]
  iintro %e -
  imod hL with hL
  iintro %he
  iapply switch_mod_None_intro
  subst e
  iexists ValNum 0,h₃,()
  iframe hi
  isplit
  · ipureintro; rfl
  iapply hΦ₃
  iapply hloop
  iframe

local notation "BufSource" => spec_mod echo_rw_buf_spec_prog ([],[])
local notation "BufTarget" bufI:max s:max =>
  rec_link Lefts Rights smallLinkedModule (itree_mod (pseudo_itree (putc_buf_pseudo_fn heapI bufI)) s)

@[rocq_alias dimsum.examples.iris.echo.echo_rec_pseudo.echo_linked_putc_buf_refines_echo_rw_buf_speclang]
theorem echo_linked_putc_buf_refines_echo_rw_buf_speclang {bufI : InState (List Int) S}
    {bufN : Namespace} [hb : InStateG GF (p := (GS).ins_global_pre) bufI bufN (fun _ => iprop(True))]
    (s₀ : S)
    (hfn : rc.pseudorec_fns = <[ι"putc" := putc_buf_pseudo heapI bufI]>∅)
    (hh : rc.pseudorec_heap_name = rec_heap_name GF) :
    ⊢ ins_state_interp (ig := GS) s₀ -∗ Tok ∅ -∗
      ins_token (ig := GS) (n := bufN) (INV := fun _ => iprop(True)) bufI [] -∗
      rec_state_interp (rec_init.{1} Small) none -∗ BufTarget bufI s₀ ⪯¿¡ BufSource := by
  have hown : Own = rec_heap_own (GF := GF) := by
    unfold pseudorec_own rec_heap_own
    rw [hh]
  have hinv : Inv = rec_inv (GF := GF) := by
    unfold pseudorec_inv rec_inv
    rw [hown]
  simp only [rec_state_interp,rec_init]
  iintro hins htok hbuf ⟨#hf,hi⟩
  letI : Inhabited (BufSource).m_trans.m_state := ⟨(BufSource).m_init⟩
  letI : Inhabited (BufTarget bufI s₀).m_trans.m_state := ⟨(BufTarget bufI s₀).m_init⟩
  letI : Inhabited (itree_trans rec_event S).m_state := ⟨(↓ᵢ(pseudo_itree (putc_buf_pseudo_fn heapI bufI)),default)⟩
  iapply sim_io_intro
  simp only [rec_link,rec_link_trans,smallLinkedModule,spec_mod,rec_mod,itree_mod]
  iintro %γ hs ht %e hγ
  imod sim_gen_link_alloc_state rec_trans (itree_trans rec_event S) with ⟨%δ,hl,hr⟩
  imod alloc_spec (([],[]) : Bufs) with ⟨%g,hσ,hσ'⟩
  letI : SpecGS Bufs := g
  imod mstate_var_split δ.mnLσl (rec_init Small) $$ hl with ⟨hl,hl'⟩
  imod mstate_var_split δ.mnLσr (↓ᵢ(pseudo_itree (putc_buf_pseudo_fn heapI bufI)),s₀) $$ hr with ⟨hr,hr'⟩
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
  · iapply rec_fn_intro _ _ Small _ $$ hf
    simp only [echo_prog,getc_prog,lookup_union,get?_insert,ite_true]
    rfl
  ieval (unfold echo_hoare) at he
  iapply invoke $$ he
  isplit
  · ipureintro; rfl
  ihave hr : (πr ⤆ Wait πr) $$ [hr' hins htok]
  · iapply sim_suspended_intro
    iintro %σ hv h
    ihave ⟨%he,hr⟩ := mstate_var_merge _ _ _ $$ hr' hv
    subst σ
    ihave hinit := sim_gen_rec_pseudo_init (rc := rc) πr s₀ ∅ $$ hr hins htok
    simp only [ts_false_true,putc_buf_pseudo_fn,hfn]
    iapply hinit $$ h
  let inv (_ : Unit) := iprop(∃ rb wb pbuf : List Int, ⌜rb = pbuf ++ wb⌝ ∗
    Γ_tgt γ none ∗ Γ_link_in (TPi γ) [none] ∗
    ins_token (ig := GS) (n := bufN) (INV := fun _ => iprop(True)) bufI pbuf ∗
    (πr ⤆ Wait πr) ∗ (SPi γ ⤆ echo_rw_buf_loop rec_heap_own (SPi γ) (rb,wb)))
  iapply bi_loop_coind inv _ $$ hc [] %() [hγ hL hbuf hr hs]
  rotate_left
  · unfold inv
    iexists [],[],[]
    iframe
    ipureintro; rfl
  unfold inv
  iintro !> %u %Φ hloop ⟨%rb,%wb,%pbuf,%he,hγ,hL,hbuf,hr,hs⟩
  subst rb
  ihave hg := sim_getc πl $$ []
  · iapply rec_fn_intro _ _ Small _ $$ hf
    simp only [echo_prog,getc_prog,lookup_union,get?_insert,ite_true]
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
  · iapply rec_fn_intro _ _ Small _ $$ hf
    simp only [echo_prog,getc_prog,lookup_union,get?_insert]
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
  · iapply rec_fn_intro _ _ Small _ $$ hf
    simp only [echo_prog,getc_prog,lookup_union,get?_insert]
    rfl
  iintro %h %s hi !>
  cases s
  iapply switch_mod_redirect $$ hr
  iintro hl
  iapply rec_link_left_handler_Call_right (π := TPi γ) (γ := δ) _ _ _ _ _ _ (by decide) (by decide) $$ hL
  iintro hL
  iapply rec_pseudo_waiting_intro
  simp only [ts_all_ex,ts_ord_later,ts_ex_all,ts_star_wand]
  iintro %e !>
  imod hL with hL
  iintro %he
  subst e
  iexists putc_buf_pseudo heapI bufI
  isplit
  · itrivial
  isplit
  · ipureintro; rw [hfn,get?_insert_eq rfl]
  iintro htok
  iapply sim_putc_buf_pseudo (rc := rc) (hb := hb) πr _ z pbuf $$ hbuf
  iintro %b
  cases b
  case true =>
    simp only [ite_true]
    isplitl [hi htok]
    · ieval (unfold pseudorec_ins ins_inv)
      iexists h
      iframe htok
      rw [hinv]
      iexact hi
    iintro %l hhi hpt
    ieval (unfold pseudorec_ins ins_inv) at hhi
    icases hhi with ⟨%h',htok,hi⟩
    iapply sim_gen_rec_call_ext (rc := rc) πr _ _ _ _ _ h'
      (by rw [hfn,get?_insert_ne (by decide),get?_empty]) $$ htok
    iintro !> hr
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
    ieval (simp only [hinv]) at hi
    ieval (simp only [hown]) at hpt
    iframe hi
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
    iintro hL
    iapply rec_pseudo_waiting_intro_return
    simp only [ts_all_ex,ts_ord_later,ts_star_wand]
    iintro %e !>
    imod hL with hL
    iintro %he
    subst e
    iexists w,h''
    isplit
    · ipureintro; rfl
    isplit
    · itrivial
    iintro !> htok
    iexists w
    isplit
    · ipureintro; rfl
    isplitl [htok hi]
    · ieval (unfold pseudorec_ins ins_inv)
      iexists h''
      iframe htok
      rw [hinv]
      iexact hi
    isplitl [hpt]
    · rw [hown]
      iexact hpt
    iintro hbuf hhi
    ieval (unfold pseudorec_ins ins_inv) at hhi
    icases hhi with ⟨%h₃,htok,hi⟩
    ieval (simp only [hinv]) at hi
    iexists ValNum 0,h₃
    iframe htok
    isplit
    · ipureintro; rfl
    iapply switch_mod_redirect $$ hl
    iintro hr
    iapply rec_link_right_handler_Return_left (π := TPi γ) (γ := δ) $$ hL
    iintro hL
    iapply rec_gen_waiting_mod_intro_Return
    simp only [ts_wand_star]
    iintro %e -
    imod hL with hL
    iintro %he
    imodintro
    subst e
    iexists ValNum 0,h₃,()
    iframe hi
    isplit
    · ipureintro; rfl
    iapply hΦ₃
    iapply hloop
    iexists (z :: (pbuf ++ wb)), ((z :: pbuf) ++ wb), []
    simp only [echo_rw_buf_loop,List.cons_append,List.nil_append]
    iframe
  case false =>
    simp only [Bool.false_eq_true,ite_false]
    iintro hbuf
    iexists ValNum 0,h
    iframe htok
    isplit
    · ipureintro; rfl
    iapply switch_mod_redirect $$ hl
    iintro hr
    iapply rec_link_right_handler_Return_left (π := TPi γ) (γ := δ) $$ hL
    iintro hL
    iapply rec_gen_waiting_mod_intro_Return
    simp only [ts_wand_star]
    iintro %e -
    imod hL with hL
    iintro %he
    imodintro
    subst e
    iexists ValNum 0,h,()
    iframe hi
    isplit
    · ipureintro; rfl
    iapply hΦ₃
    iapply hloop
    iexists (z :: (pbuf ++ wb)), wb, (z :: pbuf)
    simp only [echo_rw_buf_loop,List.cons_append,List.nil_append]
    iframe

end Refinements

section TRefinements
local notation "Small" => (echo_prog ∪ₘ getc_prog)
local notation "Lefts" => (({ι"echo"} ∪ {ι"getc"}) : GSet Ident)
local notation "Rights" => ({ι"putc"} : GSet Ident)
local notation "Source" => spec_mod echo_rw_spec_prog ()
local notation "BufSource" => spec_mod echo_rw_buf_spec_prog ([],[])

local instance : Inhabited HeapState := ⟨∅⟩
local notation "Naive" => itree_mod (pseudo_itree (echo_rw_pseudo_fn inState_id true)) ∅

@[rocq_alias dimsum.examples.iris.echo.echo_rec_pseudo.full_rec_trefines_naive_spec]
theorem full_rec_trefines_naive_spec :
    trefines (rec_mod.{1} linked_prog) Naive := by
  let G := toBundled («dimsumΣ».{1} ++ «recΣ».{2})
  letI : VisNoAng (Naive).m_trans := itree_vis_no_all rec_event HeapState
  apply sim_io_adequacy G RecEvent
  intro inv ord
  letI : DimsumGS G := ⟨inv,ord,inferInstance⟩
  imod recgs_alloc linked_prog with ⟨%g,hi,hf⟩
  letI : RecGS G := g
  let I := rec_inv (GF := G)
  let pre := InStateGlobalPreG1 G HeapState pseudorec_heapN I
  imod ins_init (H := pre) ∅ with ⟨%gs,%he,hs,hm⟩
  have hk : gs.ins_global_pre.ins_global_invs !! pseudorec_heapN = some ⟨HeapState,inState_id,I⟩ := by
    rw [he]
    exact get?_insert_eq rfl
  icases bigSepM_lookup hk $$ hm with ⟨%hI,ht⟩
  let fns : GMap Ident (PseudoRecFn HeapState) := <[ι"echo" := echo_rw_pseudo inState_id true]>∅
  let pg : PseudoRecGS G (inState_id (S := HeapState)) := ⟨fns,⟨gs⟩,rec_heap_name G,hI⟩
  have he₀ : ins_get inState_id (∅ : HeapState) = ∅ := rfl
  simp only [he₀]
  imodintro
  iapply full_rec_refines_echo_rw (rc := pg) ∅ rfl rfl $$ hs ht
  simp only [rec_state_interp,rec_init]
  iframe

@[rocq_alias dimsum.examples.iris.echo.echo_rec_pseudo.pseudorec_bufN]
def pseudorec_bufN : Namespace := nroot.@"pseudorec_buf"

@[rocq_alias dimsum.examples.iris.echo.echo_rec_pseudo.InStateGlobalPreG_heap_buf, instance_reducible]
def InStateGlobalPreG_heap_buf.{w,b} (GF : BundledGFunctors.{w,w,w}) (S₁ S₂ : Type b)
    (I₁ : S₁ → IProp GF) (I₂ : S₂ → IProp GF) : InStateGlobalPreG.{b,b,w} GF (S₁ × S₂) where
  ins_global_invs :=
    <[pseudorec_heapN := ⟨S₁,inState_prod_id_l,I₁⟩]>
    (<[pseudorec_bufN := ⟨S₂,inState_prod_id_r,I₂⟩]>∅)
  ins_global_disj n₁ n₂ e₁ e₂ hn h₁ h₂ := by
    rw [get?_insert_some_iff,get?_insert_some_iff,get?_empty] at h₁ h₂
    rcases h₁ with ⟨rfl,rfl⟩ | ⟨_,⟨rfl,rfl⟩ | ⟨_,h⟩⟩ <;>
      rcases h₂ with ⟨rfl,rfl⟩ | ⟨_,⟨rfl,rfl⟩ | ⟨_,h'⟩⟩ <;>
      first | contradiction | exact fun _ _ => rfl

@[rocq_alias dimsum.examples.iris.echo.echo_rec_pseudo.heapN_bufN_ne]
protected theorem heapN_bufN_ne : pseudorec_heapN ≠ pseudorec_bufN := by
  intro he
  have h : "pseudorec_heap" = "pseudorec_buf" := Pos.encode_inj (List.cons.inj he).1
  contradiction

open DimSum.Examples.EchoRecPseudo (heapN_bufN_ne)

local notation "HeapBuf" => HeapState × List Int
local notation "BufPutc" =>
  itree_mod (pseudo_itree (putc_buf_pseudo_fn inState_prod_id_l inState_prod_id_r)) (∅,[])

@[rocq_alias dimsum.examples.iris.echo.echo_rec_pseudo.buffered_putc_trefines_buffered_spec]
theorem buffered_putc_trefines_buffered_spec :
    trefines (rec_link Lefts Rights smallLinkedModule BufPutc) BufSource := by
  let G := toBundled («dimsumΣ».{1} ++ «recΣ».{2})
  letI : VisNoAng (BufSource).m_trans := spec_vis_no_all rec_event (List Int × List Int)
  apply sim_io_adequacy G RecEvent
  intro inv ord
  letI : DimsumGS G := ⟨inv,ord,inferInstance⟩
  imod recgs_alloc Small with ⟨%g,hi,hf⟩
  letI : RecGS G := g
  let I := rec_inv (GF := G)
  let J (_ : List Int) := iprop(⌜True⌝ : IProp G)
  let pre := InStateGlobalPreG_heap_buf G HeapState (List Int) I J
  imod ins_init (H := pre) (∅,[]) with ⟨%gs,%he,hs,hm⟩
  have hk : gs.ins_global_pre.ins_global_invs !! pseudorec_heapN =
      some ⟨HeapState,inState_prod_id_l,I⟩ := by
    rw [he]
    exact get?_insert_eq rfl
  have hb : delete gs.ins_global_pre.ins_global_invs pseudorec_heapN !! pseudorec_bufN =
      some ⟨List Int,inState_prod_id_r,J⟩ := by
    rw [get?_delete_ne heapN_bufN_ne,he]
    change (<[pseudorec_heapN := ⟨HeapState,inState_prod_id_l,I⟩]>
      (<[pseudorec_bufN := ⟨List Int,inState_prod_id_r,J⟩]>∅) :
      GMap Namespace (InStateGlobalEntry G (HeapBuf))) !! pseudorec_bufN = _
    rw [get?_insert_ne heapN_bufN_ne,get?_insert_eq rfl]
  icases (bigSepM_delete hk).mp $$ hm with ⟨⟨%hI,ht⟩,hm⟩
  icases bigSepM_lookup hb $$ hm with ⟨%hJ,hb⟩
  let fns : GMap Ident (PseudoRecFn (HeapBuf)) :=
    <[ι"putc" := putc_buf_pseudo inState_prod_id_l inState_prod_id_r]>∅
  let pg : PseudoRecGS G (inState_prod_id_l (S₁ := HeapState) (S₂ := List Int)) :=
    ⟨fns,⟨gs⟩,rec_heap_name G,hI⟩
  have he₀ : ins_get inState_prod_id_l ((∅,[]) : HeapBuf) = ∅ := rfl
  have he₁ : ins_get inState_prod_id_r ((∅,[]) : HeapBuf) = [] := rfl
  simp only [he₀,he₁]
  imodintro
  iapply echo_linked_putc_buf_refines_echo_rw_buf_speclang (rc := pg)
    (bufI := inState_prod_id_r) (bufN := pseudorec_bufN) (hb := hJ) (∅,[]) rfl rfl $$ hs ht hb
  simp only [rec_state_interp,rec_init]
  iframe

@[rocq_alias dimsum.examples.iris.echo.echo_rec_pseudo.naive_putc_trefines_naive_spec]
theorem naive_putc_trefines_naive_spec :
    trefines (rec_link Lefts Rights smallLinkedModule
      (itree_mod (pseudo_itree (putc_pseudo_fn inState_id)) ∅)) Source := by
  let G := toBundled («dimsumΣ».{1} ++ «recΣ».{2})
  letI : VisNoAng (Source).m_trans := spec_vis_no_all rec_event Unit
  apply sim_io_adequacy G RecEvent
  intro inv ord
  letI : DimsumGS G := ⟨inv,ord,inferInstance⟩
  imod recgs_alloc Small with ⟨%g,hi,hf⟩
  letI : RecGS G := g
  let I := rec_inv (GF := G)
  let pre := InStateGlobalPreG1 G HeapState pseudorec_heapN I
  imod ins_init (H := pre) ∅ with ⟨%gs,%he,hs,hm⟩
  have hk : gs.ins_global_pre.ins_global_invs !! pseudorec_heapN = some ⟨HeapState,inState_id,I⟩ := by
    rw [he]
    exact get?_insert_eq rfl
  icases bigSepM_lookup hk $$ hm with ⟨%hI,ht⟩
  let fns : GMap Ident (PseudoRecFn HeapState) := <[ι"putc" := putc_pseudo inState_id]>∅
  let pg : PseudoRecGS G (inState_id (S := HeapState)) := ⟨fns,⟨gs⟩,rec_heap_name G,hI⟩
  have he₀ : ins_get inState_id (∅ : HeapState) = ∅ := rfl
  simp only [he₀]
  imodintro
  iapply echo_linked_putc_refines_echo_rw_speclang (rc := pg) ∅ rfl rfl $$ hs ht
  simp only [rec_state_interp,rec_init]
  iframe

end TRefinements

end EchoRecPseudo

end

end DimSum.Examples
