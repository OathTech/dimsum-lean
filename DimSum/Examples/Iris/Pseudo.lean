/-
DimSum, dimsum_examples/iris/pseudo.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.Pseudo
public import DimSum.Examples.Rec
public import DimSum.Examples.HeapUR
public import DimSum.Examples.Iris.Rec

/-! Rec calls and heap effects over Pseudo, and the direct Echo client. -/

@[expose] public section

namespace DimSum.Examples

noncomputable section PseudoRec
open Iris Iris.Std Iris.ORA Iris.BI Iris.BI.BIBase Iris.Std.PartialMap
  Iris.Std.LawfulPartialMap Iris.Std.LawfulFiniteMap Iris.Std.LawfulFiniteSet
  BigSepL BigSepL2 BigSepM BigSepS DimSum.IrisAdapter DimSum.ITree
open scoped DimSum.Hotpot
local stepindex Nat
attribute [local instance] default_rec_label_params

variable {S : Type}
local notation "E" => pseudoE RecEvent S

abbrev PseudoRecFn (S : Type) := List RecVal → itree (pseudoE RecEvent S) RecVal

@[rocq_alias dimsum.examples.iris.pseudo.pseudo_rec_fn]
def pseudo_rec_fn (heapI : InState HeapState S) (c : GMap Ident (PseudoRecFn S)) : PseudoFn RecEvent S where
  pfn_sel_A := (Ident × List RecVal) × HeapState
  pfn_sel e x := e = ERCall x.1.1 x.1.2 x.2 () ∧ (c !! x.1.1).isSome
  pfn x :=
    ITree.bind (assume_option (c !! x.1.1)) fun fn =>
    ITree.bind (setInS heapI x.2) fun _ =>
    ITree.bind (fn x.1.2) fun v =>
    ITree.bind (getInS heapI) fun h' => Ret (ERReturn v h' ())

@[rocq_alias dimsum.examples.iris.pseudo.erreturn_sel]
def erreturn_sel (e : RecEvent) (x : RecVal × HeapState) : Prop := e = ERReturn x.1 x.2 ()

@[rocq_alias dimsum.examples.iris.pseudo.erreturn_sel_inj]
instance erreturn_sel_inj (e : RecEvent) : Inj Eq And (erreturn_sel e) where
  inj := by
    rintro ⟨v,h⟩ ⟨w,g⟩ ⟨he,he'⟩
    obtain ⟨rfl,rfl,_⟩ := RecEvent.ERReturn.inj (he.symm.trans he')
    rfl

@[rocq_alias dimsum.examples.iris.pseudo.pseudo_rec_fn_sel_inj]
instance pseudo_rec_fn_sel_inj (heapI : InState HeapState S) (c : GMap Ident (PseudoRecFn S)) (e : RecEvent) :
    Inj Eq And ((pseudo_rec_fn heapI c).pfn_sel e) where
  inj := by
    rintro ⟨⟨f,vs⟩,h⟩ ⟨⟨g,ws⟩,h'⟩ ⟨⟨he,_⟩,he',_⟩
    obtain ⟨rfl,rfl,rfl,_⟩ := RecEvent.ERCall.inj (he.symm.trans he')
    rfl

@[rocq_alias dimsum.examples.iris.pseudo.rec_call]
def rec_call (heapI : InState HeapState S) (reentrant : Bool) (hrel : HeapState → HeapState → Prop)
    (f : Ident) (vs : List RecVal) : itree E RecVal :=
  ITree.bind (getInS heapI) fun h =>
  ITree.bind (pcall reentrant (ERCall f vs h ()) erreturn_sel) fun x =>
  ITree.bind (assume (hrel h x.2)) fun _ =>
  ITree.bind (setInS heapI x.2) fun _ => Ret x.1

@[rocq_alias dimsum.examples.iris.pseudo.rec_alloc]
def rec_alloc (heapI : InState HeapState S) (n : Int) : itree E Loc :=
  ITree.bind (getInS heapI) fun h =>
    let l := heap_fresh ∅ h
    ITree.bind (setInS heapI (heap_alloc h l n)) fun _ => Ret l

@[rocq_alias dimsum.examples.iris.pseudo.rec_load]
def rec_load (heapI : InState HeapState S) (l : Loc) : itree E RecVal :=
  ITree.bind (getInS heapI) fun h => assume_option (h.h_heap !! l)

@[rocq_alias dimsum.examples.iris.pseudo.rec_store]
def rec_store (heapI : InState HeapState S) (l : Loc) (v : RecVal) : itree E RecVal :=
  ITree.bind (getInS heapI) fun h =>
  ITree.bind (assume_option (h.h_heap !! l)) fun _ =>
  ITree.bind (setInS heapI (heap_update h l v)) fun _ => Ret v

@[rocq_alias dimsum.examples.iris.pseudo.rec_store_big]
def rec_store_big (heapI : InState HeapState S) (m : GMap Loc RecVal) : itree E Unit :=
  ITree.bind (getInS heapI) fun h => setInS heapI (heap_update_big h m)

@[rocq_alias dimsum.examples.iris.pseudo.rec_scramble_heap]
def rec_scramble_heap (heapI : InState HeapState S) : itree E Unit :=
  ITree.bind (demonic HeapState) fun h => setInS heapI h

@[rocq_alias dimsum.examples.iris.pseudo.rec_valid]
def rec_valid (heapI : InState HeapState S) (l : Loc) : itree E Unit :=
  ITree.bind (getInS heapI) fun h => assert (h.h_heap !! l).isSome

@[rocq_alias dimsum.examples.iris.pseudo.pseudorec_heapN]
def pseudorec_heapN : Namespace := nroot.@"pseudorec_heap"

@[rocq_alias dimsum.examples.iris.pseudo.pseudorecGS]
class PseudoRecGS (GF : BundledGFunctors.{2,2,2}) [ConstantG GF heapUR] (heapI : InState HeapState S) where
  pseudorec_fns : GMap Ident (PseudoRecFn S)
  pseudorec_pseudoGS : PseudoGS.{0,0,2} GF (pseudo_rec_fn heapI pseudorec_fns)
  pseudorec_heap_name : GName
  pseudorec_heap_inStateG : InStateG GF (p := pseudorec_pseudoGS.pseudogs_ins_globalg.ins_global_pre)
    heapI pseudorec_heapN (heapUR_inv (bi_own_own pseudorec_heap_name))

attribute [rocq_alias dimsum.examples.iris.pseudo.PseudoRecGS] PseudoRecGS.mk
attribute [rocq_alias dimsum.examples.iris.pseudo.pseudorec_fns] PseudoRecGS.pseudorec_fns
attribute [rocq_alias dimsum.examples.iris.pseudo.pseudorec_pseudoGS] PseudoRecGS.pseudorec_pseudoGS
attribute [rocq_alias dimsum.examples.iris.pseudo.pseudorec_heap_name] PseudoRecGS.pseudorec_heap_name
attribute [rocq_alias dimsum.examples.iris.pseudo.pseudorec_heap_inStateG] PseudoRecGS.pseudorec_heap_inStateG
export PseudoRecGS (pseudorec_fns pseudorec_pseudoGS pseudorec_heap_name pseudorec_heap_inStateG)

attribute [instance_reducible, instance] PseudoRecGS.pseudorec_pseudoGS
attribute [instance] PseudoRecGS.pseudorec_heap_inStateG

section Rules
variable {GF : BundledGFunctors.{2,2,2}} [DimsumGS GF] [ConstantG GF heapUR]
  (heapI : InState HeapState S) [rc : PseudoRecGS GF heapI] {ts : TgtSrc}
local bi (IProp GF)

abbrev pseudorec_own := bi_own_own (GF := GF) (A := heapUR) rc.pseudorec_heap_name

abbrev pseudorec_mod_lang (R : Type) :=
  pseudo_mod_lang (pg := rc.pseudorec_pseudoGS) (pseudo_rec_fn heapI rc.pseudorec_fns) R

abbrev pseudorec_token := ins_token (ig := rc.pseudorec_pseudoGS.pseudogs_ins_globalg)
  (n := pseudorec_heapN) (INV := heapUR_inv (pseudorec_own (GF := GF) heapI)) heapI

@[rocq_alias dimsum.examples.iris.pseudo.rec_pseudo_waiting]
def rec_pseudo_waiting (accept : Bool)
    (π : DSHandler GF true ts (mtrans (pseudorec_mod_lang (GF := GF) heapI RecEvent)))
    (Φ : RecVal → HeapState → IProp GF) : IProp GF :=
  iprop(∀ h, pseudorec_token (GF := GF) heapI h -∗
    pseudo_waiting (pg := rc.pseudorec_pseudoGS) accept erreturn_sel π (fun x =>
      iprop(∃ h', pseudorec_token (GF := GF) heapI h' ∗ Φ x.1 x.2)))

@[rocq_alias dimsum.examples.iris.pseudo.pseudorec_inv]
abbrev pseudorec_inv := heapUR_inv (pseudorec_own (GF := GF) heapI)

variable {heapI}
local notation "F" => pseudo_rec_fn heapI rc.pseudorec_fns
local notation "PG" => rc.pseudorec_pseudoGS
local notation "IG" => pseudoGS_itreeGS (pg := PG) F
local notation "GS" => rc.pseudorec_pseudoGS.pseudogs_ins_globalg
local notation "Lang" => pseudorec_mod_lang (GF := GF) heapI
local notation "Handle" R:max => DSHandler GF true ts (mtrans (Lang R))
local notation "Post" R:max => itree E R → IProp GF
local notation "Tok" => pseudorec_token (GF := GF) heapI
local notation "Inv" => pseudorec_inv (GF := GF) heapI
local notation "Own" => pseudorec_own (GF := GF) heapI
local notation "HeapGet" => sim_gen_getInS (gs := IG) (ig := GS) (hi := rc.pseudorec_heap_inStateG)
  heapI pseudorec_heapN Inv
local notation "HeapSet" => sim_gen_setInS (gs := IG) (ig := GS) (hi := rc.pseudorec_heap_inStateG)
  heapI pseudorec_heapN Inv

@[rocq_alias dimsum.examples.iris.pseudo.sim_gen_rec_pseudo_init]
theorem sim_gen_rec_pseudo_init (π : Handle RecEvent) (s : S) (h : HeapState) :
    ⊢ π.ds_handler_name ⤳ - -∗
      ins_state_interp (ig := GS) s -∗ Tok h -∗
      rec_pseudo_waiting heapI true π (fun _ _ => False/True{ts}) -∗
      (↓ᵢ(pseudo_itree F),s) ≈≈> π := by
  iintro hγ hs ht hw
  unfold rec_pseudo_waiting
  iapply sim_gen_pseudo_init (pg := PG) F π s $$ hγ hs
  ihave hw := hw $$ %h ht
  unfold pseudo_waiting
  iapply sim_gen_expr_wand $$ hw
  iintro %v ⟨%e,%he,h⟩
  iexists e
  isplit
  · ipureintro; exact he
  cases ts <;> simp only [sel_checkI,ts_ex_all,ts_star_wand,ts_false_true]
  · icases h with ⟨%x,-,%h',-,hf⟩
    icases hf with %hf
    exact hf.elim
  iintro %x
  nomatch x

@[rocq_alias dimsum.examples.iris.pseudo.sim_gen_rec_pfn]
theorem sim_gen_rec_pfn (π : Handle RecEvent) (accept : Bool) (f : Ident) (vs : List RecVal)
    (h h₀ : HeapState) (fn : PseudoRecFn S) (P : RecVal → HeapState → IProp GF)
    (hf : rc.pseudorec_fns !! f = some fn) :
    ⊢ Tok h₀ -∗
      (Tok h -∗ sim_gen_expr (Λ := Lang RecVal) π (fn vs) (fun t =>
        iprop(∃ v h', ⌜t = Ret v⌝ ∗ Tok h' ∗ (|~[(¡ ERReturn v h' ()) @ π]~>
          rec_pseudo_waiting heapI accept π P)))) -∗
      WP ((F).pfn ((f,vs),h)) @ π
        {{ v, ∃ e', ⌜v = Ret e'⌝ ∗ |~[(¡ e') @ π]~>
          pseudo_waiting (pg := PG) accept erreturn_sel π
            (fun x => iprop(∃ h', Tok h' ∗ P x.1 x.2)) }} := by
  iintro ht hw
  conv => rhs; arg -2; simp only [pseudo_rec_fn,hf,assume_option]
  sim_norm
  sim_bind
  iapply HeapSet π _ h₀ h $$ ht
  iintro ht
  sim_norm
  sim_bind
  ihave hw := hw $$ ht
  iapply sim_gen_expr_wand $$ hw
  iintro %t ⟨%v,%h',%he,ht,hs⟩
  subst t
  sim_norm
  sim_bind
  iapply HeapGet π _ h' $$ ht
  iintro ht
  sim_norm
  iapply sim_gen_expr_stop
  iexists ERReturn v h' ()
  isplit
  · ipureintro; rfl
  imod hs with hs
  unfold rec_pseudo_waiting
  iapply hs $$ %h' ht

@[rocq_alias dimsum.examples.iris.pseudo.rec_pseudo_waiting_intro]
theorem rec_pseudo_waiting_intro (accept : Bool) (π : Handle RecEvent)
    (P : RecVal → HeapState → IProp GF) :
    ⊢ (∀/∃{ts} e : RecEvent, ▷ₒ? ts (|~[(¿ e) @ π]~>
      (match e with
       | ERCall f vs h _ =>
         iprop(∃/∀{ts} fn : PseudoRecFn S, ⌜accept⌝ ∗/-∗{ts}
           (⌜rc.pseudorec_fns !! f = some fn⌝ ∗/-∗{ts}
             (Tok h -∗ sim_gen_expr (Λ := Lang RecVal) π (fn vs) (fun t =>
               iprop(∃ v h', ⌜t = Ret v⌝ ∗ Tok h' ∗ (|~[(¡ ERReturn v h' ()) @ π]~>
                 rec_pseudo_waiting heapI accept π P))))))
       | ERReturn v h _ => P v h))) -∗
      rec_pseudo_waiting heapI accept π P := by
  iintro hw
  conv => rhs; unfold rec_pseudo_waiting
  iintro %h₀ ht
  iapply pseudo_waiting_intro (pg := PG) F π
  iapply ts_all_ex_wand $$ hw
  iintro %e he
  imod he with he
  imod he with he
  cases e with
  | ERCall f vs h l =>
    iapply ts_or_and_right
    isplit
    · iintro %hs
      subst ts
      simp only [sel_checkI,ts_ex_all,ts_star_wand]
      iintro %x %hx
      cases hx
    cases l
    cases ts <;> simp only [sel_checkI,ts_ex_all,ts_star_wand]
    · icases he with ⟨%fn,%ha,%hf,hw⟩
      isplit
      · ipureintro; exact ha
      iexists ((f,vs),h)
      isplit
      · ipureintro
        exact ⟨rfl,by simp [hf]⟩
      iapply sim_gen_rec_pfn π accept f vs h h₀ fn P hf $$ ht hw
    · iintro %ha %x %hx
      rcases x with ⟨⟨g,ws⟩,h'⟩
      change ERCall f vs h () = ERCall g ws h' () ∧ (rc.pseudorec_fns !! g).isSome at hx
      obtain ⟨rfl,rfl,rfl,_⟩ := RecEvent.ERCall.inj hx.1
      obtain ⟨fn,hf⟩ := Option.isSome_iff_exists.mp hx.2
      ihave hw := he $$ %fn %ha %hf
      iapply sim_gen_rec_pfn π accept f vs h h₀ fn P hf $$ ht hw
  | ERReturn v h l =>
    iapply ts_or_and_left
    isplit
    · iintro %hs
      subst ts
      simp only [sel_checkI,ts_ex_all,ts_star_wand]
      iintro - %x %hx
      cases hx.1
    cases l
    iapply sel_checkI_true (v,h) ts erreturn_sel (ERReturn v h ()) _ (erreturn_sel_inj _) rfl
    iexists h₀
    iframe

@[rocq_alias dimsum.examples.iris.pseudo.rec_pseudo_waiting_intro_return]
theorem rec_pseudo_waiting_intro_return (accept : Bool) (π : Handle RecEvent)
    (P : RecVal → HeapState → IProp GF) :
    ⊢ (∀/∃{ts} e : RecEvent, ▷ₒ? ts (|~[(¿ e) @ π]~>
      ∃ v h, ⌜e = ERReturn v h ()⌝ ∗ P v h)) -∗ rec_pseudo_waiting heapI accept π P := by
  iintro hw
  iapply rec_pseudo_waiting_intro
  iapply ts_all_ex_wand $$ hw
  iintro %e he
  imod he with he
  imod he with ⟨%v,%h,%he,hp⟩
  subst e
  iexact hp

@[rocq_alias dimsum.examples.iris.pseudo.rec_pseudo_waiting_src_intro_return]
theorem rec_pseudo_waiting_src_intro_return
    (π : DSHandler GF true Src (mtrans (Lang RecEvent))) (P : RecVal → HeapState → IProp GF) :
    ⊢ (∃ e : RecEvent, |~[(¿ e) @ π]~> ∀ v h, ⌜e = ERReturn v h ()⌝ -∗ P v h) -∗
      rec_pseudo_waiting heapI false π P := by
  iintro ⟨%e,hw⟩
  iapply rec_pseudo_waiting_intro
  simp only [ts_all_ex,ts_ord_later]
  iexists e
  imod hw with hw
  cases e with
  | ERCall =>
    simp only [ts_ex_all,ts_star_wand]
    iintro %fn %hf
    cases hf
  | ERReturn v h l =>
    cases l
    iapply hw $$ %v %h %rfl

@[rocq_alias dimsum.examples.iris.pseudo.sim_gen_rec_call_ext]
theorem sim_gen_rec_call_ext (π : Handle RecVal) (f : Ident) (R : HeapState → HeapState → Prop)
    (vs : List RecVal) (Φ : Post RecVal) (accept : Bool) (h : HeapState)
    (hf : rc.pseudorec_fns !! f = none) :
    ⊢ Tok h -∗ (|~[- @ π]~> |~[(¡ ERCall f vs h ()) @ π]~>
        rec_pseudo_waiting heapI accept π (fun x h' =>
          iprop(⌜R h h'⌝ ∗/-∗{ts} (|==> (Tok h' -∗ Φ (Ret x)))))) -∗
      WP (rec_call heapI accept R f vs) @ π {{ Φ }} := by
  iintro ht hw
  unfold rec_call
  sim_bind
  iapply HeapGet π _ h $$ ht
  iintro ht
  sim_norm
  sim_bind
  iapply sim_gen_expr_None
  imod hw with hw
  have hn : ∀ x, ¬ (F).pfn_sel (ERCall f vs h ()) x := by
    rintro ⟨⟨g,ws⟩,h'⟩ ⟨he,hg⟩
    obtain ⟨rfl,rfl,rfl,_⟩ := RecEvent.ERCall.inj he
    simp [hf] at hg
  iapply sim_gen_pcall_ext (pg := PG) F erreturn_sel π accept _ _ erreturn_sel_inj hn
  imod hw with hw
  unfold rec_pseudo_waiting
  ihave hw := hw $$ %h ht
  unfold pseudo_waiting
  iapply sim_gen_expr_wand $$ hw
  iintro %y ⟨%e,%he,hs⟩
  subst y
  iexists e
  isplit
  · ipureintro; rfl
  iapply sel_checkI_wand $$ hs
  iintro %x ⟨%h₀,ht,hr⟩
  rcases x with ⟨v,h'⟩
  sim_norm
  sim_bind
  iapply sim_gen_assume (gs := IG) (R h h') π
  iapply ts_star_wand_wand $$ hr
  iintro hw
  imodintro
  sim_norm
  sim_bind
  iapply HeapSet π _ h₀ h' $$ ht
  iintro ht
  sim_norm
  imod hw with hw
  iapply sim_gen_expr_stop
  iapply hw $$ ht

@[rocq_alias dimsum.examples.iris.pseudo.sim_gen_rec_call_int]
theorem sim_gen_rec_call_int (π : Handle RecVal) (f : Ident) (vs : List RecVal)
    (Φ : Post RecVal) (accept : Bool) (fn : PseudoRecFn S) (h : HeapState)
    (R : HeapState → HeapState → Prop) (hf : rc.pseudorec_fns !! f = some fn) :
    ⊢ Tok h -∗
      (Tok h -∗ WP (fn vs) @ π {{ t, ∃ v h', ⌜t = Ret v⌝ ∗ Tok h' ∗
        (⌜R h h'⌝ ∗/-∗{ts} (Tok h' -∗ Φ (Ret v))) }}) -∗
      WP (rec_call heapI accept R f vs) @ π {{ Φ }} := by
  iintro ht hw
  unfold rec_call
  sim_bind
  iapply HeapGet π _ h $$ ht
  iintro ht
  sim_norm
  sim_bind
  iapply sim_gen_pcall_int (pg := PG) F ((f,vs),h) erreturn_sel π accept (ERCall f vs h ()) _
    (pseudo_rec_fn_sel_inj _ _ _) ⟨rfl,by simp [hf]⟩
  conv => rhs; arg -2; simp only [pseudo_rec_fn,hf,assume_option]
  sim_norm
  sim_bind
  iapply HeapSet π _ h h $$ ht
  iintro ht
  sim_norm
  sim_bind
  ihave hw := hw $$ ht
  iapply sim_gen_expr_wand $$ hw
  iintro %t ⟨%v,%h',%he,ht,hr⟩
  subst t
  sim_norm
  sim_bind
  iapply HeapGet π _ h' $$ ht
  iintro ht
  sim_norm
  iapply sim_gen_expr_stop
  iexists ERReturn v h' ()
  isplit
  · ipureintro; rfl
  iapply sel_checkI_true (v,h') ts erreturn_sel (ERReturn v h' ()) _ (erreturn_sel_inj _) rfl
  sim_norm
  sim_bind
  iapply sim_gen_assume (gs := IG) (R h h') π
  iapply ts_star_wand_wand $$ hr
  iintro hw
  imodintro
  sim_norm
  sim_bind
  iapply HeapSet π _ h' h' $$ ht
  iintro ht
  sim_norm
  iapply sim_gen_expr_stop
  iapply hw $$ ht

abbrev pseudorec_ins (heapI : InState HeapState S) [rc : PseudoRecGS GF heapI] :=
  ins_inv (ig := rc.pseudorec_pseudoGS.pseudogs_ins_globalg) (n := pseudorec_heapN)
    (INV := pseudorec_inv (GF := GF) heapI) heapI

local notation "HeapInv" => pseudorec_ins (GF := GF) heapI

@[rocq_alias dimsum.examples.iris.pseudo.sim_gen_rec_load_strong]
theorem sim_gen_rec_load_strong (π : Handle RecVal) (h : HeapState) (l : Loc) (v : RecVal)
    (Φ : Post RecVal) :
    ⊢ Tok h -∗ Inv h -∗ l ↦[Own] v -∗ (Tok h -∗ Inv h -∗ l ↦[Own] v -∗ Φ (Ret v)) -∗
      WP (rec_load heapI l) @ π {{ Φ }} := by
  iintro ht hh hl hw
  unfold rec_load
  sim_bind
  iapply HeapGet π _ h $$ ht
  iintro ht
  sim_norm
  ihave %he := heapUR_lookup Own h l (.own 1) v $$ hh hl
  rw [he,assume_option]
  iapply sim_gen_expr_stop
  iapply hw $$ ht hh hl

@[rocq_alias dimsum.examples.iris.pseudo.sim_gen_rec_load]
theorem sim_gen_rec_load (π : Handle RecVal) (l : Loc) (v : RecVal) (Φ : Post RecVal) :
    ⊢ HeapInv -∗ l ↦[Own] v -∗ (HeapInv -∗ l ↦[Own] v -∗ Φ (Ret v)) -∗
      WP (rec_load heapI l) @ π {{ Φ }} := by
  unfold pseudorec_ins ins_inv
  iintro ⟨%h,ht,hh⟩ hl hw
  iapply sim_gen_rec_load_strong π h l v Φ $$ ht hh hl
  iintro ht hh hl
  iapply hw $$ [ht hh] hl
  iexists h
  iframe

@[rocq_alias dimsum.examples.iris.pseudo.sim_gen_rec_store]
theorem sim_gen_rec_store {π : Handle RecVal} (v' : RecVal) (l : Loc) (v : RecVal) (Φ : Post RecVal) :
    ⊢ HeapInv -∗ l ↦[Own] v -∗ (HeapInv -∗ l ↦[Own] v' -∗ Φ (Ret v')) -∗
      WP (rec_store heapI l v') @ π {{ Φ }} := by
  unfold pseudorec_ins ins_inv
  iintro ⟨%h,ht,hh⟩ hl hw
  unfold rec_store
  sim_bind
  iapply HeapGet π _ h $$ ht
  iintro ht
  sim_norm
  ihave %he := heapUR_lookup Own h l (.own 1) v $$ hh hl
  rw [he,assume_option]
  sim_norm
  sim_bind
  iapply HeapSet π _ h (heap_update h l v') $$ ht
  iintro ht
  sim_norm
  imod heapUR_update Own v' h l v $$ hh hl with ⟨hh,hl⟩
  iapply sim_gen_expr_stop
  iapply hw $$ [ht hh] hl
  iexists heap_update h l v'
  iframe

@[rocq_alias dimsum.examples.iris.pseudo.sim_gen_rec_store_big]
theorem sim_gen_rec_store_big {π : Handle Unit} (m' m : GMap Loc RecVal) (Φ : Post Unit)
    (hd : (FiniteMap.dom_set m : GSet Loc) = FiniteMap.dom_set m') :
    ⊢ HeapInv -∗ ([∗map] l ↦ v ∈ m, l ↦[Own] v) -∗
      (HeapInv -∗ ([∗map] l ↦ v ∈ m', l ↦[Own] v) -∗ Φ (Ret ())) -∗
      WP (rec_store_big heapI m') @ π {{ Φ }} := by
  unfold pseudorec_ins ins_inv
  iintro ⟨%h,ht,hh⟩ hm hw
  unfold rec_store_big
  sim_bind
  iapply HeapGet π _ h $$ ht
  iintro ht
  sim_norm
  imod heapUR_update_big Own m' h m hd.symm $$ hh hm with ⟨hh,hm⟩
  iapply HeapSet π _ h (heap_update_big h m') $$ ht
  iintro ht
  iapply hw $$ [ht hh] hm
  iexists heap_update_big h m'
  iframe

@[rocq_alias dimsum.examples.iris.pseudo.sim_gen_rec_alloc]
theorem sim_gen_rec_alloc (π : Handle Loc) (n : Int) (Φ : Post Loc) :
    ⊢ HeapInv -∗
      (∀ l : Loc, ⌜l.2 = 0⌝ -∗ HeapInv -∗ l.1 ↦∗[Own] (zero_block n) -∗ Φ (Ret l)) -∗
      WP (rec_alloc heapI n) @ π {{ Φ }} := by
  unfold pseudorec_ins ins_inv
  iintro ⟨%h,ht,hh⟩ hw
  unfold rec_alloc
  sim_bind
  iapply HeapGet π _ h $$ ht
  iintro ht
  sim_norm
  sim_bind
  iapply HeapSet π _ h (heap_alloc h (heap_fresh ∅ h) n) $$ ht
  iintro ht
  sim_norm
  imod heapUR_alloc Own h (heap_fresh ∅ h) n (heap_fresh_is_fresh _ _) $$ hh with ⟨hh,hb⟩
  iapply sim_gen_expr_stop
  iapply hw $$ %(heap_fresh ∅ h) %((heap_fresh_is_fresh ∅ h).2.1) [ht hh] hb
  iexists heap_alloc h (heap_fresh ∅ h) n
  iframe

local notation "Source" R:max => DSHandler GF true Src (mtrans (Lang R))

@[rocq_alias dimsum.examples.iris.pseudo.sim_src_rec_scramble_heap]
theorem sim_src_rec_scramble_heap (π : Source Unit) (h h' : HeapState) (Φ : Post Unit) :
    ⊢ Tok h -∗ (Tok h' -∗ Φ (Ret ())) -∗ SRC (rec_scramble_heap heapI) @ π {{ Φ }} := by
  iintro ht hw
  unfold rec_scramble_heap
  sim_bind
  iapply sim_src_demonic (gs := IG) HeapState π _ h'
  sim_norm
  iapply HeapSet π Φ h h' $$ ht hw

@[rocq_alias dimsum.examples.iris.pseudo.sim_src_rec_valid]
theorem sim_src_rec_valid (π : Source Unit) (h : HeapState) (Φ : Post Unit) (l : Loc) (v : RecVal) :
    ⊢ Tok h -∗ Inv h -∗ l ↦[Own] v -∗
      (Tok h -∗ Inv h -∗ l ↦[Own] v -∗ Φ (Ret ())) -∗ SRC (rec_valid heapI l) @ π {{ Φ }} := by
  iintro ht hh hl hw
  unfold rec_valid
  sim_bind
  iapply HeapGet π _ h $$ ht
  iintro ht
  sim_norm
  ihave %he := heapUR_lookup Own h l (.own 1) v $$ hh hl
  rw [he]
  iapply sim_src_assert (gs := IG) ((some v).isSome = true) π _ rfl
  iapply hw $$ ht hh hl

end Rules

end PseudoRec

end DimSum.Examples
