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

section Operations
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

end Operations

@[rocq_alias dimsum.examples.iris.pseudo.pseudorecGS]
class PseudoRecGS (GF : BundledGFunctors.{2,2,2}) [ConstantG GF heapUR] {S : Type}
    (heapI : InState HeapState S) where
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

section Resources
variable {GF : BundledGFunctors.{2,2,2}} [DimsumGS GF] {S : Type} (heapI : InState HeapState S)
  [ConstantG GF heapUR] [rc : PseudoRecGS GF heapI]
local bi (IProp GF)

abbrev pseudorec_own := bi_own_own (GF := GF) (A := heapUR) rc.pseudorec_heap_name

abbrev pseudorec_mod_lang (R : Type) :=
  pseudo_mod_lang (GF := GF) (pseudo_rec_fn heapI rc.pseudorec_fns) R

abbrev pseudorec_token := ins_token (ig := rc.pseudorec_pseudoGS.pseudogs_ins_globalg)
  (n := pseudorec_heapN) (INV := heapUR_inv (pseudorec_own (GF := GF) heapI)) heapI

end Resources

@[rocq_alias dimsum.examples.iris.pseudo.rec_pseudo_waiting]
def rec_pseudo_waiting {ts : TgtSrc} {S : Type} (heapI : InState HeapState S)
    {GF : BundledGFunctors.{2,2,2}} [DimsumGS GF] [ConstantG GF heapUR]
    [rc : PseudoRecGS GF heapI] (accept : Bool)
    (π : DSHandler (GF := GF) true ts (mtrans (pseudorec_mod_lang (GF := GF) heapI RecEvent)))
    (Φ : RecVal → HeapState → IProp GF) : IProp GF :=
  iprop(∀ h, pseudorec_token (GF := GF) heapI h -∗
    pseudo_waiting (pg := rc.pseudorec_pseudoGS) accept erreturn_sel π (fun x =>
      iprop(∃ h', pseudorec_token (GF := GF) heapI h' ∗ Φ x.1 x.2)))

section Rules
variable {GF : BundledGFunctors.{2,2,2}} [DimsumGS GF] {S : Type} (heapI : InState HeapState S)
  [ConstantG GF heapUR] [rc : PseudoRecGS GF heapI] {ts : TgtSrc}
local bi (IProp GF)
local notation "E" => pseudoE RecEvent S

@[rocq_alias dimsum.examples.iris.pseudo.pseudorec_inv]
abbrev pseudorec_inv := heapUR_inv (pseudorec_own (GF := GF) heapI)

variable {heapI}
local notation "F" => pseudo_rec_fn heapI rc.pseudorec_fns
local notation "GS" => rc.pseudorec_pseudoGS.pseudogs_ins_globalg
local notation "Lang" => pseudorec_mod_lang (GF := GF) heapI
local notation "Handle" R:max => DSHandler (GF := GF) true ts (mtrans (Lang R))
local notation "Post" R:max => itree E R → IProp GF
local notation "Tok" => pseudorec_token (GF := GF) heapI
local notation "Inv" => pseudorec_inv (GF := GF) heapI
local notation "Own" => pseudorec_own (GF := GF) heapI
local notation "HeapGet" => sim_gen_getInS heapI pseudorec_heapN Inv
local notation "HeapSet" => sim_gen_setInS heapI pseudorec_heapN Inv

@[rocq_alias dimsum.examples.iris.pseudo.sim_gen_rec_pseudo_init]
theorem sim_gen_rec_pseudo_init (π : Handle RecEvent) (s : S) (h : HeapState) :
    ⊢ π.ds_handler_name ⤳ - -∗
      ins_state_interp (ig := GS) s -∗ Tok h -∗
      rec_pseudo_waiting heapI true π (fun _ _ => False/True{ts}) -∗
      (↓ᵢ(pseudo_itree F),s) ≈≈> π := by
  iintro hγ hs ht hw
  unfold rec_pseudo_waiting
  iapply sim_gen_pseudo_init F π s $$ hγ hs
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
          pseudo_waiting accept erreturn_sel π
            (fun x => iprop(∃ h', Tok h' ∗ P x.1 x.2)) }} := by
  iintro ht hw
  conv => rhs; arg -2; simp only [pseudo_rec_fn,hf,assume_option]
  sim_norm
  sim_bind
  iapply HeapSet ts π _ h₀ h $$ ht
  iintro ht
  sim_norm
  sim_bind
  ihave hw := hw $$ ht
  iapply sim_gen_expr_wand $$ hw
  iintro %t ⟨%v,%h',%he,ht,hs⟩
  subst t
  sim_norm
  sim_bind
  iapply HeapGet ts π _ h' $$ ht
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
  iapply pseudo_waiting_intro F π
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
    (π : DSHandler (GF := GF) true Src (mtrans (Lang RecEvent))) (P : RecVal → HeapState → IProp GF) :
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
  iapply HeapGet ts π _ h $$ ht
  iintro ht
  sim_norm
  sim_bind
  iapply sim_gen_expr_None
  imod hw with hw
  have hn : ∀ x, ¬ (F).pfn_sel (ERCall f vs h ()) x := by
    rintro ⟨⟨g,ws⟩,h'⟩ ⟨he,hg⟩
    obtain ⟨rfl,rfl,rfl,_⟩ := RecEvent.ERCall.inj he
    simp [hf] at hg
  iapply sim_gen_pcall_ext F erreturn_sel π accept _ _ erreturn_sel_inj hn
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
  iapply sim_gen_assume ts (R h h') π
  iapply ts_star_wand_wand $$ hr
  iintro hw
  imodintro
  sim_norm
  sim_bind
  iapply HeapSet ts π _ h₀ h' $$ ht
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
  iapply HeapGet ts π _ h $$ ht
  iintro ht
  sim_norm
  sim_bind
  iapply sim_gen_pcall_int F ((f,vs),h) erreturn_sel π accept (ERCall f vs h ()) _
    (pseudo_rec_fn_sel_inj _ _ _) ⟨rfl,by simp [hf]⟩
  conv => rhs; arg -2; simp only [pseudo_rec_fn,hf,assume_option]
  sim_norm
  sim_bind
  iapply HeapSet ts π _ h h $$ ht
  iintro ht
  sim_norm
  sim_bind
  ihave hw := hw $$ ht
  iapply sim_gen_expr_wand $$ hw
  iintro %t ⟨%v,%h',%he,ht,hr⟩
  subst t
  sim_norm
  sim_bind
  iapply HeapGet ts π _ h' $$ ht
  iintro ht
  sim_norm
  iapply sim_gen_expr_stop
  iexists ERReturn v h' ()
  isplit
  · ipureintro; rfl
  iapply sel_checkI_true (v,h') ts erreturn_sel (ERReturn v h' ()) _ (erreturn_sel_inj _) rfl
  sim_norm
  sim_bind
  iapply sim_gen_assume ts (R h h') π
  iapply ts_star_wand_wand $$ hr
  iintro hw
  imodintro
  sim_norm
  sim_bind
  iapply HeapSet ts π _ h' h' $$ ht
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
  iapply HeapGet ts π _ h $$ ht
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
  iapply HeapGet ts π _ h $$ ht
  iintro ht
  sim_norm
  ihave %he := heapUR_lookup Own h l (.own 1) v $$ hh hl
  rw [he,assume_option]
  sim_norm
  sim_bind
  iapply HeapSet ts π _ h (heap_update h l v') $$ ht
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
  iapply HeapGet ts π _ h $$ ht
  iintro ht
  sim_norm
  imod heapUR_update_big Own m' h m hd.symm $$ hh hm with ⟨hh,hm⟩
  iapply HeapSet ts π _ h (heap_update_big h m') $$ ht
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
  iapply HeapGet ts π _ h $$ ht
  iintro ht
  sim_norm
  sim_bind
  iapply HeapSet ts π _ h (heap_alloc h (heap_fresh ∅ h) n) $$ ht
  iintro ht
  sim_norm
  imod heapUR_alloc Own h (heap_fresh ∅ h) n (heap_fresh_is_fresh _ _) $$ hh with ⟨hh,hb⟩
  iapply sim_gen_expr_stop
  iapply hw $$ %(heap_fresh ∅ h) %((heap_fresh_is_fresh ∅ h).2.1) [ht hh] hb
  iexists heap_alloc h (heap_fresh ∅ h) n
  iframe

local notation "Source" R:max => DSHandler (GF := GF) true Src (mtrans (Lang R))

@[rocq_alias dimsum.examples.iris.pseudo.sim_src_rec_scramble_heap]
theorem sim_src_rec_scramble_heap (π : Source Unit) (h h' : HeapState) (Φ : Post Unit) :
    ⊢ Tok h -∗ (Tok h' -∗ Φ (Ret ())) -∗ SRC (rec_scramble_heap heapI) @ π {{ Φ }} := by
  iintro ht hw
  unfold rec_scramble_heap
  sim_bind
  iapply sim_src_demonic HeapState π _ h'
  sim_norm
  iapply HeapSet Src π Φ h h' $$ ht hw

@[rocq_alias dimsum.examples.iris.pseudo.sim_src_rec_valid]
theorem sim_src_rec_valid (π : Source Unit) (h : HeapState) (Φ : Post Unit) (l : Loc) (v : RecVal) :
    ⊢ Tok h -∗ Inv h -∗ l ↦[Own] v -∗
      (Tok h -∗ Inv h -∗ l ↦[Own] v -∗ Φ (Ret ())) -∗ SRC (rec_valid heapI l) @ π {{ Φ }} := by
  iintro ht hh hl hw
  unfold rec_valid
  sim_bind
  iapply HeapGet Src π _ h $$ ht
  iintro ht
  sim_norm
  ihave %he := heapUR_lookup Own h l (.own 1) v $$ hh hl
  rw [he]
  iapply sim_src_assert ((some v).isSome = true) π _ rfl
  iapply hw $$ ht hh hl

end Rules

section Echo
variable {S : Type}
local notation "E" => pseudoE RecEvent S
local prefix:max "ι" => Ident.ofString

@[rocq_alias dimsum.examples.iris.pseudo.echo_pseudo]
def echo_pseudo (heapI : InState HeapState S) (hrel : HeapState → HeapState → Prop)
    (ub : Bool) (args : List RecVal) : itree E RecVal :=
  ITree.bind (assume (args = [])) fun _ =>
  ITree.bind (if ub then rec_scramble_heap heapI else Ret ()) fun _ =>
  ITree.bind (rec_call heapI false hrel ι"getc" []) fun v =>
  ITree.bind (if ub then rec_scramble_heap heapI else Ret ()) fun _ =>
  ITree.bind (rec_call heapI false hrel ι"putc" [v]) fun v =>
  if ub then UB else Ret v

@[rocq_alias dimsum.examples.iris.pseudo.echo_fn]
def echo_fn (heapI : InState HeapState S) (hrel : HeapState → HeapState → Prop) (ub : Bool) :
    PseudoFn RecEvent S :=
  pseudo_rec_fn heapI (<[ι"echo" := echo_pseudo heapI hrel ub]>∅)

@[rocq_alias dimsum.examples.iris.pseudo.echo_itree]
def echo_itree : itree (moduleE rec_event Unit) void :=
  ITree.forever (
    ITree.bind (demonic RecEvent) fun e =>
    ITree.bind (visible (Incoming,e)) fun _ =>
    match e with
    | ERCall f vs h ς =>
      ITree.bind (assume (f = ι"echo")) fun _ =>
      ITree.bind (assume (vs = [])) fun _ =>
      ITree.bind (visible (Outgoing,ERCall ι"getc" [] h ς)) fun _ =>
      ITree.bind (demonic RecEvent) fun e =>
      ITree.bind (visible (Incoming,e)) fun _ =>
      match e with
      | ERReturn v h' ς' =>
        ITree.bind (assume (h = h')) fun _ =>
        ITree.bind (assume (ς = ς')) fun _ =>
        ITree.bind (visible (Outgoing,ERCall ι"putc" [v] h' ς')) fun _ =>
        ITree.bind (demonic RecEvent) fun e =>
        ITree.bind (visible (Incoming,e)) fun _ =>
        match e with
        | ERReturn w h'' ς'' =>
          ITree.bind (assume (h' = h'')) fun _ =>
          ITree.bind (assume (ς' = ς'')) fun _ =>
          ITree.bind (visible (Outgoing,ERReturn w h'' ς'')) fun _ =>
          Ret ()
        | _ => UB
      | _ => UB
    | _ => UB)

local notation "EchoF" => echo_fn inState_id Eq false
local notation "EchoP" => pseudo_itree EchoF
local notation "Pm" => itree_trans rec_event HeapState
local notation "Im" => itree_trans rec_event Unit
local notation "PE" => pseudoE RecEvent HeapState
local notation "ME" => moduleE rec_event HeapState
local notation "PT" => itree ME void
local notation "RecH" => recursive' (pseudo_sem EchoF)

-- Keep the continuation abstract when reducing the interpreted loop.
-- Each of the following local step instances derives a directed tree
-- comparison, before either trace proof selects or inverts a branch.
private def echo_run {A : Type _} (t : itree PE A) (k : A → PT) : PT :=
  ITree.bind (interp RecH t) k

private theorem echo_bind {A : Type _} {B : Type _} (t : itree PE A) (f : A → itree PE B) (k : B → PT) :
    echo_run (ITree.bind t f) k = echo_run t (fun x => echo_run (f x) k) := by
  unfold echo_run
  rw [interp_bind,ITree.bind_bind]

private theorem echo_ret {A : Type _} (x : A) (k : A → PT) :
    echo_run (Ret x) k = k x := by
  rw [echo_run,interp_ret,ITree.bind_ret_l]

private theorem echo_effect {A : Type _} {t : itree PE A} {u : itree ME A}
    {k l : A → PT} [ht : ITreeToTranslate t (⟨fun _ e => inr1 e⟩ : ME -< PE) u]
    (h : ∀ x, k x ≳ l x) : echo_run t k ≳ ITree.bind u l :=
  eqit_bind (itree_tstep_interp_rec_inr (pseudo_sem EchoF) t u true).itree_tstep_proof h

private def echo_finish (b : Bool) (k : RecEvent → PT) (e : RecEvent) : PT :=
  ITree.bind (visible (Outgoing,e)) fun _ => Tau (echo_run (pseudo_wait EchoF b) k)

private def echo_dispatch (e : RecEvent) (k : RecEvent → PT) : PT :=
  echo_run (sel_check (EchoF).pfn_sel e) fun x => echo_run ((EchoF).pfn x) k

@[local instance] private theorem echo_wait_step (b : Bool) (k : RecEvent → PT) :
    ITreeTStep true (echo_run (pseudo_wait EchoF b) k)
      (ITree.bind (demonic RecEvent) fun e =>
       ITree.bind (visible (Incoming,e)) fun _ =>
       ITree.bind (angelic (ULift.{0} Bool)) fun i =>
       if i.down then k e else
       ITree.bind (assume b) fun _ => echo_dispatch e (echo_finish b k)) where
  itree_tstep_proof := by
    conv => lhs; arg 1; rw [pseudo_wait,ITree.unfold_iter]
    rw [echo_bind,pseudo_wait_body,echo_bind]
    apply echo_effect
    intro e
    rw [echo_bind]
    apply echo_effect
    intro
    rw [echo_bind]
    apply echo_effect
    rintro ⟨(_|_)⟩
    · simp only [Bool.false_eq_true,ite_false,echo_bind]
      apply echo_effect
      intro
      unfold echo_dispatch
      apply eqit_bind (eqit_refl _)
      intro x
      apply eqit_bind (eqit_refl _)
      intro v
      rw [echo_finish]
      apply echo_effect
      intro
      rw [echo_ret,ITree.onLeft,echo_run,interp_tau,ITree.bind_tau]
      exact eqit_refl _
    · simp only [ite_true, ITree.onLeft,echo_ret]
      exact eqit_refl _

local notation "EchoMap" => (<[ι"echo" := echo_pseudo inState_id Eq false]>∅
  : GMap Ident (PseudoRecFn HeapState))

private def echo_exit (k : RecEvent → PT) (v : RecVal) : PT :=
  ITree.bind get_state fun h => k (ERReturn v h ())

@[local instance] private theorem echo_dispatch_step (e : RecEvent) (k : RecEvent → PT) :
    ITreeTStep true (echo_dispatch e k)
      (ITree.bind (angelic ((Ident × List RecVal) × HeapState)) fun x =>
       ITree.bind (assume ((EchoF).pfn_sel e x)) fun _ =>
       ITree.bind (assume_option (EchoMap !! x.1.1)) fun fn =>
       ITree.bind (get_state (S := HeapState)) fun _ => ITree.bind (set_state x.2) fun _ =>
         echo_run (fn x.1.2) (echo_exit k)) where
  itree_tstep_proof := by
    unfold echo_dispatch echo_fn pseudo_rec_fn
    dsimp only
    rw [sel_check,echo_bind]
    apply echo_effect
    intro x
    rw [echo_bind]
    apply echo_effect
    intro
    rw [echo_ret]
    rw [echo_bind]
    apply echo_effect
    intro fn
    rw [echo_bind,setInS,modify_state,echo_bind]
    apply echo_effect
    intro
    apply echo_effect
    intro
    rw [echo_bind]
    apply eqit_bind (eqit_refl _)
    intro v
    rw [echo_bind,getInS,echo_bind,echo_exit]
    apply echo_effect
    intro
    rw [echo_ret,echo_ret]
    exact eqit_refl _

@[local instance] private theorem echo_exit_step (k : RecEvent → PT) (v : RecVal) :
    ITreeTStep true (echo_exit k v) (ITree.bind get_state fun h => k (ERReturn v h ())) :=
  ⟨eqit_refl _⟩

@[local instance] private theorem echo_finish_step (b : Bool) (k : RecEvent → PT) (e : RecEvent) :
    ITreeTStep true (echo_finish b k e)
      (ITree.bind (visible (Outgoing,e)) fun _ => Tau (echo_run (pseudo_wait EchoF b) k)) :=
  ⟨eqit_refl _⟩

private def echo_reply (h : HeapState) (k : RecVal → PT) (e : RecEvent) : PT :=
  echo_run (sel_check erreturn_sel e) fun x =>
    echo_run (ITree.bind (assume (h = x.2)) fun _ =>
      ITree.bind (setInS inState_id x.2) fun _ => Ret x.1) k

@[local instance] private theorem echo_reply_step (h : HeapState) (k : RecVal → PT) (e : RecEvent) :
    ITreeTStep true (echo_reply h k e)
      (ITree.bind (angelic (RecVal × HeapState)) fun x =>
       ITree.bind (assume (erreturn_sel e x)) fun _ =>
       ITree.bind (assume (h = x.2)) fun _ =>
       ITree.bind (get_state (S := HeapState)) fun _ =>
       ITree.bind (set_state x.2) fun _ => k x.1) where
  itree_tstep_proof := by
    rw [echo_reply,sel_check,echo_bind]
    apply echo_effect
    intro x
    rw [echo_bind]
    apply echo_effect
    intro
    rw [echo_ret,echo_bind]
    apply echo_effect
    intro
    rw [echo_bind,setInS,modify_state,echo_bind]
    apply echo_effect
    intro
    apply echo_effect
    intro
    rw [echo_ret]
    exact eqit_refl _

private theorem echo_recursive (e : RecEvent) (k : RecEvent → PT) :
    echo_run (ITree.call (e,false)) k ≳ echo_run (pseudo_sem EchoF (e,false)) k := by
  unfold echo_run
  rw [eq_itree_eq (interp_recursive'_call_eq _ _),ITree.bind_tau,
      ITree.bind_bind,eq_itree_eq (rec'_as_interp_eq _ _)]
  apply eqit_tau_l
  apply eqit_bind (eqit_refl _)
  intro x
  rw [ITree.bind_tau,ITree.bind_ret_l]
  exact tau_euttge _

private theorem echo_select (e : RecEvent) (k : RecEvent → PT) :
    echo_run (ITree.call (e,false)) k ≳
      (ITree.bind (angelic (ULift.{0} Bool)) fun i =>
       if i.down then echo_dispatch e k else
       ITree.bind (assume (∀ x, ¬ (EchoF).pfn_sel e x)) fun _ =>
       ITree.bind (visible (Outgoing,e)) fun _ =>
       echo_run (pseudo_wait EchoF false) k) := by
  apply (echo_recursive e k).trans
  rw [pseudo_sem,sel_select,echo_bind,echo_bind]
  apply echo_effect
  rintro ⟨(_|_)⟩
  · simp only [Bool.false_eq_true,ite_false,echo_bind]
    apply echo_effect
    intro
    rw [echo_ret]
    dsimp only
    rw [echo_bind]
    apply echo_effect
    intro
    exact eqit_refl _
  · simp only [ite_true,echo_bind,echo_dispatch]
    apply eqit_bind (eqit_refl _)
    intro x
    rw [echo_ret]
    dsimp only
    rw [echo_bind]
    apply eqit_bind (eqit_refl _)
    intro y
    rw [echo_ret]
    exact eqit_refl _

@[local instance] private theorem echo_call_step (f : Ident) (vs : List RecVal) (k : RecVal → PT) :
    ITreeTStep true (echo_run (rec_call inState_id false Eq f vs) k)
      (ITree.bind get_state fun h =>
       ITree.bind (angelic (ULift.{0} Bool)) fun i =>
       let e := ERCall f vs h ()
       if i.down then echo_dispatch e (echo_reply h k) else
       ITree.bind (assume (∀ x, ¬ (EchoF).pfn_sel e x)) fun _ =>
       ITree.bind (visible (Outgoing,e)) fun _ =>
       echo_run (pseudo_wait EchoF false) (echo_reply h k)) where
  itree_tstep_proof := by
    rw [rec_call,echo_bind,getInS,echo_bind]
    apply echo_effect
    intro h
    rw [echo_ret,echo_bind,pcall,echo_bind]
    exact echo_select (ERCall f vs h ()) (echo_reply h k)

@[local instance] private theorem echo_body_step (vs : List RecVal) (k : RecVal → PT) :
    ITreeTStep true (echo_run (echo_pseudo inState_id Eq false vs) k)
      (ITree.bind (assume (vs = [])) fun _ =>
       echo_run (rec_call inState_id false Eq ι"getc" []) fun v =>
       echo_run (rec_call inState_id false Eq ι"putc" [v]) k) where
  itree_tstep_proof := by
    rw [echo_pseudo,echo_bind]
    apply echo_effect
    intro
    simp only [Bool.false_eq_true,ite_false,echo_bind,echo_ret]
    exact eqit_refl _

private theorem echo_external {f : Ident} (hne : ι"echo" ≠ f) (vs : List RecVal) (h : HeapState) :
    ∀ x, ¬ (EchoF).pfn_sel (ERCall f vs h ()) x := by
  rintro ⟨⟨g,ws⟩,h'⟩ ⟨he,hg⟩
  obtain ⟨rfl,_,_,_⟩ := RecEvent.ERCall.inj he
  simp only [get?_insert_ne hne,get?_empty] at hg
  contradiction

local macro "echo_clear" : tactic =>
  `(tactic| (
    unfold itree_mod_rel
    try dsimp only
    intro t ht
    try simp only [Bool.false_eq_true, ite_false, ite_true] at ht
    haveI : ITreeModEq t _ := ⟨ht⟩))

@[rocq_alias dimsum.examples.iris.pseudo.echo_pseudo_refines_echo_itree]
theorem echo_pseudo_refines_echo_itree :
    trefines (itree_mod EchoP ∅) (itree_mod echo_itree ()) := by
  apply tsim_implies_trefines
  intro n
  change (↓ᵢEchoP,∅) ⪯{Pm, Im, n, false} (↓ᵢecho_itree,())
  refine tsim_remember (mi := Pm) (ms := Im) (fun _ p i => p.1 ⊒ ↓ᵢEchoP ∧ i.1 ⊒ ↓ᵢecho_itree) _ _ _ _
    ⟨Std.Refl.refl _,Std.Refl.refl _⟩ (fun _ _ _ _ _ => id) ?_
  rintro m _ ih ⟨p,s⟩ ⟨i,⟨⟩⟩ ⟨hp,hi⟩
  change p ⊒ ↓ᵢEchoP at hp
  change i ⊒ ↓ᵢecho_itree at hi
  unfold echo_itree at hi
  haveI : ITreeModEq p (echo_run (pseudo_wait EchoF true) (fun _ => UB)) := ⟨hp⟩
  haveI : ITreeModEq i _ := ⟨hi⟩
  tstep_i; intro e; echo_clear
  tstep_i; echo_clear
  tstep_s; echo_clear
  tstep_s; refine ⟨e,?_⟩; echo_clear
  tstep_s; refine ⟨rfl,?_⟩; echo_clear

  cases e with
  | ERReturn => tstep_s
  | ERCall f vs h ς =>
    tstep_s; intro hf; echo_clear
    tstep_s; intro hvs; echo_clear
    subst f vs
    cases ς
    tstep_i; refine ⟨⟨false⟩,?_⟩; echo_clear
    tstep_i; refine ⟨trivial,?_⟩; echo_clear
    tstep_i; refine ⟨((ι"echo",[]),h),?_⟩; echo_clear
    tstep_i
    refine ⟨⟨rfl,?_⟩,?_⟩
    · rw [get?_insert_eq rfl]
      rfl
    echo_clear
    tstep_i
    refine ⟨_,get?_insert_eq rfl,?_⟩; echo_clear
    tstep_i; echo_clear
    tstep_i; echo_clear
    tstep_i; refine ⟨rfl,?_⟩; echo_clear
    tstep_i; echo_clear
    tstep_i; refine ⟨⟨false⟩,?_⟩; echo_clear
    tstep_i; refine ⟨echo_external (by decide) [] h,?_⟩; echo_clear
    tstep_i; echo_clear
    tstep_s; refine ⟨rfl,?_⟩; echo_clear
    tstep_i; intro e; echo_clear
    tstep_i; echo_clear
    tstep_s; refine ⟨e,?_⟩; echo_clear
    tstep_s; refine ⟨rfl,?_⟩; echo_clear
    cases e with
    | ERCall => tstep_s
    | ERReturn v h₁ ς =>
      tstep_s; intro he; echo_clear
      tstep_s; intro _; echo_clear
      subst h₁
      cases ς
      tstep_i; refine ⟨⟨true⟩,?_⟩; echo_clear
      tstep_i; refine ⟨(v,h),?_⟩; echo_clear
      tstep_i; refine ⟨rfl,?_⟩; echo_clear
      tstep_i; refine ⟨trivial,?_⟩; echo_clear
      tstep_i; echo_clear
      tstep_i; echo_clear
      tstep_i; echo_clear
      tstep_i; refine ⟨⟨false⟩,?_⟩; echo_clear
      tstep_i; refine ⟨echo_external (by decide) [v] h,?_⟩; echo_clear
      tstep_i; echo_clear
      tstep_s; refine ⟨rfl,?_⟩; echo_clear
      tstep_i; intro e; echo_clear
      tstep_i; echo_clear
      tstep_s; refine ⟨e,?_⟩; echo_clear
      tstep_s; refine ⟨rfl,?_⟩; echo_clear

      cases e with
      | ERCall => tstep_s
      | ERReturn w h₂ ς =>
        tstep_s; intro he; echo_clear
        tstep_s; intro _; echo_clear
        subst h₂
        cases ς
        tstep_i; refine ⟨⟨true⟩,?_⟩; echo_clear
        tstep_i; refine ⟨(w,h),?_⟩; echo_clear
        tstep_i; refine ⟨rfl,?_⟩; echo_clear
        tstep_i; refine ⟨trivial,?_⟩; echo_clear
        tstep_i; echo_clear
        tstep_i; echo_clear
        tstep_i; echo_clear
        tstep_i; echo_clear
        tstep_s; refine ⟨rfl,?_⟩; echo_clear
        tstep_s; echo_clear
        tstep_i; echo_clear
        refine ih m _ _ (o_le.refl _) ⟨?_,?_⟩ <;> assumption

@[rocq_alias dimsum.examples.iris.pseudo.echo_itree_refines_echo_pseudo]
theorem echo_itree_refines_echo_pseudo :
    trefines (itree_mod echo_itree ()) (itree_mod EchoP ∅) := by
  apply tsim_implies_trefines
  intro n
  change (↓ᵢecho_itree,()) ⪯{Im, Pm, n, false} (↓ᵢEchoP,∅)
  refine tsim_remember (mi := Im) (ms := Pm) (fun _ i p => p.1 ⊒ ↓ᵢEchoP ∧ i.1 ⊒ ↓ᵢecho_itree) _ _ _ _
    ⟨Std.Refl.refl _,Std.Refl.refl _⟩ (fun _ _ _ _ _ => id) ?_
  rintro m _ ih ⟨i,⟨⟩⟩ ⟨p,s⟩ ⟨hp,hi⟩
  change p ⊒ ↓ᵢEchoP at hp
  change i ⊒ ↓ᵢecho_itree at hi
  unfold echo_itree at hi
  haveI : ITreeModEq p (echo_run (pseudo_wait EchoF true) (fun _ => UB)) := ⟨hp⟩
  haveI : ITreeModEq i _ := ⟨hi⟩
  tstep_i; echo_clear
  tstep_i; intro e; echo_clear
  tstep_i; echo_clear
  tstep_s; refine ⟨e,?_⟩; echo_clear
  tstep_s; refine ⟨rfl,?_⟩; echo_clear
  tstep_s; rintro ⟨(_|_)⟩ <;> echo_clear
  · tstep_s; intro _; echo_clear
    tstep_s; rintro ⟨⟨f,vs⟩,h⟩; echo_clear
    tstep_s; rintro ⟨rfl,hf⟩; echo_clear
    obtain rfl : ι"echo" = f := by
      apply Classical.byContradiction
      intro hne
      simp only [get?_insert_ne hne,get?_empty] at hf
      contradiction
    tstep_s; intro fn hfn; echo_clear
    rw [get?_insert_eq rfl] at hfn
    obtain rfl := Option.some.inj hfn
    tstep_s; echo_clear
    tstep_s; echo_clear
    tstep_s; intro he; echo_clear
    subst vs
    tstep_i; refine ⟨rfl,?_⟩; echo_clear
    tstep_i; refine ⟨trivial,?_⟩; echo_clear
    tstep_i; echo_clear
    tstep_s; echo_clear
    tstep_s; rintro ⟨(_|_)⟩ <;> echo_clear
    · tstep_s; intro _; echo_clear
      tstep_s; refine ⟨rfl,?_⟩; echo_clear
      tstep_i; intro e; echo_clear
      tstep_i; echo_clear
      tstep_s; refine ⟨e,?_⟩; echo_clear
      tstep_s; refine ⟨rfl,?_⟩; echo_clear
      tstep_s; rintro ⟨(_|_)⟩ <;> echo_clear
      · tstep_s; intro hf; contradiction
      tstep_s; rintro ⟨v,g⟩; echo_clear
      tstep_s; intro he; echo_clear
      change e = ERReturn v g () at he
      subst e
      tstep_s; intro he; echo_clear
      subst g
      tstep_i; refine ⟨rfl,?_⟩; echo_clear
      tstep_i; refine ⟨trivial,?_⟩; echo_clear
      tstep_i; echo_clear
      tstep_s; echo_clear
      tstep_s; echo_clear
      tstep_s; echo_clear
      tstep_s; rintro ⟨(_|_)⟩ <;> echo_clear
      · tstep_s; intro _; echo_clear
        tstep_s; refine ⟨rfl,?_⟩; echo_clear
        tstep_i; intro e; echo_clear
        tstep_i; echo_clear
        tstep_s; refine ⟨e,?_⟩; echo_clear
        tstep_s; refine ⟨rfl,?_⟩; echo_clear
        tstep_s; rintro ⟨(_|_)⟩ <;> echo_clear
        · tstep_s; intro hf; contradiction
        tstep_s; rintro ⟨w,g⟩; echo_clear
        tstep_s; intro he; echo_clear
        change e = ERReturn w g () at he
        subst e
        tstep_s; intro he; echo_clear
        subst g
        tstep_i; refine ⟨rfl,?_⟩; echo_clear
        tstep_i; refine ⟨trivial,?_⟩; echo_clear
        tstep_i; echo_clear
        tstep_s; echo_clear
        tstep_s; echo_clear
        tstep_s; echo_clear
        tstep_s; refine ⟨rfl,?_⟩; echo_clear
        tstep_s; echo_clear
        tstep_i; echo_clear
        refine ih m _ _ (o_le.refl _) ⟨?_,?_⟩ <;> assumption
      · tstep_s; intro x; echo_clear
        tstep_s; intro hx; exact (echo_external (by decide) [v] h x hx).elim
    · tstep_s; intro x; echo_clear
      tstep_s; intro hx; exact (echo_external (by decide) [] h x hx).elim
  · tstep_s

end Echo

section EchoRules
local prefix:max "ι" => Ident.ofString
variable {GF : BundledGFunctors.{2,2,2}} [DimsumGS GF] {S : Type} {heapI : InState HeapState S}
  [ConstantG GF heapUR] [rc : PseudoRecGS GF heapI]
local notation "E" => pseudoE RecEvent S
local bi (IProp GF)
local notation "Lang" => pseudorec_mod_lang (GF := GF) heapI
local notation "Post" R:max => itree E R → IProp GF
local notation "Tok" => pseudorec_token (GF := GF) heapI
local notation "Inv" => pseudorec_inv (GF := GF) heapI
local notation "HeapInv" => pseudorec_ins (GF := GF) heapI
local notation "EchoHandler" ts:max => DSHandler (GF := GF) true ts (mtrans (Lang RecVal))

@[rocq_alias dimsum.examples.iris.pseudo.sim_tgt_echo_spec]
theorem sim_tgt_echo_spec (π : EchoHandler Tgt) (Φ : Post RecVal) (vs : List RecVal)
    (hg : rc.pseudorec_fns !! ι"getc" = none) (hp : rc.pseudorec_fns !! ι"putc" = none) :
    ⊢ HeapInv -∗
      (⌜vs = []⌝ ∗
       ▷ₒ ∀ h, Inv h ~[- @ π]~> |~[(¡ ERCall ι"getc" [] h ()) @ π]~>
       ∀ e, |~[(¿ e) @ π]~> ∃ v h, ⌜e = ERReturn v h ()⌝ ∗ Inv h ∗
       ∀ h, Inv h ~[- @ π]~> |~[(¡ ERCall ι"putc" [v] h ()) @ π]~>
       ∀ e, |~[(¿ e) @ π]~> ∃ v h, ⌜e = ERReturn v h ()⌝ ∗ Inv h ∗
       (HeapInv -∗ Φ (Ret v))) -∗
      TGT (echo_pseudo heapI (fun _ _ => True) false vs) @ π {{ Φ }} := by
  unfold pseudorec_ins ins_inv
  iintro ⟨%h,ht,hi⟩ ⟨%he,hw⟩
  subst vs
  unfold echo_pseudo
  simp only [Bool.false_eq_true,ite_false]
  sim_bind
  iapply sim_tgt_assume True π _ trivial
  imodintro
  sim_norm
  sim_norm
  sim_bind
  iapply sim_gen_rec_call_ext π ι"getc" _ [] _ false h hg $$ ht
  imod hw $$ %h hi with hw
  imod hw with hw
  iapply rec_pseudo_waiting_intro_return
  simp only [ts_all_ex,ts_ord_later,ts_star_wand]
  iintro %e !>
  imod hw $$ %e with ⟨%v,%h',%he,hi,hw⟩
  subst e
  iexists v,h'
  isplit
  · ipureintro; rfl
  isplit
  · ipureintro; trivial
  iintro !> ht
  sim_norm
  sim_norm
  sim_bind
  iapply sim_gen_rec_call_ext π ι"putc" _ [v] _ false h' hp $$ ht
  imod hw $$ %h' hi with hw
  imod hw with hw
  iapply rec_pseudo_waiting_intro_return
  simp only [ts_all_ex,ts_ord_later,ts_star_wand]
  iintro %e !>
  imod hw $$ %e with ⟨%w,%h'',%he,hi,hw⟩
  subst e
  iexists w,h''
  isplit
  · ipureintro; rfl
  isplit
  · ipureintro; trivial
  iintro !> ht
  sim_norm
  iapply sim_gen_expr_stop
  iapply hw
  iexists h''
  iframe

@[rocq_alias dimsum.examples.iris.pseudo.sim_src_echo_spec]
theorem sim_src_echo_spec (π : EchoHandler Src) (Φ : Post RecVal) (vs : List RecVal) (h : HeapState)
    (hg : rc.pseudorec_fns !! ι"getc" = none) (hp : rc.pseudorec_fns !! ι"putc" = none) :
    ⊢ Tok h -∗
      (⌜vs = []⌝ -∗
       |~[- @ π]~> ∃ h, Inv h ∗ (Inv h ~[(¡ ERCall ι"getc" [] h ()) @ π]~>
       ∃ e, |~[(¿ e) @ π]~> ∀ v, ⌜e = ERReturn v h ()⌝ -∗ |~[- @ π]~> ∃ h, Inv h ∗
       (Inv h ~[- @ π]~> |~[(¡ ERCall ι"putc" [v] h ()) @ π]~>
       ∃ e, |~[(¿ e) @ π]~> ∀ v, ⌜e = ERReturn v h ()⌝ -∗ Inv h ∗
       (HeapInv -∗ True)))) -∗
      SRC (echo_pseudo heapI Eq true vs) @ π {{ Φ }} := by
  iintro ht hw
  unfold echo_pseudo
  simp only [ite_true]
  sim_bind
  iapply sim_src_assume _ π
  iintro %he
  sim_norm
  sim_bind
  iapply sim_gen_expr_None
  imod hw $$ %he with ⟨%h₁,hi,hw⟩
  iapply sim_src_rec_scramble_heap π h h₁ $$ ht
  iintro ht
  sim_norm
  sim_bind
  iapply sim_gen_rec_call_ext π ι"getc" _ [] _ false h₁ hg $$ ht
  imodintro
  imod hw $$ hi with ⟨%e,hw⟩
  iapply rec_pseudo_waiting_src_intro_return
  iexists e
  imod hw with hw
  simp only [ts_star_wand]
  iintro %v %h' %he' %hh !> ht
  subst e h'
  iapply sim_gen_expr_None
  imod hw $$ %v %rfl with ⟨%h₂,hi,hw⟩
  sim_norm
  sim_bind
  iapply sim_src_rec_scramble_heap π h₁ h₂ $$ ht
  iintro ht
  sim_norm
  sim_bind
  iapply sim_gen_rec_call_ext π ι"putc" _ [v] _ false h₂ hp $$ ht
  imod hw $$ hi with hw
  imod hw with ⟨%e,hw⟩
  iapply rec_pseudo_waiting_src_intro_return
  iexists e
  imod hw with hw
  simp only [ts_star_wand]
  iintro %w %h' %he' %hh
  subst e h'
  ihave ⟨-, -⟩ := hw $$ %w %rfl
  iintro !> -
  sim_norm
  iapply sim_src_ub

end EchoRules

section EchoITree
local prefix:max "ι" => Ident.ofString
variable {GF : BundledGFunctors.{2,2,2}} [DimsumGS GF]
local bi (IProp GF)
local notation "ME" => moduleE rec_event Unit

@[rocq_alias dimsum.examples.iris.pseudo.echo_itreeGS]
local instance echo_itreeGS (GF : BundledGFunctors.{2,2,2}) : ITreeGS GF rec_event Unit ME where
  itreegs_interp := trigger_h
  itreegs_visibleE := inferInstance
  itreegs_choiceE := inferInstance
  itreegs_stateE := inferInstance
  itreegs_visible_interp _ := rfl
  itreegs_demonic_interp _ := rfl
  itreegs_angelic_interp _ := rfl
  itreegs_get_state_interp := rfl
  itreegs_set_state_interp _ := rfl
  itree_state_interp _ := iprop(True)

local notation "Lang" => itree_mod_lang (gs := echo_itreeGS GF)
local notation "IT" => echo_itreeGS GF

@[rocq_alias dimsum.examples.iris.pseudo.sim_echo_itree_spec]
theorem sim_echo_itree_spec (π : DSHandler (GF := GF) true Src (mtrans (Lang void))) (Φ : itree ME void → IProp GF) :
    ⊢ (∃ e, |~[(¿ e) @ π]~> ∀ h, ⌜e = ERCall ι"echo" [] h ()⌝ -∗
       |~[- @ π]~> |~[(¡ ERCall ι"getc" [] h ()) @ π]~>
       ∃ e, |~[(¿ e) @ π]~> ∀ v, ⌜e = ERReturn v h ()⌝ -∗
       |~[- @ π]~> |~[(¡ ERCall ι"putc" [v] h ()) @ π]~>
       ∃ e, |~[(¿ e) @ π]~> ∀ v, ⌜e = ERReturn v h ()⌝ -∗
       |~[- @ π]~> |~[(¡ ERReturn v h ()) @ π]~> WP echo_itree @ π {{ Φ }}) -∗
      WP echo_itree @ π {{ Φ }} := by
  iintro ⟨%e,hw⟩
  conv => rhs; arg -2; unfold echo_itree; rw [ITree.unfold_forever]
  sim_bind
  sim_bind
  iapply sim_src_demonic (gs := IT) RecEvent π _ e
  sim_norm
  sim_bind
  iapply sim_gen_visible (gs := IT) Src π
  simp only [ts_ord_later]
  imod hw with hw
  sim_norm
  cases e with
  | ERReturn => dsimp only; iapply sim_src_ub (gs := IT) Unit π
  | ERCall f vs h l =>
    cases l
    dsimp only
    sim_bind
    iapply sim_src_assume (gs := IT) _ π
    iintro %he
    sim_norm
    sim_bind
    iapply sim_src_assume (gs := IT) _ π
    iintro %hv
    sim_norm
    sim_bind
    subst f vs
    iapply sim_gen_expr_None
    imod hw $$ %h %rfl with hw
    iapply sim_gen_visible (gs := IT) Src π
    simp only [ts_ord_later]
    imod hw with ⟨%e,hw⟩
    sim_norm
    sim_bind
    iapply sim_src_demonic (gs := IT) RecEvent π _ e
    sim_norm
    sim_bind
    iapply sim_gen_visible (gs := IT) Src π
    simp only [ts_ord_later]
    imod hw with hw
    sim_norm
    cases e with
    | ERCall => dsimp only; iapply sim_src_ub (gs := IT) Unit π
    | ERReturn v g l =>
      cases l
      dsimp only
      sim_bind
      iapply sim_src_assume (gs := IT) _ π
      iintro %he
      sim_norm
      sim_bind
      subst g
      iapply sim_src_assume (gs := IT) _ π
      iintro -
      sim_norm
      sim_bind
      iapply sim_gen_expr_None
      imod hw $$ %v %rfl with hw
      iapply sim_gen_visible (gs := IT) Src π
      simp only [ts_ord_later]
      imod hw with ⟨%e,hw⟩
      sim_norm
      sim_bind
      iapply sim_src_demonic (gs := IT) RecEvent π _ e
      sim_norm
      sim_bind
      iapply sim_gen_visible (gs := IT) Src π
      simp only [ts_ord_later]
      imod hw with hw
      sim_norm
      cases e with
      | ERCall => dsimp only; iapply sim_src_ub (gs := IT) Unit π
      | ERReturn w g l =>
        cases l
        dsimp only
        sim_bind
        iapply sim_src_assume (gs := IT) _ π
        iintro %he
        sim_norm
        sim_bind
        subst g
        iapply sim_src_assume (gs := IT) _ π
        iintro -
        sim_norm
        sim_bind
        iapply sim_gen_expr_None
        imod hw $$ %w %rfl with hw
        iapply sim_gen_visible (gs := IT) Src π
        simp only [ts_ord_later]
        imod hw with hw
        sim_norm
        iapply sim_gen_expr_stop
        sim_norm
        iapply sim_gen_Tau (gs := IT) Src _ π
        simp only [ts_ord_later]
        unfold echo_itree
        iexact hw

end EchoITree

section EchoRefinement
local prefix:max "ι" => Ident.ofString
variable {GF : BundledGFunctors.{2,2,2}} [DimsumGS GF] {It Is : InState HeapState HeapState}
  [ConstantG GF heapUR] [rt : PseudoRecGS GF It] [rs : PseudoRecGS GF Is]
local bi (IProp GF)
local notation "M" => itree_trans rec_event HeapState
local notation "TargetFn" I:max => echo_pseudo I (fun _ _ => True) false
local notation "SourceFn" I:max => echo_pseudo I Eq true
local notation "TargetMap" I:max => (<[ι"echo" := TargetFn I]>∅ : GMap Ident (PseudoRecFn HeapState))
local notation "SourceMap" I:max => (<[ι"echo" := SourceFn I]>∅ : GMap Ident (PseudoRecFn HeapState))
local notation "TInv" => pseudorec_inv (rc := rt) It
local notation "SInv" => pseudorec_inv (rc := rs) Is

@[rocq_alias dimsum.examples.iris.pseudo.echo_pseudo_refines_echo_pseudo_spec]
theorem echo_pseudo_refines_echo_pseudo_spec (e : RecEvent) (γ : SimMNames M M)
    (heq : rt.pseudorec_heap_name = rs.pseudorec_heap_name)
    (hft : rt.pseudorec_fns = TargetMap It)
    (hfs : rs.pseudorec_fns = SourceMap Is) :
    ⊢ heapUR_inv (bi_own_own rt.pseudorec_heap_name) ∅ -∗ Γ_tgt γ (some e) -∗
      sim_src_handler γ ⤆ rec_pseudo_waiting (rc := rs) Is true (sim_src_handler γ) (fun _ _ => iprop(True)) -∗
      rec_pseudo_waiting (rc := rt) It true (sim_tgt_handler γ) (fun _ _ => iprop(False)) := by
  have hI : TInv = SInv := by
    unfold pseudorec_inv pseudorec_own
    rw [heq]
  iintro hi hγ hs
  iapply rec_pseudo_waiting_intro
  simp only [ts_all_ex,ts_ord_later,ts_ex_all,ts_star_wand]
  iintro %e' !>
  iapply switch_mod_redirect $$ hs
  iintro ht
  iapply sim_tgt_switch_in_continue γ $$ hγ
  iintro %he hγ
  subst e'
  iapply rec_pseudo_waiting_intro
  simp only [ts_all_ex,ts_ord_later,ts_ex_all,ts_star_wand]
  iexists e
  imod hγ with hγ
  cases e with
  | ERReturn => itrivial
  | ERCall f vs h l =>
    dsimp only
    iintro %fn - %hf
    imod heapUR_alloc_blocks (bi_own_own rt.pseudorec_heap_name) (h_blocks h) ∅
      LawfulSet.disjoint_empty_right $$ hi with ⟨hi,-⟩
    simp only [heap_merge_right_id.right_id,heap_from_blocks_h_blocks]
    iintro htok
    rw [hfs] at hf
    obtain ⟨rfl,rfl⟩ := (get?_insert_some_iff.mp hf).resolve_right (by
      rintro ⟨_,hx⟩; rw [get?_empty] at hx; contradiction)
    iapply sim_gen_expr_wand _ _ _ (fun _ => iprop(False)) $$ [hi ht hγ htok]
    · iapply sim_src_echo_spec (rc := rs) (sim_src_handler γ) _ vs h
        (by rw [hfs,get?_insert_ne (by decide),get?_empty])
        (by rw [hfs,get?_insert_ne (by decide),get?_empty]) $$ htok
      iintro %hvs
      iapply switch_mod_redirect $$ ht
      iintro hs
      iapply sim_src_switch_None γ $$ hγ
      iintro hγ
      iexists TargetFn It
      isplit
      · itrivial
      isplit
      · ipureintro; rw [hft,get?_insert_eq rfl]
      iintro htok
      iapply sim_tgt_echo_spec (rc := rt) (sim_tgt_handler γ) _ vs
        (by rw [hft,get?_insert_ne (by decide),get?_empty])
        (by rw [hft,get?_insert_ne (by decide),get?_empty]) $$ [htok hi]
      · unfold pseudorec_ins ins_inv
        iexists h
        iframe
      isplit
      · ipureintro; exact hvs
      iintro !> %g hi !>
      iapply switch_mod_redirect $$ hs
      iintro ht
      iapply sim_tgt_switch_out γ $$ hγ
      iintro hγ
      iexists g
      isplitl [hi]
      · ieval (simp only [hI]) at hi
        iexact hi
      iintro hi
      iapply switch_mod_redirect $$ ht
      iintro hs
      iapply sim_src_switch_out γ $$ hγ
      iintro %a hγ %x
      iapply switch_mod_redirect $$ hs
      iintro ht
      iapply sim_tgt_switch_in_continue γ $$ hγ
      iintro %hx hγ
      subst a
      iexists x
      imod hγ with hγ
      iintro %v %he
      subst x
      iapply switch_mod_redirect $$ ht
      iintro hs
      iapply sim_src_switch_None γ $$ hγ
      iintro hγ
      iexists v,g
      isplit
      · ipureintro; rfl
      isplitl [hi]
      · ieval (simp only [← hI]) at hi
        iexact hi
      iintro %g' hi !>
      iapply switch_mod_redirect $$ hs
      iintro ht
      iapply sim_tgt_switch_out γ $$ hγ
      iintro hγ
      iexists g'
      isplitl [hi]
      · ieval (simp only [hI]) at hi
        iexact hi
      iintro hi !>
      iapply switch_mod_redirect $$ ht
      iintro hs
      iapply sim_src_switch_out γ $$ hγ
      iintro %a hγ %x
      iapply switch_mod_redirect $$ hs
      iintro ht
      iapply sim_tgt_switch_in_continue γ $$ hγ
      iintro %hx hγ
      subst a
      iexists x
      imod hγ with hγ
      iintro %w %he
      subst x
      isplitl [hi]
      · iexact hi
      iintro -
      itrivial
    · iintro %b %hf
      cases hf

local notation "TargetMod" => itree_mod (pseudo_itree (echo_fn inState_id (fun _ _ => True) false)) ∅
local notation "SourceMod" => itree_mod (pseudo_itree (echo_fn inState_id Eq true)) ∅

private theorem echo_io :
    ⊢ |={⊤}=> TargetMod ⪯¿¡ SourceMod := by
  imod constantOwn_alloc heapUR_init heapUR_init_valid with ⟨%γh,hh⟩
  let inv := heapUR_inv (bi_own_own (GF := GF) γh)
  ihave hi : (inv ∅) $$ [hh]
  · iapply heapUR_init_own (bi_own_own γh)
    simp only [bi_own_own]
    iexact hh
  let pre := InStateGlobalPreG1 GF HeapState pseudorec_heapN inv
  imod ins_init (H := pre) ∅ with ⟨%gt,%het,hst,hmt⟩
  have hkt : gt.ins_global_pre.ins_global_invs !! pseudorec_heapN = some ⟨HeapState,inState_id,inv⟩ := by
    rw [het]
    exact get?_insert_eq rfl
  icases bigSepM_lookup hkt $$ hmt with ⟨%hit,htt⟩
  imod ins_init (H := pre) ∅ with ⟨%gs,%hes,hss,hms⟩
  have hks : gs.ins_global_pre.ins_global_invs !! pseudorec_heapN = some ⟨HeapState,inState_id,inv⟩ := by
    rw [hes]
    exact get?_insert_eq rfl
  icases bigSepM_lookup hks $$ hms with ⟨%his,hts⟩
  let t : PseudoRecGS GF (inState_id (S := HeapState)) := ⟨TargetMap inState_id,⟨gt⟩,γh,hit⟩
  let s : PseudoRecGS GF (inState_id (S := HeapState)) := ⟨SourceMap inState_id,⟨gs⟩,γh,his⟩
  letI : Inhabited (TargetMod).m_trans.m_state := ⟨(TargetMod).m_init⟩
  letI : Inhabited (SourceMod).m_trans.m_state := ⟨(SourceMod).m_init⟩
  imodintro
  iapply sim_io_intro
  have he : ins_get inState_id (∅ : HeapState) = ∅ := rfl
  simp only [itree_mod,echo_fn,he]
  iintro %γ hs ht %e hγ
  iapply sim_gen_rec_pseudo_init (rc := t) (sim_tgt_handler γ) ∅ ∅ $$ ht hst htt
  simp only [ts_false_true]
  iapply echo_pseudo_refines_echo_pseudo_spec (rt := t) (rs := s) e γ rfl rfl rfl $$ hi hγ
  iapply sim_suspended_mono $$ hs
  iintro hw hγ
  iapply sim_gen_rec_pseudo_init (rc := s) (sim_src_handler γ) ∅ ∅ $$ hγ hss hts
  simp only [ts_false_true]
  iexact hw

@[rocq_alias dimsum.examples.iris.pseudo.echo_pseudo_refines_echo_pseudo]
theorem echo_pseudo_refines_echo_pseudo :
    trefines (io_mod TargetMod) SourceMod := by
  let G := toBundled («dimsumΣ».{1} ++ «recΣ».{2})
  letI : VisNoAng (SourceMod).m_trans := itree_vis_no_all rec_event HeapState
  apply sim_io_adequacy' G RecEvent TargetMod SourceMod
  intro inv ord
  letI : DimsumGS G := ⟨inv,ord,inferInstance⟩
  exact echo_io (GF := G)

end EchoRefinement

end PseudoRec

end DimSum.Examples
