/-
DimSum, dimsum_examples/iris/rec.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.Iris.Spec
public import DimSum.Iris.Iris
public import DimSum.Iris.Expr
public import DimSum.Iris.Combinators
public import DimSum.Examples.Rec
public import DimSum.Examples.Iris.RecBasic

/-! Hotpot language, call specifications, proof rules and link handlers for Rec. -/

@[expose] public section

namespace DimSum.Hotpot
open Examples

noncomputable scoped instance rec_trans_inhabited.{s} [RecLabelParams] : Inhabited (rec_trans.{s}).m_state :=
  rec_state_inhabited

end DimSum.Hotpot

namespace DimSum.Examples

noncomputable section HotpotRec

open Iris Iris.Std Iris.ORA Iris.BI Iris.BI.BIBase Iris.Std.PartialMap
  Iris.Std.LawfulPartialMap Iris.Std.LawfulFiniteMap Iris.Std.LawfulFiniteSet
  BigSepL BigSepL2 BigSepM BigSepS DimSum.IrisAdapter
open scoped DimSum.Hotpot
local stepindex Nat
universe s b u v

section language
variable {GF : BundledGFunctors.{s+1,s+1,s+1}} [params : RecLabelParams]

@[rocq_alias dimsum.examples.iris.rec.rec_mod_lang]
def rec_mod_lang [RecGS GF] : ModLang.{s,0,0,0} rec_event GF where
  mexpr := RecExpr
  mectx := List ExprEctx
  mfill := expr_fill
  mcomp_ectx K₁ K₂ := K₂ ++ K₁
  mtrans := rec_trans
  mexpr_rel σ e K := σ.st_expr = expr_fill K e
  mstate_interp σ := rec_state_interp σ none
  mfill_comp σ K₁ K₂ e := by rw [expr_fill_app]

attribute [instance_reducible] rec_mod_lang

end language

section fn_spec
variable {GF : BundledGFunctors.{s+1,s+1,s+1}} [DimsumGS GF] [params : RecLabelParams]
  [RecGS GF] {ts : TgtSrc}
local bi (IProp GF)
local notation "RecLang" => rec_mod_lang (GF := GF)
local notation "Handler" => DSHandler (GF := GF) true ts (mtrans RecLang)
local notation "Post" => RecExpr → IProp GF

@[rocq_alias dimsum.examples.iris.rec.rec_fn_spec]
def rec_fn_spec (π : Handler) (f : Ident)
    (C : List RecExpr → (RecVal → IProp GF) → IProp GF) : IProp GF :=
  iprop(∀ es Φ, C es (fun v => Φ (Val v)) -∗ WP (Call (Val (ValFn f)) es) @ π {{ Φ }})

@[rocq_alias dimsum.examples.iris.rec.rec_fn_spec_hoare]
def rec_fn_spec_hoare (π : Handler) (f : Ident)
    (pre : List RecExpr → ((RecVal → IProp GF) → IProp GF) → IProp GF) : IProp GF :=
  rec_fn_spec π f (fun es Φ => pre es (fun post => iprop(∀ v, post v -∗ Φ v)))

@[rocq_alias dimsum.examples.iris.rec.rec_hoare]
def rec_hoare {A : Type u} {ts : TgtSrc}
    (π : DSHandler (GF := GF) true ts (mtrans RecLang)) (f : Ident)
    (pre : List RecExpr → (A → IProp GF) → IProp GF) (post : A → RecVal → IProp GF) : IProp GF :=
  iprop(∀ es Φ, pre es (fun a => iprop(∀ v, post a v -∗ Φ (Val v))) -∗
    WP (Call (Val (ValFn f)) es) @ π {{ Φ }})

open Lean.Parser.Term in
scoped macro:max "{" noWs "{[" es:funBinder ret:funBinder ", " P:term
    "]}" noWs "}" f:term:max " @ " π:term:max ppSpace
    "{" noWs "{[" a:funBinder v:funBinder ", " Q:term "]}" noWs "}" :
    term => `(rec_hoare $π $f (fun $es $ret => iprop($P)) (fun $a $v => iprop($Q)))

@[rocq_alias dimsum.examples.iris.rec.rec_fn_spec_ctx]
theorem rec_fn_spec_ctx (π : Handler) (f : Ident)
    (C : List RecExpr → (RecVal → IProp GF) → IProp GF) :
    ⊢ (ord_later_ctx -∗ rec_fn_spec π f C) -∗ rec_fn_spec π f C := by
  unfold rec_fn_spec
  iintro h %es %Φ hp
  iapply sim_gen_expr_ctx
  iintro hc
  iapply h $$ hc %es %Φ hp

@[rocq_alias dimsum.examples.iris.rec.rec_fn_spec_hoare_ctx]
theorem rec_fn_spec_hoare_ctx (π : Handler) (f : Ident)
    (C : List RecExpr → ((RecVal → IProp GF) → IProp GF) → IProp GF) :
    ⊢ (ord_later_ctx -∗ rec_fn_spec_hoare π f C) -∗ rec_fn_spec_hoare π f C := by
  unfold rec_fn_spec_hoare rec_fn_spec
  iintro h %es %Φ hp
  iapply sim_gen_expr_ctx
  iintro hc
  iapply h $$ hc %es %Φ hp

@[rocq_alias dimsum.examples.iris.rec.rec_hoare_ctx]
theorem rec_hoare_ctx {A : Type u} (π : Handler) (f : Ident)
    (pre : List RecExpr → (A → IProp GF) → IProp GF) (post : A → RecVal → IProp GF) :
    ⊢ (ord_later_ctx -∗ rec_hoare π f pre post) -∗ rec_hoare π f pre post := by
  unfold rec_hoare
  iintro h %es %Φ hp
  iapply sim_gen_expr_ctx
  iintro hc
  iapply h $$ hc %es %Φ hp

@[rocq_alias dimsum.examples.iris.rec.rec_hoare_wand]
theorem rec_hoare_wand {A : Type u} {A' : Type v} (f : Ident) (π : Handler)
    (P : List RecExpr → (A → IProp GF) → IProp GF)
    (P' : List RecExpr → (A' → IProp GF) → IProp GF)
    (Q : A → RecVal → IProp GF) (Q' : A' → RecVal → IProp GF) :
    ⊢ rec_hoare π f P' Q' -∗
      (∀ (Φ : Post) es, P es (fun a => iprop(∀ v, Q a v -∗ Φ (Val v))) -∗
        P' es (fun a => iprop(∀ v, Q' a v -∗ Φ (Val v)))) -∗ rec_hoare π f P Q := by
  unfold rec_hoare
  iintro h hc %es %Φ hp
  iapply h $$ %es %Φ
  iapply hc $$ %Φ %es hp

end fn_spec

section Raw
variable [params : RecLabelParams]

@[rocq_alias dimsum.examples.iris.rec.TCallRet]
def TCallRet {S : Type b} (f : Ident) (vs : List RecVal) (h : HeapState) (ς : label_state) :
    spec rec_event S ((RecVal × HeapState) × label_state) :=
  Spec.bind (TVis (Outgoing,ERCall f vs h ς)) fun _ =>
    Spec.bind (TExist RecEvent) fun e =>
      Spec.bind (TVis (Incoming,e)) fun _ =>
        match e with
        | ERReturn v h' ς' => TRet ((v,h'),ς')
        | _ => TUb

section TCallRet

variable {G : BundledGFunctors.{b+2,b+2,b+2}} [DimsumGS G] {S : Type b} [SpecGS S]
local bi (IProp G)
local notation "SpecLang" => spec_mod_lang (GF := G) rec_event S
local notation "SpecPostR" => spec rec_event S void → IProp G

@[rocq_alias dimsum.examples.iris.rec.sim_src_TCallRet]
theorem sim_src_TCallRet (f : Ident) (vs : List RecVal) (h : HeapState) (ς : label_state)
    (k : (RecVal × HeapState) × label_state → spec rec_event S void)
    (π : DSHandler (GF := G) true Src (mtrans SpecLang)) (Φ : SpecPostR) :
    ⊢ (|~[(¡ ERCall f vs h ς) @ π]~>
        |~[- @ π]~> (∃ e, |~[(¿ e) @ π]~>
          ∀ v h' ς', ⌜e = ERReturn v h' ς'⌝ -∗ SRC (k ((v,h'),ς')) @ π {{ Φ }})) -∗
      SRC (Spec.bind (TCallRet f vs h ς) k) @ π {{ Φ }} := by
  iintro hs
  unfold TCallRet
  iapply (sim_gen_expr_spec_proper π (bind_bind _ _ _) rfl).mpr
  iapply sim_gen_TVis
  simp only [ts_ord_later]
  imod hs with hs
  imod hs with ⟨%e,hs⟩
  iapply (sim_gen_expr_spec_proper π (bind_bind _ _ _) rfl).mpr
  iapply sim_src_TExist e
  iapply (sim_gen_expr_spec_proper π (bind_bind _ _ _) rfl).mpr
  iapply sim_gen_TVis
  simp only [ts_ord_later]
  imod hs with hs
  cases e with
  | ERCall => iapply sim_src_TUb
  | ERReturn v h' ς' =>
    iapply (sim_gen_expr_spec_proper π (bind_ret_l _ _) rfl).mpr
    iapply hs $$ %v %h' %ς' %rfl

@[rocq_alias dimsum.examples.iris.rec.sim_tgt_TCallRet]
theorem sim_tgt_TCallRet (f : Ident) (vs : List RecVal) (h : HeapState) (ς : label_state)
    (k : (RecVal × HeapState) × label_state → spec rec_event S void)
    (π : DSHandler (GF := G) true Tgt (mtrans SpecLang)) (Φ : SpecPostR) :
    ⊢ (|~[(¡ ERCall f vs h ς) @ π]~> ∀ e, |~[(¿ e) @ π]~>
          ∃ v h' ς', ⌜e = ERReturn v h' ς'⌝ ∗ TGT (k ((v,h'),ς')) @ π {{ Φ }}) -∗
      TGT (Spec.bind (TCallRet f vs h ς) k) @ π {{ Φ }} := by
  iintro hs
  unfold TCallRet
  iapply (sim_gen_expr_spec_proper π (bind_bind _ _ _) rfl).mpr
  iapply sim_gen_TVis
  imodintro
  imod hs with hs
  iapply (sim_gen_expr_spec_proper π (bind_bind _ _ _) rfl).mpr
  iapply sim_tgt_TExist
  iintro %e
  imodintro
  iapply (sim_gen_expr_spec_proper π (bind_bind _ _ _) rfl).mpr
  iapply sim_gen_TVis
  imodintro
  imod hs $$ %e with ⟨%v,%h',%ς',%he,hs⟩
  subst e
  iapply (sim_gen_expr_spec_proper π (bind_ret_l _ _) rfl).mpr $$ hs

end TCallRet

variable {GF : BundledGFunctors.{s+1,s+1,s+1}} [DimsumGS GF] [RecGS GF] {ts : TgtSrc}
local bi (IProp GF)
local notation "RecLang" => rec_mod_lang (GF := GF)
local notation "Handler" => DSHandler (GF := GF) true ts (mtrans RecLang)
local notation "Post" => RecExpr → IProp GF

@[rocq_alias dimsum.examples.iris.rec.rec_ev_sel]
def rec_ev_sel (b : Bool) (e : RecEvent) : IProp GF :=
  match e with
  | ERCall f _ _ _ => iprop(∃ fn, f ↪ some fn)
  | ERReturn _ _ _ => iprop(⌜b⌝)

@[rocq_alias dimsum.examples.iris.rec.rec_ev_sel_Persistent]
instance rec_ev_sel_Persistent (b : Bool) (e : RecEvent) :
    Persistent (rec_ev_sel (GF := GF) b e) := by
  cases e <;> rw [rec_ev_sel] <;> infer_instance

abbrev rec_wait_event (br : Bool) (K : List ExprEctx) (fns : GMap Ident FnDef)
    (e : RecEvent) : RecState.{s} :=
  Rec (expr_fill K (match e with
    | ERCall f vs _ _ => ReturnExt br (Call (Val (ValFn f)) (vs.map Val))
    | ERReturn v _ _ => Val v)) (heap_of_event e) (label_state_of_event e) fns

@[rocq_alias dimsum.examples.iris.rec.sim_tgt_rec_Waiting_raw]
theorem sim_tgt_rec_Waiting_raw {b : Bool} (fns : GMap Ident FnDef) (K : List ExprEctx)
    (π : DSHandler (GF := GF) b Tgt (mtrans RecLang)) (br : Bool) (h : HeapState) (ς : label_state) :
    ⊢ rec_fn_auth fns -∗
      (∀ e, rec_ev_sel br e -∗ ▷ₒ π (¿ e) (rec_wait_event br K fns e)) -∗
      Rec (expr_fill K (Waiting br)) h ς fns ≈≈> π := by
  iintro #hf hπ
  iapply sim_tgt_step_end
  iintro %κ %P %hp
  obtain ⟨_,hs,rfl⟩ := prim_step_inv_head K _ _ _ _ _ _ hp (by solve_sub_redexes_are_values) rfl
  cases hs with
  | @RecvCallS _ f fn vs _ _ h' _ ς' he =>
    imodintro
    iexists rec_wait_event br K fns (ERCall f vs h' ς')
    isplit
    · ipureintro
      exact ⟨_,_,_,_,rfl,rfl⟩
    ihave hp := hπ $$ %(ERCall f vs h' ς') []
    · rw [rec_ev_sel]
      iexists fn
      iapply rec_fn_intro f _ fns he $$ hf
    imod hp with hp
    imodintro
    iexact hp
  | @RecvReturnS _ v _ h' _ ς' =>
    imodintro
    iexists rec_wait_event true K fns (ERReturn v h' ς')
    isplit
    · ipureintro
      exact ⟨_,_,_,_,rfl,rfl⟩
    ihave hp := hπ $$ %(ERReturn v h' ς') []
    · rw [rec_ev_sel]; ipureintro; rfl
    imod hp with hp
    imodintro
    iexact hp

private theorem sim_src_rec_step_end {b : Bool}
    (π : DSHandler (GF := GF) b Src (mtrans RecLang)) {K : List ExprEctx} {e e' : RecExpr}
    {h h' : HeapState} {ς ς' : label_state} {fns : GMap Ident FnDef} {κ : Option rec_event}
    (hs : head_step.{s} (Rec e h ς fns) κ (· = Rec e' h' ς' fns)) :
    ⊢ π κ (Rec (expr_fill K e') h' ς' fns) -∗ Rec (expr_fill K e) h ς fns ≈≈> π := by
  iintro hπ
  iapply sim_gen_step_end
  simp only [ts_step,ts_all_ex,ts_wand_star,ts_ex_all,ts_star_wand,ts_ord_later]
  iexists κ,(fun σ => ∃ x y z fs, Rec x y z fs = Rec e' h' ς' fns ∧ σ = Rec (expr_fill K x) y z fs)
  isplit
  · ipureintro; exact Ectx_step (K := K) rfl hs
  iintro !> %σ %hσ
  obtain ⟨_,_,_,_,he,rfl⟩ := hσ
  cases he
  imodintro
  iexact hπ

@[rocq_alias dimsum.examples.iris.rec.sim_src_rec_Waiting_raw]
theorem sim_src_rec_Waiting_raw {b : Bool} (fns : GMap Ident FnDef) (K : List ExprEctx)
    (π : DSHandler (GF := GF) b Src (mtrans RecLang)) (br : Bool) (h : HeapState) (ς : label_state) :
    ⊢ rec_fn_auth fns -∗
      (∃ e, rec_ev_sel br e ∗ π (¿ e) (rec_wait_event br K fns e)) -∗
      Rec (expr_fill K (Waiting br)) h ς fns ≈≈> π := by
  iintro #hf ⟨%e,#he,hπ⟩
  cases e with
  | ERCall f vs h' ς' =>
    rw [rec_ev_sel]
    icases he with ⟨%fn,#he⟩
    ihave %hl := rec_fn_lookup f (some fn) fns $$ hf he
    simp only [rec_wait_event,heap_of_event,label_state_of_event]
    iapply sim_src_rec_step_end π (K := K) (h := h) (ς := ς) (RecvCallS (b := br) (h' := h') (ς' := ς') (vs := vs) hl) $$ hπ
  | ERReturn v h' ς' =>
    rw [rec_ev_sel]
    icases he with %hb
    subst br
    simp only [rec_wait_event,heap_of_event,label_state_of_event]
    iapply sim_src_rec_step_end π (K := K) (fns := fns) (h := h) (ς := ς) (RecvReturnS (h' := h') (ς' := ς') (v := v)) $$ hπ

@[rocq_alias dimsum.examples.iris.rec.sim_gen_rec_Waiting_raw]
theorem sim_gen_rec_Waiting_raw {b : Bool} (fns : GMap Ident FnDef) (K : List ExprEctx)
    (π : DSHandler (GF := GF) b ts (mtrans RecLang)) (br : Bool) (h : HeapState) (ς : label_state) :
    ⊢ rec_fn_auth fns -∗
      (∀/∃{ts} e, rec_ev_sel br e -∗/∗{ts} ▷ₒ? ts π (¿ e) (rec_wait_event br K fns e)) -∗
      Rec (expr_fill K (Waiting br)) h ς fns ≈≈> π := by
  cases ts
  · exact sim_tgt_rec_Waiting_raw fns K π br h ς
  · exact sim_src_rec_Waiting_raw fns K π br h ς

end Raw

@[rocq_alias dimsum.examples.iris.rec.rec_waiting]
def rec_waiting {GF : BundledGFunctors.{s+1,s+1,s+1}} [DimsumGS GF] [RecLabelParams]
    [RecGS GF] {ts : TgtSrc} (π : DSHandler (GF := GF) true ts rec_trans.{s})
    (P : IProp GF) : IProp GF :=
  iprop(∀ fns K h ς, rec_fn_auth fns -∗ π.ds_handler_name ⤳ - -∗
    (P -∗ (∀/∃{ts} e, rec_ev_sel true e -∗/∗{ts} |~[(¿ e) @ π]~> |~[- @ π]~>
      π.ds_handler_name ⤳ - -∗ ∃ v h' ς', ⌜e = ERReturn v h' ς'⌝ ∗
        Rec (expr_fill K (Val v)) h' ς' fns ≈≈> π)) -∗
    Rec (expr_fill K (Waiting true)) h ς fns ≈≈> π)

section General
variable [params : RecLabelParams] {GF : BundledGFunctors.{s+1,s+1,s+1}}
  [DimsumGS GF] [RecGS GF] {ts : TgtSrc}
local bi (IProp GF)
local notation "RecLang" => rec_mod_lang (GF := GF)
local notation "Handler" => DSHandler (GF := GF) true ts (mtrans RecLang)
local notation "Post" => RecExpr → IProp GF

section gen_lifting
private theorem rec_det_step (π : Handler) (e e' : RecExpr) (K : List ExprEctx) (h h' : HeapState)
    (ς : label_state) (fns : GMap Ident FnDef) (Φ : Post)
    (P : RecState.{s} → Prop)
    (hs : head_step (Rec e h ς fns) none P)
    (hsub : sub_redexes_are_values e) (hn : to_val e = none)
    (hsrc : ∀ x, P x → x = Rec e' h' ς fns)
    (htgt : ∀ κ Q, head_step.{s} (Rec e h ς fns) κ Q → κ = none ∧ Q (Rec e' h' ς fns)) :
    ⊢ rec_fn_auth fns -∗ rec_inv h' -∗ (▷ₒ? ts WP e' @ π {{ Φ }}) -∗
      Rec (expr_fill K e) h ς fns ≈≈> ⇑{ts,mtrans RecLang} (fun κ x =>
        iprop(∃ b, ⌜κ = none⌝ ∗ ⌜(RecLang).mexpr_rel x b K⌝ ∗
          (RecLang).mstate_interp x ∗ WP b @ π {{ Φ }})) := by
  iintro #hf hh hΦ
  iapply sim_gen_step_end
  iapply ts_step_det ts rec_trans _ none (Rec (expr_fill K e') h' ς fns) _ _
    (Ectx_step (K := K) rfl hs)
    (by
      rintro _ ⟨_,_,_,_,hx,rfl⟩
      cases hsrc _ hx
      rfl)
    (by
      intro κ Q hp
      obtain ⟨_,hd,rfl⟩ := prim_step_inv_head K _ _ _ _ _ _ hp hsub hn
      obtain ⟨rfl,hx⟩ := htgt _ _ hd
      exact ⟨rfl,_,_,_,_,hx,rfl⟩)
  imod hΦ with hΦ
  imodintro
  simp only [ds_handler_lift]
  iexists e'
  simp only [rec_mod_lang,rec_state_interp]
  iframe
  iexact hf

@[rocq_alias dimsum.examples.iris.rec.sim_gen_rec_BinOp]
theorem sim_gen_rec_BinOp (π : Handler) (Φ : Post) (v₁ v₂ v₃ : RecVal) (op : RecBinOp)
    (hop : eval_binop op v₁ v₂ = some v₃) :
    ⊢ (▷ₒ? ts Φ (Val v₃)) -∗ WP (BinOp (Val v₁) op (Val v₂)) @ π {{ Φ }} := by
  iintro hΦ
  iapply sim_gen_expr_steps_None
  iintro %σ %K %he hs
  rcases σ with ⟨x,h,ς,fns⟩
  simp only [rec_mod_lang] at he
  subst x
  ieval (simp only [rec_mod_lang,rec_state_interp]) at hs
  icases hs with ⟨#hf,hh⟩
  iapply rec_det_step π (BinOp (Val v₁) op (Val v₂)) (Val v₃) K h h ς fns Φ _ BinOpS
    (by solve_sub_redexes_are_values) rfl
    (by
      rintro _ ⟨v,hv,rfl⟩
      rw [hop] at hv
      cases hv
      rfl)
    (by intro κ Q hd; cases hd; exact ⟨rfl,v₃,hop,rfl⟩) $$ hf hh
  imod hΦ with hΦ
  iapply sim_gen_expr_stop
  iexact hΦ

@[rocq_alias dimsum.examples.iris.rec.sim_gen_rec_Load]
theorem sim_gen_rec_Load (π : Handler) (Φ : Post) (l : Loc) (ι : label) (v : RecVal) :
    ⊢ l ↦ v -∗ (l ↦ v -∗ ▷ₒ? ts Φ (Val v)) -∗ WP (Load (Val (ValLoc l ι))) @ π {{ Φ }} := by
  iintro hl hΦ
  iapply sim_gen_expr_steps_None
  iintro %σ %K %he hs
  rcases σ with ⟨x,h,ς,fns⟩
  simp only [rec_mod_lang] at he
  subst x
  ieval (simp only [rec_mod_lang,rec_state_interp]) at hs
  icases hs with ⟨#hf,hh⟩
  ihave %hlk := heapUR_lookup rec_heap_own h l (.own 1) v $$ hh hl
  iapply rec_det_step π (Load (Val (ValLoc l ι))) (Val v) K h h ς fns Φ _ LoadS
    (by solve_sub_redexes_are_values) rfl
    (by
      rintro _ ⟨l',v',he,hv,rfl⟩
      cases he
      rw [hlk] at hv
      cases hv
      rfl)
    (by intro κ Q hd; cases hd; exact ⟨rfl,l,v,rfl,hlk,rfl⟩) $$ hf hh
  imod hΦ $$ hl with hΦ
  iapply sim_gen_expr_stop
  iexact hΦ

@[rocq_alias dimsum.examples.iris.rec.sim_gen_rec_Store]
theorem sim_gen_rec_Store (π : Handler) (Φ : Post) (l : Loc) (ι : label) (v v' : RecVal) :
    ⊢ l ↦ v -∗ (l ↦ v' -∗ ▷ₒ? ts Φ (Val v')) -∗
      WP (Store (Val (ValLoc l ι)) (Val v')) @ π {{ Φ }} := by
  iintro hl hΦ
  iapply sim_gen_expr_steps_None
  iintro %σ %K %he hs
  rcases σ with ⟨x,h,ς,fns⟩
  simp only [rec_mod_lang] at he
  subst x
  ieval (simp only [rec_mod_lang,rec_state_interp]) at hs
  icases hs with ⟨#hf,hh⟩
  ihave %hlk := heapUR_lookup rec_heap_own h l (.own 1) v $$ hh hl
  imod heapUR_update rec_heap_own v' h l v $$ hh hl with ⟨hh,hl⟩
  iapply rec_det_step π (Store (Val (ValLoc l ι)) (Val v')) (Val v') K h (heap_update h l v') ς fns Φ _ StoreS
    (by solve_sub_redexes_are_values) rfl
    (by rintro _ ⟨l',he,_,rfl⟩; cases he; rfl)
    (by intro κ Q hd; cases hd; exact ⟨rfl,l,rfl,by simp [heap_alive,hlk],rfl⟩) $$ hf hh
  imod hΦ $$ hl with hΦ
  iapply sim_gen_expr_stop
  iexact hΦ

@[rocq_alias dimsum.examples.iris.rec.sim_gen_rec_LetE]
theorem sim_gen_rec_LetE (π : Handler) (Φ : Post) (s : Ident) (v : RecVal) (e : RecExpr) :
    ⊢ (▷ₒ? ts WP (subst s v e) @ π {{ Φ }}) -∗ WP (LetE s (Val v) e) @ π {{ Φ }} := by
  iintro hΦ
  iapply sim_gen_expr_steps_None
  iintro %σ %K %he hs
  rcases σ with ⟨x,h,ς,fns⟩
  simp only [rec_mod_lang] at he
  subst x
  ieval (simp only [rec_mod_lang,rec_state_interp]) at hs
  icases hs with ⟨#hf,hh⟩
  iapply rec_det_step π (LetE s (Val v) e) (subst s v e) K h h ς fns Φ _ LetS
    (by solve_sub_redexes_are_values) rfl (by intro _ h; exact h)
    (by intro κ Q hd; cases hd; exact ⟨rfl,rfl⟩) $$ hf hh hΦ

@[rocq_alias dimsum.examples.iris.rec.sim_gen_rec_If]
theorem sim_gen_rec_If (π : Handler) (Φ : Post) (b : Bool) (e₁ e₂ : RecExpr) :
    ⊢ (▷ₒ? ts WP (if b then e₁ else e₂) @ π {{ Φ }}) -∗
      WP (If (Val (ValBool b)) e₁ e₂) @ π {{ Φ }} := by
  iintro hΦ
  iapply sim_gen_expr_steps_None
  iintro %σ %K %he hs
  rcases σ with ⟨x,h,ς,fns⟩
  simp only [rec_mod_lang] at he
  subst x
  ieval (simp only [rec_mod_lang,rec_state_interp]) at hs
  icases hs with ⟨#hf,hh⟩
  iapply rec_det_step π (If (Val (ValBool b)) e₁ e₂) (if b then e₁ else e₂) K h h ς fns Φ _ IfS
    (by solve_sub_redexes_are_values) rfl
    (by rintro _ ⟨b',he,rfl⟩; cases he; rfl)
    (by intro κ Q hd; cases hd; exact ⟨rfl,b,rfl,rfl⟩) $$ hf hh hΦ

@[rocq_alias dimsum.examples.iris.rec.sim_gen_rec_Call_external]
theorem sim_gen_rec_Call_external (π : Handler) (f : Ident) (es : List RecExpr) (Φ : Post)
    (vs : List RecVal) [av : AsVals es vs none] :
    ⊢ f ↪ none -∗
      (∀ h ς, rec_inv h -∗ ▷ₒ? ts (|~[(¡ERCall f vs h ς) @ π]~>
        rec_waiting π (∀/∃{ts} e, rec_ev_sel true e -∗/∗{ts}
          |~[(¿ e) @ π]~> |~[- @ π]~> ∃ v h' ς', ⌜e = ERReturn v h' ς'⌝ ∗ rec_inv h' ∗ Φ (Val v)))) -∗
      WP (Call (Val (ValFn f)) es) @ π {{ Φ }} := by
  have hab := av.as_vals
  change es = vs.map Val ++ [] at hab
  rw [List.append_nil] at hab
  subst es
  iintro hfn hΦ
  iapply sim_gen_expr_steps
  iintro %σ %K %he hs
  rcases σ with ⟨x,h,ς,fns⟩
  simp only [rec_mod_lang] at he
  subst x
  ieval (simp only [rec_mod_lang,rec_state_interp]) at hs
  icases hs with ⟨#hf,hh⟩
  iapply sim_gen_step_end
  ihave %hlk := rec_fn_lookup f none fns $$ hf hfn
  iapply ts_step_det ts rec_trans _ (¡ERCall f vs h ς) (Rec (expr_fill K (Waiting true)) h ς fns) _ _
    (Ectx_step (K := K) rfl (CallExternalS hlk))
    (by rintro _ ⟨_,_,_,_,he,rfl⟩; cases he; rfl)
    (by
      intro κ Q hp
      obtain ⟨_,hd,rfl⟩ := prim_step_inv_head K _ _ _ _ _ _ hp (call_values _ _) rfl
      generalize hv : vs.map Val = args at hd
      cases hd with
      | CallUbS he => contradiction
      | CallInternalS hi _ => simp [hlk] at hi
      | CallExternalS _ =>
        have he := (List.map_inj_right (f := Val) (fun _ _ => val_inj.inj _ _)).mp hv
        cases he
        exact ⟨rfl,_,_,_,_,rfl,rfl⟩)
  imod hΦ $$ %h %ς hh with hΦ
  imodintro
  simp only [ds_handler_lift]
  iintro hh
  iapply switch_mod_intro
  iintro %σ hγ hπ
  iapply switch_mod_elim $$ hγ hΦ
  iintro %σ' hγ hw
  icases mstate_var_merge _ $$ hγ hh with ⟨%he,hγ⟩
  subst σ'
  unfold rec_waiting
  iapply hw $$ %fns %K %h %ς hf hγ
  iintro hs
  iapply ts_all_ex_wand $$ hs
  iintro %e hs
  imod hs with ⟨_,hs⟩
  imod hs with hs
  imod hs with ⟨%v,%h',%ς',%he,hh,hv⟩
  subst e
  iintro hγ
  iexists v,h',ς'
  isplit
  · ipureintro; rfl
  imod mstate_var_split π.ds_handler_name (Rec (expr_fill K (Val v)) h' ς' fns) $$ hγ with ⟨hγ,hγ'⟩
  iapply sim_suspended_elim $$ hγ hπ
  iexists Rec (expr_fill K (Val v)) h' ς' fns,Val v
  simp only [rec_mod_lang,rec_state_interp]
  iframe
  isplitr
  · iexact hf
  iapply sim_gen_expr_stop
  iexact hv

@[rocq_alias dimsum.examples.iris.rec.rec_gen_waiting_mod_intro_Return]
theorem rec_gen_waiting_mod_intro_Return (π : Handler) (P : IProp GF) :
    ⊢ P -∗ rec_waiting π P := by
  unfold rec_waiting
  iintro hp %fns %K %h %ς #hf hγ hw
  ihave hs := hw $$ hp
  iapply sim_gen_bupd
  iapply sim_gen_rec_Waiting_raw fns K _ true h ς $$ hf
  iapply ts_all_ex_wand $$ hs
  iintro %e hs
  imod hs with ⟨_,hs⟩
  imodintro
  simp only [ds_handler_lift,curly_lambda2]
  imod mstate_var_split π.ds_handler_name (rec_wait_event true K fns e) $$ hγ with ⟨hγ,hγ'⟩
  imodintro
  iapply switch_mod_elim $$ hγ hs
  iintro %σ hγ hs
  iapply sim_gen_stop
  iapply switch_mod_elim $$ hγ hs
  iintro %σ' hγ hs
  icases mstate_var_merge _ $$ hγ hγ' with ⟨%he,hγ⟩
  subst σ'
  icases hs $$ hγ with ⟨%v,%h',%ς',%he,hs⟩
  subst e
  simp only [rec_wait_event,heap_of_event,label_state_of_event]
  iexact hs

private theorem rec_continue_call (π : Handler) (K : List ExprEctx) (br : Bool) (fns : GMap Ident FnDef)
    (f : Ident) (vs : List RecVal) (h : HeapState) (ς : label_state) (Q : HeapState → label_state → IProp GF) :
    ⊢ π.ds_handler_name ⤳ - -∗ rec_fn_auth fns -∗ rec_inv h -∗
      WP (Call (Val (ValFn f)) (vs.map Val)) @ π {{ (fun e' => iprop(∃ v, ⌜e' = Val v⌝ ∗
          ∀ h' ς', rec_inv h' ~[(¡ERReturn v h' ς') @ π]~> Q h' ς')) }} -∗
      (∀ h' ς', Q h' ς' -∗ π.ds_handler_name ⤳ - -∗ Rec (expr_fill K (Waiting br)) h' ς' fns ≈≈> π) -∗
      rec_wait_event br K fns (ERCall f vs h ς) ≈≈> π := by
  iintro hγ #hf hh hsim hw
  iapply sim_gen_expr_elim (Λ := RecLang) (ReturnExtCtx br :: K)
    (Call (Val (ValFn f)) (vs.map Val)) π (rec_wait_event br K fns (ERCall f vs h ς)) rfl $$ hγ [hh]
  · simp only [rec_mod_lang,rec_state_interp,rec_wait_event,heap_of_event,label_state_of_event]
    iframe
    iexact hf
  iapply sim_gen_expr_wand $$ hsim
  iintro %e ⟨%v,%he,hret⟩
  subst e
  unfold sim_post
  iintro %σ %he hγ hs
  rcases σ with ⟨x,h',ς',fns'⟩
  change x = expr_fill K (ReturnExt br (Val v)) at he
  subst x
  ieval (simp only [rec_mod_lang,rec_state_interp]) at hs
  icases hs with ⟨hf',hh⟩
  ihave %he := rec_fn_auth_agree fns fns' $$ hf hf'
  subst fns'
  iapply sim_gen_step_end
  iapply ts_step_det ts rec_trans _ (¡ERReturn v h' ς') (Rec (expr_fill K (Waiting br)) h' ς' fns) _ _
    (Ectx_step (K := K) rfl ReturnS)
    (by rintro _ ⟨_,_,_,_,he,rfl⟩; cases he; rfl)
    (by
      intro κ P hp
      obtain ⟨_,hd,rfl⟩ := prim_step_inv_head K _ _ _ _ _ _ hp (by solve_sub_redexes_are_values) rfl
      cases hd
      exact ⟨rfl,_,_,_,_,rfl,rfl⟩)
  imodintro
  imod mstate_var_split π.ds_handler_name (Rec (expr_fill K (Waiting br)) h' ς' fns) $$ hγ with ⟨hγ,hγ'⟩
  imodintro
  ihave hret := hret $$ %h' %ς' hh
  iapply switch_mod_elim $$ hγ hret
  iintro %z hz hs
  icases mstate_var_merge _ $$ hz hγ' with ⟨%he,hγ⟩
  subst z
  iapply hw $$ %h' %ς' hs hγ

@[rocq_alias dimsum.examples.iris.rec.rec_gen_waiting_mod_intro_Call]
theorem rec_gen_waiting_mod_intro_Call (π : Handler) (P : IProp GF) :
    ⊢ (∀/∃{ts} e, rec_ev_sel true e -∗/∗{ts} |~[(¿ e) @ π]~> |~[- @ π]~>
       ∃ f vs h ς, ⌜e = ERCall f vs h ς⌝ ∗ rec_inv h ∗
        WP (Call (Val (ValFn f)) (vs.map Val)) @ π {{ (fun e' => iprop(∃ v, ⌜e' = Val v⌝ ∗
          ∀ h' ς', rec_inv h' ~[(¡ERReturn v h' ς') @ π]~> rec_waiting π P)) }}) -∗
      rec_waiting π P := by
  iintro hs
  ieval (unfold rec_waiting)
  iintro %fns %K %h %ς #hf hγ hw
  iapply sim_gen_bupd
  iapply sim_gen_rec_Waiting_raw fns K _ true h ς $$ hf
  iapply ts_all_ex_wand $$ hs
  iintro %e hs
  imod hs with ⟨_,hs⟩
  imodintro
  simp only [ds_handler_lift,curly_lambda2]
  imod mstate_var_split π.ds_handler_name (rec_wait_event true K fns e) $$ hγ with ⟨hγ,hγ'⟩
  imodintro
  iapply switch_mod_elim $$ hγ hs
  iintro %σ hγ hs
  iapply sim_gen_stop
  iapply switch_mod_elim $$ hγ hs
  iintro %σ' hγ ⟨%f,%vs,%h',%ς',%he,hh,hsim⟩
  subst e
  icases mstate_var_merge _ $$ hγ hγ' with ⟨%he,hγ⟩
  subst σ'
  iapply rec_continue_call π K true fns f vs h' ς' (fun _ _ => rec_waiting π P) $$ hγ hf hh hsim
  iintro %h'' %ς'' hr hγ
  unfold rec_waiting
  iapply hr $$ %fns %K %h'' %ς'' hf hγ hw

end gen_lifting

section tgt_lifting

@[rocq_alias dimsum.examples.iris.rec.sim_tgt_rec_Call_internal]
theorem sim_tgt_rec_Call_internal (π : DSHandler (GF := GF) true Tgt (mtrans RecLang)) (f : Ident) (fn : FnDef)
    (es : List RecExpr) (Φ : Post) (vs : List RecVal) [av : AsVals es vs none]
    (hlen : vs.length = fn.fd_args.length) :
    ⊢ f ↪ some fn -∗
      (∀ ς', ▷ₒ TGT (AllocA fn.fd_vars (subst_static f fn.fd_static_vars
        (static_labels f (fn.fd_static_vars.map Prod.snd) ς') (subst_l fn.fd_args vs fn.fd_body))) @ π {{ Φ }}) -∗
      TGT (Call (Val (ValFn f)) es) @ π {{ Φ }} := by
  have hab := av.as_vals
  change es = vs.map Val ++ [] at hab
  rw [List.append_nil] at hab
  subst es
  iintro hfn hΦ
  iapply sim_gen_expr_steps_None
  iintro %σ %K %he hs
  rcases σ with ⟨x,h,ς,fns⟩
  simp only [rec_mod_lang] at he
  subst x
  ieval (simp only [rec_mod_lang,rec_state_interp]) at hs
  icases hs with ⟨#hf,hh⟩
  ihave %hlk := rec_fn_lookup f (some fn) fns $$ hf hfn
  iapply sim_tgt_step_end
  iintro %κ %P %hp
  obtain ⟨_,hd,rfl⟩ := prim_step_inv_head K _ _ _ _ _ _ hp (call_values _ _) rfl
  generalize hv : vs.map Val = args at hd
  cases hd with
  | CallUbS he => contradiction
  | CallExternalS he => simp [hlk] at he
  | @CallInternalS _ fn' _ _ _ _ ς' hi _ =>
    rw [hlk] at hi
    cases hi
    have he := (List.map_inj_right (f := Val) (fun _ _ => val_inj.inj _ _)).mp hv
    cases he
    imodintro
    let a := AllocA fn.fd_vars (subst_static f fn.fd_static_vars
        (static_labels f (fn.fd_static_vars.map Prod.snd) ς') (subst_l fn.fd_args vs fn.fd_body))
    iexists Rec (expr_fill K a) h ς' fns
    isplit
    · ipureintro; exact ⟨_,_,_,_,⟨hlen,rfl⟩,rfl⟩
    imod hΦ $$ %ς' with hΦ
    imodintro
    simp only [ds_handler_lift,rec_mod_lang,rec_state_interp]
    iexists a
    iframe
    isplit
    · ipureintro; rfl
    iexact hf

@[rocq_alias dimsum.examples.iris.rec.sim_tgt_rec_Load_block]
theorem sim_tgt_rec_Load_block (π : DSHandler (GF := GF) true Tgt (mtrans RecLang)) (Φ : Post) (l : Loc)
    (ι : label) (b : GMap Int RecVal) (v : RecVal) (hlk : b !! l.2 = some v) :
    ⊢ l.1 ↦∗ b -∗ (l.1 ↦∗ b -∗ Φ (Val v)) -∗ TGT (Load (Val (ValLoc l ι))) @ π {{ Φ }} := by
  iintro hb hΦ
  iapply sim_gen_expr_steps_None
  iintro %σ %K %he hs
  rcases σ with ⟨x,h,ς,fns⟩
  simp only [rec_mod_lang] at he
  subst x
  ieval (simp only [rec_mod_lang,rec_state_interp]) at hs
  icases hs with ⟨#hf,hh⟩
  iapply sim_tgt_step_end
  iintro %κ %P %hp
  obtain ⟨_,hd,rfl⟩ := prim_step_inv_head K _ _ _ _ _ _ hp (by solve_sub_redexes_are_values) rfl
  cases hd
  ihave %he := heapUR_lookup_block rec_heap_own h l.1 (.own 1) b $$ hh hb
  ihave hΦ := hΦ $$ hb
  imodintro
  iexists Rec (expr_fill K (Val v)) h ς fns
  isplit
  · ipureintro
    exact ⟨_,_,_,_,⟨l,v,rfl,by rw [h_block_lookup2,he]; exact hlk,rfl⟩,rfl⟩
  imodintro
  imodintro
  simp only [ds_handler_lift,rec_mod_lang,rec_state_interp]
  iexists Val v
  iframe
  isplitr
  · ipureintro; rfl
  isplitr
  · iexact hf
  iapply sim_gen_expr_stop
  iexact hΦ

@[rocq_alias dimsum.examples.iris.rec.sim_tgt_rec_Store_block]
theorem sim_tgt_rec_Store_block (π : DSHandler (GF := GF) true Tgt (mtrans RecLang)) (Φ : Post) (l : Loc)
    (ι : label) (b : GMap Int RecVal) (v v' : RecVal) (hlk : b !! l.2 = some v) :
    ⊢ l.1 ↦∗ b -∗ (l.1 ↦∗ (<[l.2 := v']>b) -∗ Φ (Val v')) -∗
      TGT (Store (Val (ValLoc l ι)) (Val v')) @ π {{ Φ }} := by
  iintro hb hΦ
  iapply sim_gen_expr_steps_None
  iintro %σ %K %he hs
  rcases σ with ⟨x,h,ς,fns⟩
  simp only [rec_mod_lang] at he
  subst x
  ieval (simp only [rec_mod_lang,rec_state_interp]) at hs
  icases hs with ⟨#hf,hh⟩
  ihave %he := heapUR_lookup_block rec_heap_own h l.1 (.own 1) b $$ hh hb
  have halive : heap_alive h l := by simp only [heap_alive,h_block_lookup2,he,hlk]; rfl
  iapply sim_tgt_step_end
  iintro %κ %P %hp
  obtain ⟨_,hd,rfl⟩ := prim_step_inv_head K _ _ _ _ _ _ hp (by solve_sub_redexes_are_values) rfl
  cases hd
  imod heapUR_update_in_block rec_heap_own v' h l b halive $$ hh hb with ⟨hh,hb⟩
  imodintro
  iexists Rec (expr_fill K (Val v')) (heap_update h l v') ς fns
  isplit
  · ipureintro
    exact ⟨_,_,_,_,⟨l,rfl,halive,rfl⟩,rfl⟩
  imodintro
  imodintro
  simp only [ds_handler_lift,rec_mod_lang,rec_state_interp]
  iexists Val v'
  iframe
  isplitr
  · ipureintro; rfl
  isplitr
  · iexact hf
  iapply sim_gen_expr_stop
  iapply hΦ $$ hb

end tgt_lifting

private theorem sim_src_rec_head_wp (π : DSHandler (GF := GF) true Src (mtrans RecLang))
    (K : List ExprEctx) (e : RecExpr) (h : HeapState) (ς : label_state) (fns : GMap Ident FnDef)
    (Φ : Post) (P : RecState.{s} → Prop) (hs : head_step (Rec e h ς fns) none P) :
    ⊢ (∀ x h' ς' fns', ⌜P (Rec x h' ς' fns')⌝ ={∅}=∗
          rec_fn_auth fns' ∗ rec_inv h' ∗ SRC x @ π {{ Φ }}) -∗
      Rec (expr_fill K e) h ς fns ≈≈> ⇑{Src,mtrans RecLang} (fun κ y =>
        iprop(∃ b, ⌜κ = none⌝ ∗ ⌜(RecLang).mexpr_rel y b K⌝ ∗
          (RecLang).mstate_interp y ∗ SRC b @ π {{ Φ }})) := by
  iintro hΦ
  iapply sim_gen_step_end
  simp only [ts_step,ts_all_ex,ts_wand_star,ts_ex_all,ts_star_wand,ts_ord_later]
  iexists none,(fun σ => ∃ x y z fs, P (Rec x y z fs) ∧ σ = Rec (expr_fill K x) y z fs)
  isplit
  · ipureintro; exact Ectx_step (K := K) rfl hs
  iintro !> %σ %hσ
  obtain ⟨x,y,z,fs,hx,rfl⟩ := hσ
  imod hΦ $$ %x %y %z %fs %hx with ⟨hf,hh,hx⟩
  imodintro
  simp only [ds_handler_lift,rec_mod_lang,rec_state_interp]
  iexists x
  iframe
  ipureintro; rfl

end General

section tgt_lifting_default_params
attribute [local instance] default_rec_label_params
variable {GF : BundledGFunctors.{s+1,s+1,s+1}} [DimsumGS GF] [RecGS GF]
local bi (IProp GF)
local notation "RecLang" => rec_mod_lang (GF := GF)
local notation "Post" => RecExpr → IProp GF

private theorem rec_bind_free {ts : TgtSrc} (π : DSHandler (GF := GF) true ts (mtrans RecLang))
    (Φ : Post) (ls : List (Loc × Int)) (e : RecExpr) :
    ⊢ WP e @ π {{ x, WP (FreeA ls x) @ π {{ Φ }} }} -∗ WP (FreeA ls e) @ π {{ Φ }} :=
  sim_gen_expr_bind (Λ := RecLang) [FreeACtx ls] e π Φ

@[rocq_alias dimsum.examples.iris.rec.sim_tgt_rec_AllocA]
theorem sim_tgt_rec_AllocA (π : DSHandler (GF := GF) true Tgt (mtrans RecLang)) (e : RecExpr) (Φ : Post)
    (vs : List (Ident × Int)) (hall : ∀ z ∈ vs.map Prod.snd, 0 < z) :
    ⊢ (∀ (ls : List Loc), ⌜∀ l ∈ ls, l.2 = 0⌝ →
        ([∗list] _i ↦ l;n ∈ ls;vs.map Prod.snd, l.1 ↦∗ zero_block n) -∗
        ▷ₒ TGT (subst_l (vs.map Prod.fst) (ls.map (fun l => ValLoc l ())) e) @ π {{ e',
          ∃ v, ⌜e' = Val v⌝ ∗
          ([∗list] _i ↦ l;n ∈ ls;vs.map Prod.snd, l.1 ↦? (FiniteMap.dom_set (zero_block n))) ∗
          (([∗list] l ∈ ls, l.1 ↦∗ ∅) -∗ Φ e') }}) -∗ TGT (AllocA vs e) @ π {{ Φ }} := by
  iintro hΦ
  iapply sim_gen_expr_steps_None
  iintro %σ %K %he hs
  rcases σ with ⟨x,h,ς,fns⟩
  simp only [rec_mod_lang] at he
  subst x
  ieval (simp only [rec_mod_lang,rec_state_interp]) at hs
  icases hs with ⟨#hf,hh⟩
  iapply sim_tgt_step_end
  iintro %κ %P %hp
  obtain ⟨_,hd,rfl⟩ := prim_step_inv_head K _ _ _ _ _ _ hp (by solve_sub_redexes_are_values) rfl
  cases hd
  rename_i h' ς' ls ιs ha hl
  have hls : ∀ l ∈ ls, is_ProvBlock l.1 ∧ l.2 = 0 := by
    intro l hl
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hl
    exact ⟨heap_alloc_list_is_block _ _ _ _ _ _ ha hi,heap_alloc_list_offset_zero _ _ _ _ _ _ ha hi⟩
  have hz : ∀ l ∈ ls, l.2 = 0 := fun l hl => (hls l hl).2
  imod heapUR_alloc_list rec_heap_own _ _ _ _ ha $$ hh with ⟨hh,hb⟩
  imodintro
  let a := FreeA (ls.zip (vs.map Prod.snd)) (subst_l (vs.map Prod.fst) (List.zipWith ValLoc ls ιs) e)
  iexists Rec (expr_fill K a) h' ς' fns
  isplit
  · ipureintro; exact ⟨_,_,_,_,⟨hall,rfl⟩,rfl⟩
  imod hΦ $$ %ls %hz hb with hΦ
  imodintro
  simp only [ds_handler_lift]
  iexists a
  isplitr
  · ipureintro; trivial
  isplitr
  · ipureintro; rfl
  isplitl [hh]
  · simp only [rec_mod_lang,rec_state_interp]
    iframe
    iexact hf
  dsimp only [a]
  rw [label_state_alloc_zip_with_fmap _ _ _ _ _ _ _ ha hl]
  iapply rec_bind_free π Φ (ls.zip (vs.map Prod.snd))
    (subst_l (vs.map Prod.fst) (ls.map (fun l => ValLoc l ())) e)
  iapply sim_gen_expr_wand $$ hΦ
  iintro %y ⟨%v,%he,hl,hΦ⟩
  subst y
  iapply sim_gen_expr_steps_None
  iintro %σ %K' %he hs
  rcases σ with ⟨x,h₁,ς₁,fns₁⟩
  change x = expr_fill K' (FreeA (ls.zip (vs.map Prod.snd)) (Val v)) at he
  subst x
  ieval (simp only [rec_mod_lang,rec_state_interp]) at hs
  icases hs with ⟨#hf₁,hh⟩
  iapply sim_tgt_step_end
  iintro %κ %P %hp
  obtain ⟨_,hd,rfl⟩ := prim_step_inv_head K' _ _ _ _ _ _ hp (by solve_sub_redexes_are_values) rfl
  cases hd
  imod heapUR_free_list rec_heap_own h₁ ls (vs.map Prod.snd) hls $$ hh hl with ⟨%h₂,%hfree,hh,hb⟩
  imodintro
  iexists Rec (expr_fill K' (Val v)) h₂ () fns₁
  isplit
  · ipureintro; exact ⟨_,_,_,_,⟨h₂,(),hfree,trivial,rfl⟩,rfl⟩
  imodintro
  imodintro
  simp only [ds_handler_lift,rec_mod_lang,rec_state_interp]
  iexists Val v
  iframe
  isplitr
  · ipureintro; rfl
  isplitr
  · iexact hf₁
  iapply sim_gen_expr_stop
  iapply hΦ $$ hb

@[rocq_alias dimsum.examples.iris.rec.sim_tgt_rec_init]
theorem sim_tgt_rec_init (π : DSHandler (GF := GF) true Tgt (mtrans RecLang)) (K : List ExprEctx) (h₀ : HeapState)
    (ς₀ : label_state) (fns : GMap Ident FnDef) :
    ⊢ π.ds_handler_name ⤳ - -∗ rec_fn_auth fns -∗
      (∀ f vs h fn ς, f ↪ some fn ~[(¿ERCall f vs h ς) @ π]~> rec_inv h ∗
        WP (Call (Val (ValFn f)) (vs.map Val)) @ π {{ e', ∃ v, ⌜e' = Val v⌝ ∗
          ∀ h' ς', rec_inv h' ~[(¡ERReturn v h' ς') @ π]~>
            π.ds_handler_name ⤳ - -∗ Rec (expr_fill K (Waiting false)) h' ς' fns ≈≈> π }}) -∗
      Rec (expr_fill K (Waiting false)) h₀ ς₀ fns ≈≈> π := by
  iintro hγ #hf hs
  iapply sim_gen_bupd
  iapply sim_tgt_rec_Waiting_raw fns K _ false h₀ ς₀ $$ hf
  iintro %e he
  cases e with
  | ERReturn v h ς =>
    rw [rec_ev_sel]
    icases he with %he
    contradiction
  | ERCall f vs h ς =>
    rw [rec_ev_sel]
    icases he with ⟨%fn,#hfn⟩
    imodintro
    ihave hs := hs $$ %f %vs %h %fn %ς hfn
    simp only [ds_handler_lift,curly_lambda2]
    imod mstate_var_split π.ds_handler_name (rec_wait_event false K fns (ERCall f vs h ς)) $$ hγ with ⟨hγ,hγ'⟩
    imodintro
    iapply switch_mod_elim $$ hγ hs
    iintro %σ hγ ⟨hh,hsim⟩
    icases mstate_var_merge _ $$ hγ hγ' with ⟨%he,hγ⟩
    subst σ
    iapply rec_continue_call π K false fns f vs h ς (fun h' ς' =>
      iprop(π.ds_handler_name ⤳ - -∗ Rec (expr_fill K (Waiting false)) h' ς' fns ≈≈> π)) $$ hγ hf hh hsim
    iintro %h' %ς' hw
    iexact hw

end tgt_lifting_default_params

section src_lifting
variable [params : RecLabelParams] {GF : BundledGFunctors.{s+1,s+1,s+1}} [DimsumGS GF] [RecGS GF]
local bi (IProp GF)
local notation "RecLang" => rec_mod_lang (GF := GF)
local notation "Post" => RecExpr → IProp GF

@[rocq_alias dimsum.examples.iris.rec.sim_src_rec_Call_internal]
theorem sim_src_rec_Call_internal (π : DSHandler (GF := GF) true Src (mtrans RecLang)) (f : Ident) (fn : FnDef)
    (es : List RecExpr) (Φ : Post) (vs : List RecVal) [av : AsVals es vs none] :
    ⊢ f ↪ some fn -∗
      (∀ ς, ∃ ς', ⌜label_state_call f ς ς'⌝ ∧
        (⌜vs.length = fn.fd_args.length⌝ →
          SRC (AllocA fn.fd_vars (subst_static f fn.fd_static_vars
        (static_labels f (fn.fd_static_vars.map Prod.snd) ς') (subst_l fn.fd_args vs fn.fd_body))) @ π {{ Φ }})) -∗
      SRC (Call (Val (ValFn f)) es) @ π {{ Φ }} := by
  have hab := av.as_vals
  change es = vs.map Val ++ [] at hab
  rw [List.append_nil] at hab
  subst es
  iintro #hfn hΦ
  iapply sim_gen_expr_steps_None
  iintro %σ %K %he hs
  rcases σ with ⟨x,h,ς,fns⟩
  simp only [rec_mod_lang] at he
  subst x
  ieval (simp only [rec_mod_lang,rec_state_interp]) at hs
  icases hs with ⟨#hf,hh⟩
  icases hΦ $$ %ς with ⟨%ς',%hc,hΦ⟩
  ihave %hlk := rec_fn_lookup f (some fn) fns $$ hf hfn
  iapply sim_src_rec_head_wp π K (Call (Val (ValFn f)) (vs.map Val)) h ς fns Φ _ (CallInternalS hlk hc)
  iintro %y %h' %ς₁ %fns' %hx
  obtain ⟨hlen,he⟩ := hx
  cases he
  imodintro
  iframe
  isplitr
  · iexact hf
  iapply hΦ $$ %hlen

@[rocq_alias dimsum.examples.iris.rec.sim_src_rec_Load_block]
theorem sim_src_rec_Load_block (π : DSHandler (GF := GF) true Src (mtrans RecLang)) (Φ : Post) (l : Loc)
    (ι : label) (b : GMap Int RecVal) :
    ⊢ l.1 ↦∗ b -∗ (∀ v, ⌜b !! l.2 = some v⌝ → l.1 ↦∗ b -∗ Φ (Val v)) -∗
      SRC (Load (Val (ValLoc l ι))) @ π {{ Φ }} := by
  iintro hb hΦ
  iapply sim_gen_expr_steps_None
  iintro %σ %K %he hs
  rcases σ with ⟨x,h,ς,fns⟩
  simp only [rec_mod_lang] at he
  subst x
  ieval (simp only [rec_mod_lang,rec_state_interp]) at hs
  icases hs with ⟨#hf,hh⟩
  iapply sim_src_rec_head_wp π K (Load (Val (ValLoc l ι))) h ς fns Φ _ LoadS
  iintro %y %h' %ς₁ %fns' %hx
  obtain ⟨l',v,hl,hv,he⟩ := hx
  cases hl
  cases he
  ihave %hlk := heapUR_lookup_block1 rec_heap_own _ (.own 1) b l v hv $$ hh hb
  letI := pairProvInj l.1
  iunfold heapUR_block at hb
  ieval (simp only [(big_sepM_kmap_intro (Prod.mk l.1) b _).to_eq]) at hb
  icases hb with ⟨hd,hb⟩
  ihave ⟨hl,hacc⟩ := (bigSepM_lookup_acc hlk).mp $$ hb
  imodintro
  iframe
  isplitr
  · iexact hf
  iapply sim_gen_expr_stop
  ihave hb := hacc $$ hl
  iapply hΦ $$ %v %hlk
  rw [heapUR_block,(big_sepM_kmap_intro (Prod.mk l.1) _ _).to_eq]
  iframe

@[rocq_alias dimsum.examples.iris.rec.sim_src_rec_Store_block]
theorem sim_src_rec_Store_block (π : DSHandler (GF := GF) true Src (mtrans RecLang)) (Φ : Post) (l : Loc)
    (ι : label) (b : GMap Int RecVal) (v' : RecVal) :
    ⊢ l.1 ↦∗ b -∗ (∀ v, ⌜b !! l.2 = some v⌝ → l.1 ↦∗ (<[l.2 := v']>b) -∗ Φ (Val v')) -∗
      SRC (Store (Val (ValLoc l ι)) (Val v')) @ π {{ Φ }} := by
  iintro hb hΦ
  iapply sim_gen_expr_steps_None
  iintro %σ %K %he hs
  rcases σ with ⟨x,h,ς,fns⟩
  simp only [rec_mod_lang] at he
  subst x
  ieval (simp only [rec_mod_lang,rec_state_interp]) at hs
  icases hs with ⟨#hf,hh⟩
  iapply sim_src_rec_head_wp π K (Store (Val (ValLoc l ι)) (Val v')) h ς fns Φ _ StoreS
  iintro %y %h' %ς₁ %fns' %hx
  obtain ⟨l',hl,halive,he⟩ := hx
  cases hl
  cases he
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp halive
  ihave %hlk := heapUR_lookup_block1 rec_heap_own _ (.own 1) b l v hv $$ hh hb
  imod heapUR_update_in_block rec_heap_own v' _ l b halive $$ hh hb with ⟨hh,hb⟩
  imodintro
  iframe
  isplitr
  · iexact hf
  iapply sim_gen_expr_stop
  iapply hΦ $$ %v %hlk hb

end src_lifting

section src_lifting_default_params
attribute [local instance] default_rec_label_params
variable {GF : BundledGFunctors.{s+1,s+1,s+1}} [DimsumGS GF] [RecGS GF]
local bi (IProp GF)
local notation "RecLang" => rec_mod_lang (GF := GF)
local notation "Post" => RecExpr → IProp GF

@[rocq_alias dimsum.examples.iris.rec.sim_src_rec_AllocA]
theorem sim_src_rec_AllocA (π : DSHandler (GF := GF) true Src (mtrans RecLang)) (e : RecExpr) (Φ : Post)
    (vs : List (Ident × Int)) :
    ⊢ (∀ (ls : List Loc), ⌜∀ l ∈ ls, l.2 = 0⌝ →
        ([∗list] _i ↦ l;n ∈ ls;vs.map Prod.snd, l.1 ↦∗ zero_block n) -∗
        SRC (subst_l (vs.map Prod.fst) (ls.map (fun l => ValLoc l ())) e) @ π {{ e',
          ∃ v bs, ⌜e' = Val v⌝ ∗
          ([∗list] _i ↦ l;b ∈ ls;bs, l.1 ↦∗ b) ∗
          (⌜List.Forall₂ (fun b n => (FiniteMap.dom_set b : GSet Int) = FiniteMap.dom_set (zero_block n))
            bs (vs.map Prod.snd)⌝ -∗ ([∗list] l ∈ ls, l.1 ↦∗ ∅) -∗ Φ e') }}) -∗
      SRC (AllocA vs e) @ π {{ Φ }} := by
  iintro hΦ
  iapply sim_gen_expr_steps_None
  iintro %σ %K %he hs
  rcases σ with ⟨x,h,ς,fns⟩
  simp only [rec_mod_lang] at he
  subst x
  ieval (simp only [rec_mod_lang,rec_state_interp]) at hs
  icases hs with ⟨#hf,hh⟩
  let ls := heap_fresh_list (vs.map Prod.snd) ∅ h
  obtain ⟨h',ha⟩ := heap_alloc_list_fresh (vs.map Prod.snd) ∅ h
  have hlen : (vs.map Prod.snd).length = ls.length := heap_alloc_list_length _ _ _ _ ha
  have hz : ∀ l ∈ ls, l.2 = 0 := by
    intro l hl
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hl
    exact heap_alloc_list_offset_zero _ _ _ _ _ _ ha hi
  cases ς
  have hl := label_state_alloc_list_default (vs.map Prod.snd) ls
  iapply sim_src_rec_head_wp π K (AllocA vs e) h () fns Φ _ (AllocAS ha hl)
  iintro %y %h₀ %ς₀ %fs %hx
  obtain ⟨_,he⟩ := hx
  injection he with hy hh₀ hς₀ hfs
  subst y h₀ ς₀ fs
  imod heapUR_alloc_list rec_heap_own _ _ _ _ ha $$ hh with ⟨hh,hb⟩
  imodintro
  iframe
  isplitr
  · iexact hf
  ihave hΦ := hΦ $$ %ls %hz hb
  rw [label_state_alloc_zip_with_fmap _ ls _ _ _ _ _ ha hl]
  iapply rec_bind_free π Φ (ls.zip (vs.map Prod.snd))
    (subst_l (vs.map Prod.fst) (ls.map (fun l => ValLoc l ())) e)
  iapply sim_gen_expr_wand $$ hΦ
  iintro %y ⟨%v,%bs,%he,hl,hΦ⟩
  subst y
  iapply sim_gen_expr_steps_None
  iintro %σ %K' %he hs
  rcases σ with ⟨x,h₁,ς₁,fns₁⟩
  change x = expr_fill K' (FreeA (ls.zip (vs.map Prod.snd)) (Val v)) at he
  subst x
  ieval (simp only [rec_mod_lang,rec_state_interp]) at hs
  icases hs with ⟨#hf₁,hh⟩
  iapply sim_src_rec_head_wp π K' (FreeA (ls.zip (vs.map Prod.snd)) (Val v)) h₁ ς₁ fns₁ Φ _ FreeAS
  iintro %x %h₀ %ς₀ %fs %hx
  obtain ⟨h₂,ς₂,hfree,_,he⟩ := hx
  injection he with hy hh₀ hς₀ hfs
  subst x h₀ ς₀ fs
  have hfree' := heapUR_free_heap_free_list (rec_heap_own (GF := GF)) h₁ h₂ _ bs
    (by rw [List.map_fst_zip (Nat.le_of_eq hlen.symm)]; exact hz) hfree
  rw [List.map_fst_zip (Nat.le_of_eq hlen.symm),List.map_snd_zip (Nat.le_of_eq hlen)] at hfree'
  imod hfree' $$ hh hl with ⟨%hd,hh,hb⟩
  imodintro
  iframe
  isplitr
  · iexact hf₁
  iapply sim_gen_expr_stop
  iapply hΦ $$ %hd hb

@[rocq_alias dimsum.examples.iris.rec.sim_src_rec_init]
theorem sim_src_rec_init (π : DSHandler (GF := GF) true Src (mtrans RecLang)) (K : List ExprEctx)
    (fns : GMap Ident FnDef) (f : Ident) (vs : List RecVal) (h : HeapState) (ς : label_state)
    (fn : FnDef) (ς₀ : label_state) (h₀ : HeapState) :
    ⊢ π.ds_handler_name ⤳ - -∗ rec_fn_auth fns -∗ f ↪ some fn -∗
      (|~[(¿ERCall f vs h ς) @ π]~> rec_inv h ∗
        WP (Call (Val (ValFn f)) (vs.map Val)) @ π {{ e', ∃ v, ⌜e' = Val v⌝ ∗
          ∀ h' ς', rec_inv h' ~[(¡ERReturn v h' ς') @ π]~>
            π.ds_handler_name ⤳ - -∗ Rec (expr_fill K (Waiting false)) h' ς' fns ≈≈> π }}) -∗
      Rec (expr_fill K (Waiting false)) h₀ ς₀ fns ≈≈> π := by
  iintro hγ #hf #hfn hs
  iapply sim_gen_bupd
  iapply sim_src_rec_Waiting_raw fns K _ false h₀ ς₀ $$ hf
  iexists ERCall f vs h ς
  isplitr
  · rw [rec_ev_sel]; iexists fn; iexact hfn
  simp only [ds_handler_lift,curly_lambda2]
  imod mstate_var_split π.ds_handler_name (rec_wait_event false K fns (ERCall f vs h ς)) $$ hγ with ⟨hγ,hγ'⟩
  imodintro
  iapply switch_mod_elim $$ hγ hs
  iintro %σ hγ ⟨hh,hsim⟩
  icases mstate_var_merge _ $$ hγ hγ' with ⟨%he,hγ⟩
  subst σ
  iapply rec_continue_call π K false fns f vs h ς (fun h' ς' =>
    iprop(π.ds_handler_name ⤳ - -∗ Rec (expr_fill K (Waiting false)) h' ς' fns ≈≈> π)) $$ hγ hf hh hsim
  iintro %h' %ς' hw
  iexact hw

end src_lifting_default_params

section linking
variable [params : RecLabelParams] {GF : BundledGFunctors.{s+1,s+1,s+1}} [DimsumGS GF]
  {ml mr : ModTrans.{s,0} rec_event} [VisNoAng ml] [VisNoAng mr]
  [Inhabited ml.m_state] [Inhabited mr.m_state] {fs_l fs_r : GSet Ident} {ts : TgtSrc}
local bi (IProp GF)
local notation "RLink" => link_trans (rec_link_filter fs_l fs_r) ml mr

@[rocq_alias dimsum.examples.iris.rec.rec_link_recv_switch]
def rec_link_recv_switch (π : DSHandler (GF := GF) true ts RLink) (γ : LinkingMNames ml mr)
    (cs : List SeqProductCase) (e : RecEvent) : IProp GF :=
  match e with
  | ERCall f vs h ς =>
    if f ∈ fs_l then link_recv_switch.{s,0,0} π γ SPLeft (none :: cs) (ERCall f vs h ς)
    else if f ∈ fs_r then link_recv_switch.{s,0,0} π γ SPRight (none :: cs) (ERCall f vs h ς)
    else iprop(False)
  | ERReturn ret h ς =>
    match cs with
    | some SPLeft :: cs => link_recv_switch.{s,0,0} π γ SPLeft cs (ERReturn ret h ς)
    | some SPRight :: cs => link_recv_switch.{s,0,0} π γ SPRight cs (ERReturn ret h ς)
    | _ => iprop(False)

section gen_rules

@[rocq_alias dimsum.examples.iris.rec.sim_gen_rec_link_init_waiting]
theorem sim_gen_rec_link_init_waiting {π : DSHandler (GF := GF) true ts RLink} {γ : LinkingMNames ml mr}
    (σl : ml.m_state) (σr : mr.m_state) (cs : List SeqProductCase) :
    ⊢ (link_left_handler.{s,0,0} π γ).ds_handler_name ⤳ σl -∗ (link_right_handler.{s,0,0} π γ).ds_handler_name ⤳ σr -∗
      π.ds_handler_name ⤳ - -∗
      link_waiting.{s,0,0} π γ cs -∗ (((MLFRun none,cs),σl),σr) ≈≈> π :=
  sim_gen_link_init_waiting.{s,0,0} π γ σl σr cs

private theorem rec_link_call_choice {f : Ident} (cs : List SeqProductCase)
    (vs : List RecVal) (h : HeapState) (ς : label_state) (hf : f ∈ fs_l ∨ f ∈ fs_r) :
    ∃ c : SeqProductSide, rec_link_filter fs_l fs_r none cs (ERCall f vs h ς)
      (some c) (none :: cs) (ERCall f vs h ς) true := by
  by_cases hl : f ∈ fs_l
  · exact ⟨SPLeft,rfl,rfl,by simp [hl],rfl,by simp⟩
  exact ⟨SPRight,rfl,rfl,by simp [hl,hf.resolve_left hl],rfl,by simp⟩

private theorem rec_link_recv_eq {π : DSHandler (GF := GF) true ts RLink} {γ : LinkingMNames ml mr}
    {cs cs' : List SeqProductCase} {e e' : RecEvent} {c : SeqProductSide} {ok : Bool}
    (hr : rec_link_filter fs_l fs_r none cs e (some c) cs' e' ok) :
    rec_link_recv_switch π γ cs e' = link_recv_switch.{s,0,0} π γ c cs' e' := by
  obtain ⟨rfl,rfl,hr⟩ := hr
  cases e' with
  | ERCall f vs h ς =>
    obtain ⟨hc,rfl,_⟩ := hr
    by_cases hl : f ∈ fs_l
    · simp [hl] at hc
      subst c
      simp only [rec_link_recv_switch,ite_eq_left hl]
    by_cases h' : f ∈ fs_r
    · simp [hl,h'] at hc
      subst c
      simp only [rec_link_recv_switch,ite_eq_right hl,ite_eq_left h']
    simp [hl,h'] at hc
  | ERReturn v h ς =>
    obtain ⟨rfl,_⟩ := hr
    cases c <;> rfl

@[rocq_alias dimsum.examples.iris.rec.sim_gen_rec_link_init]
theorem sim_gen_rec_link_init {π : DSHandler (GF := GF) true ts RLink} {γ : LinkingMNames ml mr}
    (σl : ml.m_state) (σr : mr.m_state) :
    ⊢ (link_left_handler.{s,0,0} π γ).ds_handler_name ⤳ σl -∗ (link_right_handler.{s,0,0} π γ).ds_handler_name ⤳ σr -∗
      π.ds_handler_name ⤳ - -∗
      (∀/∃{ts} f vs h ς, ⌜f ∈ fs_l ∨ f ∈ fs_r⌝ -∗/∗{ts}
        |~[(¿ERCall f vs h ς) @ π]~> |~[- @ π]~> rec_link_recv_switch π γ [] (ERCall f vs h ς)) -∗
      (((MLFRun none,[]),σl),σr) ≈≈> π := by
  iintro hl hr hp hs
  iapply sim_gen_rec_link_init_waiting (π := π) (γ := γ) σl σr [] $$ hl hr hp
  iapply link_waiting_intro.{s,0,0}
  cases ts <;> simp only [ts_all_ex,ts_wand_star]
  · iintro %e %c %cs' %e' %ok %hR
    imodintro
    have hrecv := rec_link_recv_eq (π := π) (γ := γ) hR
    obtain ⟨rfl,_,he⟩ := hR
    cases e' with
    | ERReturn v h ς => exact nomatch he.1
    | ERCall f vs h ς =>
      have hf : f ∈ fs_l ∨ f ∈ fs_r := by
        by_cases hl : f ∈ fs_l
        · exact .inl hl
        have hc := he.1
        simp [hl] at hc
        by_cases hr : f ∈ fs_r
        · exact .inr hr
        simp [hr] at hc
      imod hs $$ %f %vs %h %ς %hf with hs
      imod hs with hs
      rw [← hrecv]
      iexact hs
  · icases hs with ⟨%f,%vs,%h,%ς,%hf,hs⟩
    obtain ⟨c,hR⟩ := rec_link_call_choice [] vs h ς hf
    iexists ERCall f vs h ς,c,[none],ERCall f vs h ς,true
    isplit
    · ipureintro; exact hR
    imodintro
    imod hs with hs
    imod hs with hs
    rw [← rec_link_recv_eq hR]
    iexact hs

@[rocq_alias dimsum.examples.iris.rec.rec_link_recv_intro_Call_left]
theorem rec_link_recv_intro_Call_left {π : DSHandler (GF := GF) true ts RLink} {γ : LinkingMNames ml mr}
    (f : Ident) (vs : List RecVal) (h : HeapState) (ς : label_state) (P : IProp GF)
    (cs : List SeqProductCase) (hl : f ∈ fs_l) :
    ⊢ link_left_handler.{s,0,0} π γ ⤆ P -∗
      ((¿[(ERCall f vs h ς) @ link_left_handler.{s,0,0} π γ]~> Γ_link_in π (none :: cs)) -∗ P) -∗
      rec_link_recv_switch π γ cs (ERCall f vs h ς) := by
  simp only [rec_link_recv_switch,ite_eq_left hl,link_recv_switch]
  iintro hs hw
  iexists P
  iframe

@[rocq_alias dimsum.examples.iris.rec.rec_link_recv_intro_Call_right]
theorem rec_link_recv_intro_Call_right {π : DSHandler (GF := GF) true ts RLink} {γ : LinkingMNames ml mr}
    (f : Ident) (vs : List RecVal) (h : HeapState) (ς : label_state) (P : IProp GF)
    (cs : List SeqProductCase) (hl : f ∉ fs_l) (hr : f ∈ fs_r) :
    ⊢ link_right_handler.{s,0,0} π γ ⤆ P -∗
      ((¿[(ERCall f vs h ς) @ link_right_handler.{s,0,0} π γ]~> Γ_link_in π (none :: cs)) -∗ P) -∗
      rec_link_recv_switch π γ cs (ERCall f vs h ς) := by
  simp only [rec_link_recv_switch,ite_eq_right hl,ite_eq_left hr,link_recv_switch]
  iintro hs hw
  iexists P
  iframe

@[rocq_alias dimsum.examples.iris.rec.rec_link_recv_intro_Return_left]
theorem rec_link_recv_intro_Return_left {π : DSHandler (GF := GF) true ts RLink} {γ : LinkingMNames ml mr}
    (ret : RecVal) (h : HeapState) (ς : label_state) (P : IProp GF)
    (cs : List SeqProductCase) :
    ⊢ link_left_handler.{s,0,0} π γ ⤆ P -∗
      ((¿[(ERReturn ret h ς) @ link_left_handler.{s,0,0} π γ]~> Γ_link_in π cs) -∗ P) -∗
      rec_link_recv_switch π γ (some SPLeft :: cs) (ERReturn ret h ς) := by
  simp only [rec_link_recv_switch,link_recv_switch]
  iintro hs hw
  iexists P
  iframe

@[rocq_alias dimsum.examples.iris.rec.rec_link_recv_intro_Return_right]
theorem rec_link_recv_intro_Return_right {π : DSHandler (GF := GF) true ts RLink} {γ : LinkingMNames ml mr}
    (ret : RecVal) (h : HeapState) (ς : label_state) (P : IProp GF)
    (cs : List SeqProductCase) :
    ⊢ link_right_handler.{s,0,0} π γ ⤆ P -∗
      ((¿[(ERReturn ret h ς) @ link_right_handler.{s,0,0} π γ]~> Γ_link_in π cs) -∗ P) -∗
      rec_link_recv_switch π γ (some SPRight :: cs) (ERReturn ret h ς) := by
  simp only [rec_link_recv_switch,link_recv_switch]
  iintro hs hw
  iexists P
  iframe

end gen_rules
section tgt_rules

@[rocq_alias dimsum.examples.iris.rec.tgt_rec_link_waiting_intro_Call]
theorem tgt_rec_link_waiting_intro_Call {π : DSHandler (GF := GF) true Tgt RLink} {γ : LinkingMNames ml mr}
    (cs : List SeqProductCase) :
    ⊢ (∀ e, |~[(¿ e) @ π]~> |~[- @ π]~>
        ∃ f vs h ς, ⌜e = ERCall f vs h ς⌝ ∗ rec_link_recv_switch π γ cs (ERCall f vs h ς)) -∗
      link_waiting.{s,0,0} π γ cs := by
  iintro hs
  iapply link_waiting_intro.{s,0,0}
  simp only [ts_all_ex,ts_wand_star]
  iintro %e %c %cs' %e' %ok %hR
  imodintro
  rw [← rec_link_recv_eq hR]
  imod hs $$ %e' with hs
  imod hs with ⟨%f,%vs,%h,%ς,%he,hs⟩
  subst e'
  iexact hs

@[rocq_alias dimsum.examples.iris.rec.tgt_rec_link_waiting_intro_Return]
theorem tgt_rec_link_waiting_intro_Return {π : DSHandler (GF := GF) true Tgt RLink} {γ : LinkingMNames ml mr}
    (cs : List SeqProductCase) :
    ⊢ (∀ e, |~[(¿ e) @ π]~> |~[- @ π]~>
        ∃ ret h ς, ⌜e = ERReturn ret h ς⌝ ∗ rec_link_recv_switch π γ cs (ERReturn ret h ς)) -∗
      link_waiting.{s,0,0} π γ cs := by
  iintro hs
  iapply link_waiting_intro.{s,0,0}
  simp only [ts_all_ex,ts_wand_star]
  iintro %e %c %cs' %e' %ok %hR
  imodintro
  rw [← rec_link_recv_eq hR]
  imod hs $$ %e' with hs
  imod hs with ⟨%ret,%h,%ς,%he,hs⟩
  subst e'
  iexact hs

end tgt_rules

section src_rules

@[rocq_alias dimsum.examples.iris.rec.src_rec_link_waiting_intro_Call]
theorem src_rec_link_waiting_intro_Call {π : DSHandler (GF := GF) true Src RLink} {γ : LinkingMNames ml mr}
    (cs : List SeqProductCase) :
    ⊢ (∃ f vs h ς, ⌜f ∈ fs_l ∨ f ∈ fs_r⌝ ∗
        |~[(¿ERCall f vs h ς) @ π]~> |~[- @ π]~> rec_link_recv_switch π γ cs (ERCall f vs h ς)) -∗
      link_waiting.{s,0,0} π γ cs := by
  iintro ⟨%f,%vs,%h,%ς,%hf,hs⟩
  iapply link_waiting_intro.{s,0,0}
  simp only [ts_all_ex,ts_wand_star]
  obtain ⟨c,hR⟩ := rec_link_call_choice cs vs h ς hf
  iexists ERCall f vs h ς,c,none :: cs,ERCall f vs h ς,true
  isplit
  · ipureintro; exact hR
  imodintro
  imod hs with hs
  imod hs with hs
  rw [← rec_link_recv_eq hR]
  iexact hs

@[rocq_alias dimsum.examples.iris.rec.src_rec_link_waiting_intro_Return]
theorem src_rec_link_waiting_intro_Return {π : DSHandler (GF := GF) true Src RLink} {γ : LinkingMNames ml mr}
    (c : SeqProductSide) (cs : List SeqProductCase) :
    ⊢ (∃ ret h ς, |~[(¿ERReturn ret h ς) @ π]~> |~[- @ π]~>
        rec_link_recv_switch π γ (some c :: cs) (ERReturn ret h ς)) -∗
      link_waiting.{s,0,0} π γ (some c :: cs) := by
  iintro ⟨%ret,%h,%ς,hs⟩
  iapply link_waiting_intro.{s,0,0}
  simp only [ts_all_ex,ts_wand_star]
  have hR : rec_link_filter fs_l fs_r none (some c :: cs) (ERReturn ret h ς) (some c) cs
      (ERReturn ret h ς) true := ⟨rfl,rfl,rfl,by simp⟩
  iexists ERReturn ret h ς,c,cs,ERReturn ret h ς,true
  isplit
  · ipureintro; exact hR
  imodintro
  rw [← rec_link_recv_eq hR]
  iexact hs

end src_rules

@[rocq_alias dimsum.examples.iris.rec.rec_link_left_handler_Call_right]
theorem rec_link_left_handler_Call_right {π : DSHandler (GF := GF) true ts RLink} {γ : LinkingMNames ml mr}
    (P : IProp GF) (cs : List SeqProductCase) (f : Ident) (es : List RecVal) (h : HeapState) (ς : label_state) (hr : f ∈ fs_r) (hl : f ∉ fs_l) :
    ⊢ Γ_link_in π cs -∗
      ((¿[(ERCall f es h ς) @ link_right_handler.{s,0,0} π γ]~> Γ_link_in π (some SPLeft :: cs)) -∗ P) -∗
      |~[(¡ERCall f es h ς) @ link_left_handler.{s,0,0} π γ ⤳ link_right_handler.{s,0,0} π γ]~> P := by
  apply simple_link_left_to_right.{s,0,0} π γ
  change rec_link_filterF fs_l fs_r (some SPLeft) cs (ERCall f es h ς) = _
  simp [rec_link_filterF,guard,hl,hr]

@[rocq_alias dimsum.examples.iris.rec.rec_link_left_handler_Return_right]
theorem rec_link_left_handler_Return_right {π : DSHandler (GF := GF) true ts RLink} {γ : LinkingMNames ml mr}
    (P : IProp GF) (cs : List SeqProductCase) (v : RecVal) (h : HeapState) (ς : label_state) :
    ⊢ Γ_link_in π (some SPRight :: cs) -∗
      ((¿[(ERReturn v h ς) @ link_right_handler.{s,0,0} π γ]~> Γ_link_in π cs) -∗ P) -∗
      |~[(¡ERReturn v h ς) @ link_left_handler.{s,0,0} π γ ⤳ link_right_handler.{s,0,0} π γ]~> P := by
  apply simple_link_left_to_right.{s,0,0} π γ
  change rec_link_filterF fs_l fs_r (some SPLeft) (some SPRight :: cs) (ERReturn v h ς) = _
  simp [rec_link_filterF,guard]

@[rocq_alias dimsum.examples.iris.rec.rec_link_left_handler_Call_external]
theorem rec_link_left_handler_Call_external {π : DSHandler (GF := GF) true ts RLink} {γ : LinkingMNames ml mr}
    (cs : List SeqProductCase) (f : Ident) (es : List RecVal) (h : HeapState) (ς : label_state) (hr : f ∉ fs_r) (hl : f ∉ fs_l) :
    ⊢ Γ_link_in π cs -∗
      (|~[(¡ERCall f es h ς) @ π]~> link_waiting.{s,0,0} π γ (some SPLeft :: cs)) -∗
      |~[(¡ERCall f es h ς) @ link_left_handler.{s,0,0} π γ] := by
  apply simple_link_left_to_env.{s,0,0} π γ
  change rec_link_filterF fs_l fs_r (some SPLeft) cs (ERCall f es h ς) = _
  simp [rec_link_filterF,guard,hl,hr]

@[rocq_alias dimsum.examples.iris.rec.rec_link_left_handler_Return_external]
theorem rec_link_left_handler_Return_external {π : DSHandler (GF := GF) true ts RLink} {γ : LinkingMNames ml mr}
    (cs : List SeqProductCase) (v : RecVal) (h : HeapState) (ς : label_state) :
    ⊢ Γ_link_in π (none :: cs) -∗
      (|~[(¡ERReturn v h ς) @ π]~> link_waiting.{s,0,0} π γ cs) -∗
      |~[(¡ERReturn v h ς) @ link_left_handler.{s,0,0} π γ] := by
  apply simple_link_left_to_env.{s,0,0} π γ
  change rec_link_filterF fs_l fs_r (some SPLeft) (none :: cs) (ERReturn v h ς) = _
  simp [rec_link_filterF,guard]

@[rocq_alias dimsum.examples.iris.rec.rec_link_right_handler_Call_left]
theorem rec_link_right_handler_Call_left {π : DSHandler (GF := GF) true ts RLink} {γ : LinkingMNames ml mr}
    (P : IProp GF) (cs : List SeqProductCase) (f : Ident) (es : List RecVal) (h : HeapState) (ς : label_state) (hl : f ∈ fs_l) :
    ⊢ Γ_link_in π cs -∗
      ((¿[(ERCall f es h ς) @ link_left_handler.{s,0,0} π γ]~> Γ_link_in π (some SPRight :: cs)) -∗ P) -∗
      |~[(¡ERCall f es h ς) @ link_right_handler.{s,0,0} π γ ⤳ link_left_handler.{s,0,0} π γ]~> P := by
  apply simple_link_right_to_left.{s,0,0} π γ
  change rec_link_filterF fs_l fs_r (some SPRight) cs (ERCall f es h ς) = _
  simp [rec_link_filterF,guard,hl]

@[rocq_alias dimsum.examples.iris.rec.rec_link_right_handler_Return_left]
theorem rec_link_right_handler_Return_left {π : DSHandler (GF := GF) true ts RLink} {γ : LinkingMNames ml mr}
    (P : IProp GF) (cs : List SeqProductCase) (v : RecVal) (h : HeapState) (ς : label_state) :
    ⊢ Γ_link_in π (some SPLeft :: cs) -∗
      ((¿[(ERReturn v h ς) @ link_left_handler.{s,0,0} π γ]~> Γ_link_in π cs) -∗ P) -∗
      |~[(¡ERReturn v h ς) @ link_right_handler.{s,0,0} π γ ⤳ link_left_handler.{s,0,0} π γ]~> P := by
  apply simple_link_right_to_left.{s,0,0} π γ
  change rec_link_filterF fs_l fs_r (some SPRight) (some SPLeft :: cs) (ERReturn v h ς) = _
  simp [rec_link_filterF,guard]

@[rocq_alias dimsum.examples.iris.rec.rec_link_right_handler_Call_external]
theorem rec_link_right_handler_Call_external {π : DSHandler (GF := GF) true ts RLink} {γ : LinkingMNames ml mr}
    (cs : List SeqProductCase) (f : Ident) (es : List RecVal) (h : HeapState) (ς : label_state) (hr : f ∉ fs_r) (hl : f ∉ fs_l) :
    ⊢ Γ_link_in π cs -∗
      (|~[(¡ERCall f es h ς) @ π]~> link_waiting.{s,0,0} π γ (some SPRight :: cs)) -∗
      |~[(¡ERCall f es h ς) @ link_right_handler.{s,0,0} π γ] := by
  apply simple_link_right_to_env.{s,0,0} π γ
  change rec_link_filterF fs_l fs_r (some SPRight) cs (ERCall f es h ς) = _
  simp [rec_link_filterF,guard,hl,hr]

@[rocq_alias dimsum.examples.iris.rec.rec_link_right_handler_Return_external]
theorem rec_link_right_handler_Return_external {π : DSHandler (GF := GF) true ts RLink} {γ : LinkingMNames ml mr}
    (cs : List SeqProductCase) (v : RecVal) (h : HeapState) (ς : label_state) :
    ⊢ Γ_link_in π (none :: cs) -∗
      (|~[(¡ERReturn v h ς) @ π]~> link_waiting.{s,0,0} π γ cs) -∗
      |~[(¡ERReturn v h ς) @ link_right_handler.{s,0,0} π γ] := by
  apply simple_link_right_to_env.{s,0,0} π γ
  change rec_link_filterF fs_l fs_r (some SPRight) (none :: cs) (ERReturn v h ς) = _
  simp [rec_link_filterF,guard]

end linking

attribute [irreducible] rec_link_recv_switch rec_waiting

end HotpotRec

end DimSum.Examples
