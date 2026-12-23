/-
DimSum, dimsum/itree/rec.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.ITree.Upstream
public import DimSum.ITree.Events
import DimSum.Universes
import DimSum.Module
import DimSum.Axioms
public import DimSum.ITreeMod
public import DimSum.Examples.Rec

/-! The Rec interpreter and its equivalence to the transition system. -/

@[expose] public section

noncomputable section
namespace DimSum.ITree

open DimSum.Examples Iris.Std Iris.Std.PartialMap Iris.Std.LawfulPartialMap

variable [params : RecLabelParams]

local notation "Fns" => GMap Ident FnDef
local notation "RS" => (RecState : Type)
local notation "RecE" => moduleE rec_event RS
local notation "Tree" => itree RecE void
local notation "Small" => SmallITree.itree RecE void
local notation "RT" => itree_trans rec_event RS
local notation "CT" => itree (callE RecExpr RecVal +' RecE) RecVal

section State

variable {E : Type → Type _} [stateE RS -< E]

@[rocq_alias dimsum.core.itree.rec.get_rec_heap]
def get_rec_heap : itree E HeapState :=
  ITree.bind (get_state (S := RS)) fun σ => Ret σ.st_heap

@[rocq_alias dimsum.core.itree.rec.set_rec_heap]
def set_rec_heap (h : HeapState) : itree E PUnit.{1} :=
  ITree.bind (get_state (S := RS)) fun σ =>
  ITree.bind (set_state (Rec σ.st_expr h σ.st_label σ.st_fns : RS)) fun _ =>
  Ret .unit

@[rocq_alias dimsum.core.itree.rec.get_rec_label_state]
def get_rec_label_state : itree E label_state :=
  ITree.bind (get_state (S := RS)) fun σ => Ret σ.st_label

@[rocq_alias dimsum.core.itree.rec.set_rec_label_state]
def set_rec_label_state (ς : label_state) : itree E PUnit.{1} :=
  ITree.bind (get_state (S := RS)) fun σ =>
  ITree.bind (set_state (Rec σ.st_expr σ.st_heap ς σ.st_fns : RS)) fun _ =>
  Ret .unit

@[rocq_alias dimsum.core.itree.rec.get_rec_fns]
def get_rec_fns : itree E Fns :=
  ITree.bind (get_state (S := RS)) fun σ => Ret σ.st_fns

end State

@[rocq_alias dimsum.core.itree.rec.rec_expr_itree]
def rec_expr_itree (e : RecExpr) : CT :=
  match e with
  | Val v => Ret v
  | BinOp e₁ op e₂ =>
    ITree.bind (call e₁) fun v₁ =>
    ITree.bind (call e₂) fun v₂ =>
    ITree.bind ((eval_binop op v₁ v₂) ?ᵢ) fun v => Ret v
  | Load e₁ =>
    ITree.bind (call e₁) fun v₁ =>
    ITree.bind ((val_to_loc v₁) ?ᵢ) fun l =>
    ITree.bind get_rec_heap fun h =>
    ITree.bind ((h.h_heap !! l) ?ᵢ) fun v => Ret v
  | Store e₁ e₂ =>
    ITree.bind (call e₁) fun v₁ =>
    ITree.bind (call e₂) fun v₂ =>
    ITree.bind ((val_to_loc v₁) ?ᵢ) fun l =>
    ITree.bind get_rec_heap fun h =>
    ITree.bind (assume (heap_alive h l)) fun _ =>
    ITree.bind (set_rec_heap (heap_update h l v₂)) fun _ => Ret v₂
  | If e₁ e₂ e₃ =>
    ITree.bind (call e₁) fun v₁ =>
    ITree.bind ((val_to_bool v₁) ?ᵢ) fun b =>
    if b then call e₂ else call e₃
  | LetE x e₁ e₂ =>
    ITree.bind (call e₁) fun v₁ =>
    call (Examples.subst x v₁ e₂)
  | AllocA xs e' =>
    ITree.bind (assume (∀ z ∈ xs.map Prod.snd, 0 < z)) fun _ =>
    ITree.bind get_rec_heap fun h =>
    ITree.bind get_rec_label_state fun ς =>
    ITree.bind (demonic (List Loc)) fun ls =>
    ITree.bind (demonic (List label)) fun ιs =>
    ITree.bind (demonic HeapState) fun h' =>
    ITree.bind (demonic label_state) fun ς' =>
    ITree.bind (assert (heap_alloc_list (xs.map Prod.snd) ls h h')) fun _ =>
    ITree.bind (assert (label_state_alloc_list (xs.map Prod.snd) ls ιs ς ς')) fun _ =>
    ITree.bind (set_rec_heap h') fun _ =>
    ITree.bind (set_rec_label_state ς') fun _ =>
    ITree.bind (call (subst_l (xs.map Prod.fst) (List.zipWith ValLoc ls ιs) e')) fun v =>
    ITree.bind get_rec_heap fun he =>
    ITree.bind (angelic HeapState) fun he' =>
    ITree.bind get_rec_label_state fun ςe =>
    ITree.bind (angelic label_state) fun ςe' =>
    ITree.bind (assume (heap_free_list (ls.zip (xs.map Prod.snd)) he he')) fun _ =>
    ITree.bind (assume (label_state_free_list (ls.zip (xs.map Prod.snd)) ςe ςe')) fun _ =>
    ITree.bind (set_rec_heap he') fun _ =>
    ITree.bind (set_rec_label_state ςe') fun _ => Ret v
  | RecExpr.Call e' es =>
    ITree.bind (call e') fun v =>
    ITree.bind (ITree.flat_map call es) fun vs =>
    ITree.bind ((val_to_fn v) ?ᵢ) fun f =>
    ITree.bind get_rec_fns fun fns =>
    match fns !! f with
    | some fn =>
      ITree.bind get_rec_label_state fun ς =>
      ITree.bind (demonic label_state) fun ς' =>
      ITree.bind (assert (label_state_call f ς ς')) fun _ =>
      ITree.bind (set_rec_label_state ς') fun _ =>
      ITree.bind (assume (vs.length = fn.fd_args.length)) fun _ =>
      call (AllocA fn.fd_vars (subst_static f fn.fd_static_vars
        (static_labels f (fn.fd_static_vars.map Prod.snd) ς') (subst_l fn.fd_args vs fn.fd_body)))
    | none =>
      ITree.bind get_rec_heap fun h =>
      ITree.bind get_rec_label_state fun ς =>
      ITree.bind (visible (EV := rec_event) (Outgoing,ERCall f vs h ς)) fun _ =>
      call (Waiting true)
  | Waiting b =>
    ITree.bind (demonic Bool) fun c =>
    if c then
      ITree.bind get_rec_fns fun fns =>
      ITree.bind (demonic Ident) fun f =>
      ITree.bind (demonic (List RecVal)) fun vs =>
      ITree.bind (demonic HeapState) fun h =>
      ITree.bind (demonic label_state) fun ς =>
      ITree.bind ((fns !! f) !ᵢ) fun _ =>
      ITree.bind (set_rec_heap h) fun _ =>
      ITree.bind (set_rec_label_state ς) fun _ =>
      ITree.bind (visible (EV := rec_event) (Incoming,ERCall f vs h ς)) fun _ =>
      ITree.bind (call (RecExpr.Call (Val (ValFn f)) (vs.map Val))) fun v =>
      ITree.bind get_rec_heap fun h' =>
      ITree.bind get_rec_label_state fun ς' =>
      ITree.bind (visible (EV := rec_event) (Outgoing,ERReturn v h' ς')) fun _ =>
      call (Waiting b)
    else
      ITree.bind (assert (b = true)) fun _ =>
      ITree.bind (demonic RecVal) fun v =>
      ITree.bind (demonic HeapState) fun h =>
      ITree.bind (demonic label_state) fun ς =>
      ITree.bind (set_rec_heap h) fun _ =>
      ITree.bind (set_rec_label_state ς) fun _ =>
      ITree.bind (visible (EV := rec_event) (Incoming,ERReturn v h ς)) fun _ =>
      Ret v
  | _ => UB

@[rocq_alias dimsum.core.itree.rec.rec_itree]
def rec_itree : Tree :=
  ITree.bind (rec' rec_expr_itree (Waiting false)) (fun _ => NB)

/-! ## The expression invariant (136–193) -/

@[rocq_alias dimsum.core.itree.rec.rec_itree_expr_inv]
protected def rec_itree_expr_inv : RecExpr → Bool
  | Var _ | Val _ => true
  | BinOp e₁ _ e₂ | Store e₁ e₂ | LetE _ e₁ e₂ =>
    DimSum.ITree.rec_itree_expr_inv e₁ && DimSum.ITree.rec_itree_expr_inv e₂
  | Load e => DimSum.ITree.rec_itree_expr_inv e
  | If e e₁ e₂ =>
    DimSum.ITree.rec_itree_expr_inv e && DimSum.ITree.rec_itree_expr_inv e₁ &&
      DimSum.ITree.rec_itree_expr_inv e₂
  | RecExpr.Call e args => DimSum.ITree.rec_itree_expr_inv e && allArgs args
  | AllocA _ e => DimSum.ITree.rec_itree_expr_inv e
  | FreeA _ _ | ReturnExt _ _ => false
  | Waiting _ => true
where
  allArgs : List RecExpr → Bool
    | [] => true
    | a :: rest => DimSum.ITree.rec_itree_expr_inv a && allArgs rest

open DimSum.ITree (rec_itree_expr_inv)

private theorem inv_allArgs (es : List RecExpr) :
    rec_itree_expr_inv.allArgs es = es.all rec_itree_expr_inv := by
  induction es with
  | nil => rfl
  | cons x xs ih => rw [rec_itree_expr_inv.allArgs,List.all_cons,ih]

@[rocq_alias dimsum.core.itree.rec.rec_itree_expr_inv_forallb]
protected theorem rec_itree_expr_inv_forallb (vs : List RecVal) : (vs.map Val).all rec_itree_expr_inv := by
  simp [List.all_eq_true,rec_itree_expr_inv]

open DimSum.ITree (rec_itree_expr_inv_forallb)

@[rocq_alias dimsum.core.itree.rec.rec_itree_expr_inv_subst]
protected theorem rec_itree_expr_inv_subst (x : Ident) (v : RecVal) (e : RecExpr) :
    rec_itree_expr_inv e → rec_itree_expr_inv (Examples.subst x v e) := by
  induction e using expr_ind <;>
    simp only [Examples.subst,subst_mapArgs,rec_itree_expr_inv,inv_allArgs,
      Bool.and_eq_true,List.all_eq_true]
  case var y => split <;> simp [rec_itree_expr_inv]
  case letE y => split <;> grind
  case call e args ih ihs =>
    rintro ⟨he,ha⟩
    refine ⟨ih he,?_⟩
    intro y hy
    obtain ⟨a,h,rfl⟩ := List.mem_map.mp hy
    exact ihs a h (ha a h)
  all_goals grind

open DimSum.ITree (rec_itree_expr_inv_subst)

@[rocq_alias dimsum.core.itree.rec.rec_itree_expr_inv_subst_l]
protected theorem rec_itree_expr_inv_subst_l (xs : List Ident) (vs : List RecVal) (e : RecExpr) :
    rec_itree_expr_inv e → rec_itree_expr_inv (subst_l xs vs e) := by
  induction xs generalizing vs e with
  | nil => exact id
  | cons x xs ih =>
    cases vs with
    | nil => exact id
    | cons v vs => exact fun h => ih vs _ (rec_itree_expr_inv_subst x v e h)

open DimSum.ITree (rec_itree_expr_inv_subst_l)

@[rocq_alias dimsum.core.itree.rec.is_static_expr_rec_itree_expr_inv]
protected theorem is_static_expr_rec_itree_expr_inv (e : RecExpr) :
    is_static_expr false e → rec_itree_expr_inv e := by
  induction e using expr_ind <;>
    simp only [is_static_expr,is_static_expr_allArgs,rec_itree_expr_inv,inv_allArgs,
      Bool.and_eq_true,List.all_eq_true]
  case call e args ih ihs =>
    rintro ⟨he,ha⟩
    exact ⟨ih he,fun a h => ihs a h (ha a h)⟩
  all_goals grind

open DimSum.ITree (is_static_expr_rec_itree_expr_inv)

/-! ## Equivalence (195–end) -/

@[rocq_alias dimsum.core.itree.rec.rec_itree_refines_rec_call]
theorem rec_itree_refines_rec_call (t : Small) (e : RecExpr) (h : HeapState)
    (ς : label_state) (fns : Fns) (k : List RecVal → Tree) (K : List ExprEctx) (vf : RecVal)
    (args : List RecExpr) (b : Bool) (n : Ordinal.{1})
    (ht : t ⊒ ↓ᵢ(ITree.bind (interp (recursive' rec_expr_itree) (ITree.flat_map call args)) k))
    (ha : ∀ t' e' h' ς' K' a (k : RecVal → Tree), a ∈ args →
      t' ⊒ ↓ᵢ(Tau (ITree.bind (rec' rec_expr_itree a) k)) →
      (∀ t'' e'' h'' ς'' v, t'' ⊒ ↓ᵢ(k v) →
        (t'',Rec e'' h'' ς'' fns) ⪯{RT,rec_trans,n,b}
          Rec (expr_fill K' (Val v)) h'' ς'' fns) →
      (t',Rec e' h' ς' fns) ⪯{RT,rec_trans,n,b}
          Rec (expr_fill K' a) h' ς' fns)
    (hr : ∀ t' e' h' ς' vs, t' ⊒ ↓ᵢ(k vs) →
      (t',Rec e' h' ς' fns) ⪯{RT,rec_trans,n,b}
          Rec (expr_fill K (RecExpr.Call (Val vf) (vs.map Val))) h' ς' fns) :
    (t,Rec e h ς fns) ⪯{RT,rec_trans,n,b}
          Rec (expr_fill K (RecExpr.Call (Val vf) args)) h ς fns := by
  let vs : List RecVal := []
  change t ⊒ ↓ᵢ(ITree.bind (interp (recursive' rec_expr_itree)
    (ITree.flat_map call args)) (fun xs => k (vs ++ xs))) at ht
  change (t,Rec e h ς fns) ⪯{RT,rec_trans,n,b}
          Rec (expr_fill K (RecExpr.Call (Val vf) (vs.map Val ++ args))) h ς fns
  clear_value vs
  induction args generalizing vs h ς e t with
  | nil =>
    rw [ITree.flat_map] at ht
    simp only [interp_ret, ITree.bind_ret_l] at ht
    simp only [List.append_nil] at ht ⊢
    exact hr _ _ _ _ vs ht
  | cons arg args ih =>
    rw [ITree.flat_map] at ht
    haveI : ITreeModEq t _ := ⟨ht⟩
    tstep_i
    intro u hu
    replace hu := tac_itree_step hu
    have hfill : RecExpr.Call (Val vf) (vs.map Val ++ arg :: args) =
        expr_fill [CallCtx vf vs args] arg := rfl
    rw [hfill,← expr_fill_app]
    refine ha _ e h ς ([CallCtx vf vs args] ++ K) arg _ List.mem_cons_self hu ?_
    intro t'' e' h' ς' v hv
    simp only [interp_bind,ITree.bind_bind,interp_ret,ITree.bind_ret_l] at hv
    have ha' := fun t e h ς K' a k (harg : a ∈ args) =>
      ha t e h ς K' a k (List.mem_cons_of_mem arg harg)
    specialize ih t'' e' h' ς' ha' (vs ++ [v])
    simp only [List.map_append,List.map_cons,List.map_nil,List.append_assoc,
      List.cons_append,List.nil_append] at ih
    exact ih hv

private def rec_i_ret (fns : Fns) (n : Ordinal.{1}) (K : List ExprEctx)
    (k : RecVal → Tree) : Prop :=
  ∀ v t' ei h' ς' b, t' ⊒ ↓ᵢ(k v) →
    (t',Rec ei h' ς' fns) ⪯{RT,rec_trans,n,b} Rec (expr_fill K (Val v)) h' ς' fns

private def rec_i_inv (fns : Fns) (n : Ordinal.{1}) (x : ITreeState rec_event RS)
    (y : RecState.{1}) : Prop :=
  let (t,Rec _ hi ςi fnsi) := x
  let ⟨es,hs,ςs,fnss⟩ := y
  ∃ K e, ∃ k : RecVal → Tree,
    t ⊒ ↓ᵢ(ITree.bind (rec' rec_expr_itree e) k) ∧
    RecExprFill es K e ∧ hi = hs ∧ ςi = ςs ∧ fnsi = fns ∧ fnss = fns ∧
    rec_itree_expr_inv e ∧ rec_i_ret fns n K k

private def rec_i_loop (fns : Fns) (n : Ordinal.{1}) : Prop :=
  ∀ m x y, m ⊆ n → rec_i_inv fns m x y → x ⪯{RT,rec_trans,m,true} y

-- The constructor cases after unfolding the recursive interpreter once (244).
private def rec_i_case (fns : Fns) (n : Ordinal.{1}) (e : RecExpr) : Prop :=
  ∀ (K : List ExprEctx) (k : RecVal → Tree) t ei h ς,
    t ⊒ ↓ᵢ(ITree.bind (interp (recursive' rec_expr_itree) (rec_expr_itree e)) k) →
    rec_itree_expr_inv e → rec_i_ret fns n K k →
    (t,Rec ei h ς fns) ⪯{RT,rec_trans,n,false} Rec (expr_fill K e) h ς fns

variable {fns : Fns} {n : Ordinal.{1}}

private theorem binop_i (loop : rec_i_loop fns n) (e₁ : RecExpr) (op : RecBinOp) (e₂ : RecExpr) :
    rec_i_case fns n (BinOp e₁ op e₂) := by
  intro K k t ei h ς ht hi hr
  simp only [rec_itree_expr_inv,Bool.and_eq_true] at hi
  simp only [rec_expr_itree] at ht
  haveI : ITreeModEq t _ := ⟨ht⟩
  tstep_i; intro_itree
  tstep_i; intro_itree
  apply loop n _ _ (o_le.refl _)
  refine ⟨BinOpLCtx op e₂ :: K,e₁,_,itree_mod_eq_proof,inferInstance,rfl,rfl,rfl,rfl,hi.1,?_⟩
  intro v₁ t₁ ei₁ h₁ ς₁ b₁ ht₁
  haveI : ITreeModEq t₁ _ := ⟨ht₁⟩
  tstep_i; intro_itree
  tstep_i; intro_itree
  apply loop n _ _ (o_le.refl _)
  simp only [expr_fill_cons,expr_fill_item]
  refine ⟨BinOpRCtx v₁ op :: K,e₂,_,itree_mod_eq_proof,inferInstance,rfl,rfl,rfl,rfl,hi.2,?_⟩
  intro v₂ t₂ ei₂ h₂ ς₂ b₂ ht₂
  haveI : ITreeModEq t₂ _ := ⟨ht₂⟩
  simp only [expr_fill_cons,expr_fill_item]
  tstep_s
  intro v hv
  tstep_i
  refine ⟨v,hv,?_⟩
  intro _ hret
  apply hr v
  simpa only [interp_ret, ITree.bind_ret_l] using hret

private theorem load_i (loop : rec_i_loop fns n) (e₁ : RecExpr) :
    rec_i_case fns n (Load e₁) := by
  intro K k t ei h ς ht hi hr
  simp only [rec_itree_expr_inv] at hi
  simp only [rec_expr_itree,get_rec_heap] at ht
  haveI : ITreeModEq t _ := ⟨ht⟩
  tstep_i; intro_itree
  tstep_i; intro_itree
  apply loop n _ _ (o_le.refl _)
  refine ⟨LoadCtx :: K,e₁,_,itree_mod_eq_proof,inferInstance,rfl,rfl,rfl,rfl,hi,?_⟩
  intro v₁ t₁ ei₁ h₁ ς₁ b₁ ht₁
  simp only [expr_fill_cons,expr_fill_item]
  tstep_s
  rintro l ι v rfl hv
  haveI : ITreeModEq t₁ _ := ⟨ht₁⟩
  tstep_i
  refine ⟨l,rfl,?_⟩
  intro_itree
  tstep_i; intro_itree
  tstep_i
  refine ⟨v,hv,?_⟩
  intro _ hret
  apply hr v
  simpa only [interp_ret, ITree.bind_ret_l] using hret

private theorem store_i (loop : rec_i_loop fns n) (e₁ e₂ : RecExpr) :
    rec_i_case fns n (Store e₁ e₂) := by
  intro K k t ei h ς ht hi hr
  simp only [rec_itree_expr_inv,Bool.and_eq_true] at hi
  simp only [rec_expr_itree,get_rec_heap,set_rec_heap] at ht
  haveI : ITreeModEq t _ := ⟨ht⟩
  tstep_i; intro_itree
  tstep_i; intro_itree
  apply loop n _ _ (o_le.refl _)
  refine ⟨StoreLCtx e₂ :: K,e₁,_,itree_mod_eq_proof,inferInstance,rfl,rfl,rfl,rfl,hi.1,?_⟩
  intro v₁ t₁ ei₁ h₁ ς₁ b₁ ht₁
  haveI : ITreeModEq t₁ _ := ⟨ht₁⟩
  tstep_i; intro_itree
  tstep_i; intro_itree
  apply loop n _ _ (o_le.refl _)
  simp only [expr_fill_cons,expr_fill_item]
  refine ⟨StoreRCtx v₁ :: K,e₂,_,itree_mod_eq_proof,inferInstance,rfl,rfl,rfl,rfl,hi.2,?_⟩
  intro v₂ t₂ ei₂ h₂ ς₂ b₂ ht₂
  simp only [expr_fill_cons,expr_fill_item]
  tstep_s
  rintro l ι rfl halive
  simp only [val_to_loc,assume_option] at ht₂
  haveI : ITreeModEq t₂ _ := ⟨ht₂⟩
  tstep_i; intro_itree
  tstep_i
  refine ⟨halive,?_⟩
  intro_itree
  tstep_i; intro_itree
  tstep_i
  intro _ hret
  apply hr v₂
  simpa only [interp_ret, ITree.bind_ret_l] using hret

private theorem if_i (loop : rec_i_loop fns n) (e₁ e₂ e₃ : RecExpr) :
    rec_i_case fns n (If e₁ e₂ e₃) := by
  intro K k t ei h ς ht hi hr
  simp only [rec_itree_expr_inv,Bool.and_eq_true] at hi
  simp only [rec_expr_itree] at ht
  haveI : ITreeModEq t _ := ⟨ht⟩
  tstep_i; intro_itree
  tstep_i; intro_itree
  apply loop n _ _ (o_le.refl _)
  refine ⟨IfCtx e₂ e₃ :: K,e₁,_,itree_mod_eq_proof,inferInstance,rfl,rfl,rfl,rfl,hi.1.1,?_⟩
  intro v₁ t₁ ei₁ h₁ ς₁ b₁ ht₁
  simp only [expr_fill_cons,expr_fill_item]
  tstep_s
  rintro b rfl
  simp only [val_to_bool,assume_option,ITree.bind_ret_l] at ht₁
  cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] at ht₁ ⊢ <;> haveI : ITreeModEq t₁ _ := ⟨ht₁⟩
  all_goals
    tstep_i; intro_itree
    tstep_i; intro_itree
    apply loop n _ _ (o_le.refl _)
  · exact ⟨K,e₃,k,itree_mod_eq_proof,inferInstance,rfl,rfl,rfl,rfl,hi.2,hr⟩
  · exact ⟨K,e₂,k,itree_mod_eq_proof,inferInstance,rfl,rfl,rfl,rfl,hi.1.2,hr⟩

private theorem let_i (loop : rec_i_loop fns n) (x : Ident) (e₁ e₂ : RecExpr) :
    rec_i_case fns n (LetE x e₁ e₂) := by
  intro K k t ei h ς ht hi hr
  simp only [rec_itree_expr_inv,Bool.and_eq_true] at hi
  simp only [rec_expr_itree] at ht
  haveI : ITreeModEq t _ := ⟨ht⟩
  tstep_i; intro_itree
  tstep_i; intro_itree
  apply loop n _ _ (o_le.refl _)
  refine ⟨LetECtx x e₂ :: K,e₁,_,itree_mod_eq_proof,inferInstance,rfl,rfl,rfl,rfl,hi.1,?_⟩
  intro v₁ t₁ ei₁ h₁ ς₁ b₁ ht₁
  haveI : ITreeModEq t₁ _ := ⟨ht₁⟩
  simp only [expr_fill_cons,expr_fill_item]
  tstep_s
  tstep_i; intro_itree
  tstep_i; intro_itree
  apply loop n _ _ (o_le.refl _)
  exact ⟨K,_,k,itree_mod_eq_proof,inferInstance,rfl,rfl,rfl,rfl,rec_itree_expr_inv_subst x v₁ e₂ hi.2,hr⟩

private theorem call_i (loop : rec_i_loop fns n) (e₁ : RecExpr) (args : List RecExpr) :
    rec_i_case fns n (RecExpr.Call e₁ args) := by
  intro K k t ei h ς ht hi hr
  simp only [rec_itree_expr_inv,inv_allArgs,Bool.and_eq_true,List.all_eq_true] at hi
  simp only [rec_expr_itree,get_rec_fns,get_rec_label_state,set_rec_label_state,get_rec_heap] at ht
  haveI : ITreeModEq t _ := ⟨ht⟩
  tstep_i; intro_itree
  tstep_i; intro_itree
  apply loop n _ _ (o_le.refl _)
  refine ⟨CallLCtx args :: K,e₁,_,itree_mod_eq_proof,inferInstance,rfl,rfl,rfl,rfl,hi.1,?_⟩
  intro vf t₁ ei₁ h₁ ς₁ b₁ ht₁
  dsimp only at ht₁
  rw [interp_bind, ITree.bind_bind] at ht₁
  apply tsim_mono_b_false
  refine rec_itree_refines_rec_call t₁ ei₁ h₁ ς₁ fns _ K vf args false n ht₁ ?_ ?_
  · intro t' e' h' ς' K' a k' ha ht' hr'
    haveI : ITreeModEq t' _ := ⟨ht'⟩
    tstep_i; intro_itree
    apply loop n _ _ (o_le.refl _)
    refine ⟨K',a,k',itree_mod_eq_proof,inferInstance,rfl,rfl,rfl,rfl,hi.2 a ha,?_⟩
    intro v t'' ei' h'' ς'' b ht''
    apply tsim_mono_b_false
    exact hr' t'' ei' h'' ς'' v ht''
  intro t₂ ei₂ h₂ ς₂ vs ht₂
  tstep_s
  rintro f rfl
  haveI : ITreeModEq t₂ _ := ⟨ht₂⟩
  tstep_i
  refine ⟨f,rfl,?_⟩
  intro_itree
  tstep_i
  unfold itree_mod_rel
  dsimp only
  intro t₃ ht₃
  simp only [interp_ret, ITree.bind_ret_l] at ht₃
  cases hf : fns !! f with
  | some fn =>
    simp only [hf] at ht₃
    haveI : ITreeModEq t₃ _ := ⟨ht₃⟩
    tstep_i; intro_itree
    tstep_i
    intro ς'
    intro_itree
    tstep_i
    intro hc
    intro_itree
    tstep_i; intro_itree
    tstep_i; intro_itree
    tstep_s
    refine Or.inl ⟨fn,ς',hf,hc,?_⟩
    intro hlen
    tstep_i
    refine ⟨hlen,?_⟩
    intro_itree
    tstep_i; intro_itree
    tstep_i; intro_itree
    apply loop n _ _ (o_le.refl _)
    refine ⟨K,_,k,itree_mod_eq_proof,inferInstance,rfl,rfl,rfl,rfl,?_,hr⟩
    rw [rec_itree_expr_inv,subst_static]
    apply rec_itree_expr_inv_subst_l
    apply rec_itree_expr_inv_subst_l
    exact is_static_expr_rec_itree_expr_inv _ fn.fd_static
  | none =>
    simp only [hf] at ht₃
    haveI : ITreeModEq t₃ _ := ⟨ht₃⟩
    tstep_i; intro_itree
    tstep_i; intro_itree
    tstep_i; intro_itree
    tstep_s
    refine Or.inr ⟨hf,rfl,?_⟩
    tstep_i; intro_itree
    tstep_i; intro_itree
    apply loop n _ _ (o_le.refl _)
    exact ⟨K,Waiting true,k,itree_mod_eq_proof,inferInstance,rfl,rfl,rfl,rfl,rfl,hr⟩

private theorem alloc_i (loop : rec_i_loop fns n) (xs : List (Ident × Int)) (e : RecExpr) :
    rec_i_case fns n (AllocA xs e) := by
  intro K k t ei h ς ht hi hr
  simp only [rec_itree_expr_inv] at hi
  by_cases hp : ∀ z ∈ xs.map Prod.snd, 0 < z
  case neg =>
    tstep_s
    obtain ⟨h',ha⟩ := heap_alloc_list_fresh (xs.map Prod.snd) ∅ h
    obtain ⟨ιs,ς',hl⟩ := label_state_alloc_list_inhabited _ _ ς (heap_alloc_list_length _ _ _ _ ha)
    exact ⟨_,ιs,h',ς',ha,hl,fun hpos => (hp hpos).elim⟩
  simp only [rec_expr_itree,get_rec_heap,get_rec_label_state,set_rec_heap,set_rec_label_state] at ht
  haveI : ITreeModEq t _ := ⟨ht⟩
  tstep_i
  refine ⟨hp,?_⟩
  intro_itree
  tstep_i; intro_itree
  tstep_i; intro_itree
  tstep_i
  intro ls
  intro_itree
  tstep_i
  intro ιs
  intro_itree
  tstep_i
  intro h'
  intro_itree
  tstep_i
  intro ς'
  intro_itree
  tstep_i
  intro ha
  intro_itree
  tstep_i
  intro hl
  intro_itree
  iterate 4 (tstep_i; intro_itree)
  iterate 2 (tstep_i; intro_itree)
  tstep_s
  refine ⟨ls,ιs,h',ς',ha,hl,?_⟩
  intro _
  apply loop n _ _ (o_le.refl _)
  refine ⟨FreeACtx (ls.zip (xs.map Prod.snd)) :: K,_,_,itree_mod_eq_proof,
    inferInstance,rfl,rfl,rfl,rfl,rec_itree_expr_inv_subst_l _ _ e hi,?_⟩
  intro v t₁ ei₁ h₁ ς₁ b₁ ht₁
  haveI : ITreeModEq t₁ _ := ⟨ht₁⟩
  simp only [expr_fill_cons,expr_fill_item]
  tstep_s
  intro he ςe hf hg
  tstep_i; intro_itree
  tstep_i
  refine ⟨he,?_⟩
  intro_itree
  tstep_i; intro_itree
  tstep_i
  refine ⟨ςe,?_⟩
  intro_itree
  tstep_i
  refine ⟨hf,?_⟩
  intro_itree
  tstep_i
  refine ⟨hg,?_⟩
  intro_itree
  iterate 3 (tstep_i; intro_itree)
  tstep_i
  intro _ hret
  apply hr v
  simpa only [interp_ret, ITree.bind_ret_l] using hret

private theorem waiting_i (loop : rec_i_loop fns n) (b : Bool) :
    rec_i_case fns n (Waiting b) := by
  intro K k t ei h ς ht _ hr
  simp only [rec_expr_itree,get_rec_fns,get_rec_heap,get_rec_label_state,set_rec_heap,set_rec_label_state] at ht
  haveI : ITreeModEq t _ := ⟨ht⟩
  tstep_i
  intro c
  unfold itree_mod_rel
  dsimp only
  intro t₁ ht₁
  cases c with
  | true =>
    simp only [ite_true] at ht₁
    haveI : ITreeModEq t₁ _ := ⟨ht₁⟩
    tstep_i; intro_itree
    tstep_i
    intro f
    intro_itree
    tstep_i
    intro vs
    intro_itree
    tstep_i
    intro h'
    intro_itree
    tstep_i
    intro ς'
    intro_itree
    tstep_i
    intro fn hf
    intro_itree
    iterate 4 (tstep_i; intro_itree)
    tstep_i; intro_itree
    tstep_s
    refine Or.inl ⟨f,fn,vs,h',ς',hf,rfl,?_⟩
    tstep_i; intro_itree
    tstep_i; intro_itree
    apply loop n _ _ (o_le.refl _)
    refine ⟨ReturnExtCtx b :: K,_,_,itree_mod_eq_proof,inferInstance,rfl,rfl,rfl,rfl,?_,?_⟩
    · simp only [rec_itree_expr_inv,inv_allArgs,rec_itree_expr_inv_forallb,Bool.and_self]
    intro v t₂ ei₂ h₂ ς₂ b₂ ht₂
    haveI : ITreeModEq t₂ _ := ⟨ht₂⟩
    tstep_i; intro_itree
    tstep_i; intro_itree
    tstep_i; intro_itree
    simp only [expr_fill_cons,expr_fill_item]
    tstep_s
    refine ⟨rfl,?_⟩
    tstep_i; intro_itree
    tstep_i; intro_itree
    apply loop n _ _ (o_le.refl _)
    exact ⟨K,Waiting b,k,itree_mod_eq_proof,inferInstance,rfl,rfl,rfl,rfl,rfl,hr⟩
  | false =>
    simp only [Bool.false_eq_true,ite_false] at ht₁
    haveI : ITreeModEq t₁ _ := ⟨ht₁⟩
    tstep_i
    intro hb
    intro_itree
    tstep_i
    intro v
    intro_itree
    tstep_i
    intro h'
    intro_itree
    tstep_i
    intro ς'
    intro_itree
    iterate 4 (tstep_i; intro_itree)
    tstep_i
    intro _ hret
    tstep_s
    refine Or.inr ⟨v,h',ς',hb,rfl,?_⟩
    apply hr v
    simpa only [interp_ret, ITree.bind_ret_l] using hret

@[rocq_alias dimsum.core.itree.rec.rec_itree_refines_rec]
theorem rec_itree_refines_rec (fns : Fns) :
    trefines (itree_mod rec_itree (rec_init fns)) (rec_mod.{1} fns) := by
  apply tsim_implies_trefines
  intro n₀
  refine tsim_remember (mi := RT) (ms := rec_trans) (rec_i_inv fns) _ _ _ _ ?_ ?_ ?_
  · refine ⟨[],Waiting false,fun _ => NB,Std.Refl.refl _,inferInstance,rfl,rfl,rfl,rfl,rfl,?_⟩
    intro v t ei h ς b ht
    haveI : ITreeModEq t _ := ⟨ht⟩
    tstep_i
  · rintro n m ⟨t,⟨_,_,_,_⟩⟩ ⟨_,_,_,_⟩ hm ⟨K,e,k,ht,hf,hh,hl,hfi,hfs,hi,hr⟩
    refine ⟨K,e,k,ht,hf,hh,hl,hfi,hfs,hi,?_⟩
    intro v t' ei h' ς' b ht'
    exact tsim_mono _ _ _ m n _ (hr v t' ei h' ς' b ht') hm
  rintro n _ loop ⟨t,⟨ei,h,ς,fnsi⟩⟩ ⟨es,hs,ςs,fnss⟩ ⟨K,e,k,ht,⟨hf⟩,hh,hl,hfi,hfs,hi,hr⟩
  subst es hs ςs fnsi fnss
  haveI : ITreeModEq t _ := ⟨ht⟩
  tstep_i; intro_itree
  have step : rec_i_case fns n e := by
    cases e with
    | Var x =>
      intro K k t ei h ς _ _ _
      tstep_s
    | Val v =>
      intro K k t ei h ς ht _ hr
      simp only [rec_expr_itree] at ht
      simp only [interp_ret, ITree.bind_ret_l] at ht
      exact hr v _ _ _ _ _ ht
    | BinOp e₁ op e₂ => exact binop_i loop e₁ op e₂
    | Load e₁ => exact load_i loop e₁
    | Store e₁ e₂ => exact store_i loop e₁ e₂
    | If e₁ e₂ e₃ => exact if_i loop e₁ e₂ e₃
    | LetE x e₁ e₂ => exact let_i loop x e₁ e₂
    | Call e₁ args => exact call_i loop e₁ args
    | AllocA xs e₁ => exact alloc_i loop xs e₁
    | FreeA _ _ | ReturnExt _ _ =>
      intro K k t ei h ς _ hi
      contradiction
    | Waiting b => exact waiting_i loop b
  exact step K k _ ei h ς itree_mod_eq_proof hi hr

@[rocq_alias dimsum.core.itree.rec.rec_refines_rec_itree_call]
theorem rec_refines_rec_itree_call (t : Small) (e : RecExpr) (h : HeapState)
    (ς : label_state) (fns : Fns) (k : List RecVal → Tree) (K : List ExprEctx) (vf : RecVal)
    (args : List RecExpr) (b : Bool) (n : Ordinal.{1})
    (ht : t ⊒ ↓ᵢ(ITree.bind (interp (recursive' rec_expr_itree) (ITree.flat_map call args)) k))
    (ha : ∀ t' e' h' ς' K' a (k : RecVal → Tree), a ∈ args →
      t' ⊒ ↓ᵢ(Tau (ITree.bind (rec' rec_expr_itree a) k)) →
      (∀ t'' e'' h'' ς'' v, t'' ⊒ ↓ᵢ(k v) →
        Rec (expr_fill K' (Val v)) h'' ς'' fns ⪯{rec_trans,RT,n,b}
          (t'',Rec e'' h'' ς'' fns)) →
      Rec (expr_fill K' a) h' ς' fns ⪯{rec_trans,RT,n,b}
          (t',Rec e' h' ς' fns))
    (hr : ∀ t' e' h' ς' vs, t' ⊒ ↓ᵢ(k vs) →
      Rec (expr_fill K (RecExpr.Call (Val vf) (vs.map Val))) h' ς' fns ⪯{rec_trans,RT,n,b}
          (t',Rec e' h' ς' fns)) :
    Rec (expr_fill K (RecExpr.Call (Val vf) args)) h ς fns ⪯{rec_trans,RT,n,b}
          (t,Rec e h ς fns) := by
  let vs : List RecVal := []
  change t ⊒ ↓ᵢ(ITree.bind (interp (recursive' rec_expr_itree)
    (ITree.flat_map call args)) (fun xs => k (vs ++ xs))) at ht
  change Rec (expr_fill K (RecExpr.Call (Val vf) (vs.map Val ++ args))) h ς fns ⪯{rec_trans,RT,n,b}
          (t,Rec e h ς fns)
  clear_value vs
  induction args generalizing vs h ς e t with
  | nil =>
    rw [ITree.flat_map] at ht
    simp only [interp_ret, ITree.bind_ret_l] at ht
    simp only [List.append_nil] at ht ⊢
    exact hr _ _ _ _ vs ht
  | cons arg args ih =>
    rw [ITree.flat_map] at ht
    haveI : ITreeModEq t _ := ⟨ht⟩
    tstep_s
    intro u hu
    replace hu := tac_itree_step hu
    have hfill : RecExpr.Call (Val vf) (vs.map Val ++ arg :: args) =
        expr_fill [CallCtx vf vs args] arg := rfl
    rw [hfill,← expr_fill_app]
    refine ha _ e h ς ([CallCtx vf vs args] ++ K) arg _ List.mem_cons_self hu ?_
    intro t'' e' h' ς' v hv
    simp only [interp_bind,ITree.bind_bind,interp_ret,ITree.bind_ret_l] at hv
    have ha' := fun t e h ς K' a k (harg : a ∈ args) =>
      ha t e h ς K' a k (List.mem_cons_of_mem arg harg)
    specialize ih t'' e' h' ς' ha' (vs ++ [v])
    simp only [List.map_append,List.map_cons,List.map_nil,List.append_assoc,
      List.cons_append,List.nil_append] at ih
    exact ih hv

private def rec_s_ret (fns : Fns) (n : Ordinal.{1}) (K : List ExprEctx)
    (k : RecVal → Tree) : Prop :=
  ∀ v t' es h' ς' b, t' ⊒ ↓ᵢ(k v) →
    Rec (expr_fill K (Val v)) h' ς' fns ⪯{rec_trans,RT,n,b} (t',Rec es h' ς' fns)

private def rec_s_inv (fns : Fns) (n : Ordinal.{1}) (x : RecState.{1})
    (y : ITreeState rec_event RS) : Prop :=
  let ⟨ei,hi,ςi,fnsi⟩ := x
  let (t,Rec _ hs ςs fnss) := y
  ∃ K e, ∃ k : RecVal → Tree,
    t ⊒ ↓ᵢ(ITree.bind (rec' rec_expr_itree e) k) ∧
    RecExprFill ei K e ∧ hi = hs ∧ ςi = ςs ∧ fnsi = fns ∧ fnss = fns ∧
    rec_itree_expr_inv e ∧ rec_s_ret fns n K k

private def rec_s_loop (fns : Fns) (n : Ordinal.{1}) : Prop :=
  ∀ m x y, m ⊆ n → rec_s_inv fns m x y → x ⪯{rec_trans,RT,m,true} y

-- Keep the smaller expressions at the same ordinal (393).
private def rec_s_case (fns : Fns) (n : Ordinal.{1}) (e : RecExpr) : Prop :=
  ∀ (K : List ExprEctx) (k : RecVal → Tree) t ei es h ς,
    t ⊒ ↓ᵢ(ITree.bind (rec' rec_expr_itree e) k) →
    ∀ [RecExprFill ei K e], rec_itree_expr_inv e → rec_s_ret fns n K k →
    Rec ei h ς fns ⪯{rec_trans,RT,n,false} (t,Rec es h ς fns)

private def rec_s_ind (fns : Fns) (n : Ordinal.{1}) (e : RecExpr) : Prop :=
  ∀ e', rec_expr_depth e' < rec_expr_depth e → rec_s_case fns n e'

private theorem binop_s (e₁ : RecExpr) (op : RecBinOp) (e₂ : RecExpr)
    (ih : rec_s_ind fns n (BinOp e₁ op e₂)) : rec_s_case fns n (BinOp e₁ op e₂) := by
  rintro K k t ei es h ς ht ⟨rfl⟩ hi hr
  simp only [rec_itree_expr_inv,Bool.and_eq_true] at hi
  haveI : ITreeModEq t _ := ⟨ht⟩
  tstep_s
  intro u hu
  simp only [rec_expr_itree] at hu
  haveI : ITreeModEq u _ := ⟨hu⟩
  tstep_s; intro_itree
  tstep_s; intro_itree
  refine ih e₁ (by rw [rec_expr_depth]; omega) (BinOpLCtx op e₂ :: K) _ _ _ es h ς
    itree_mod_eq_proof hi.1 ?_
  intro v₁ t₁ es₁ h₁ ς₁ b₁ ht₁
  haveI : ITreeModEq t₁ _ := ⟨ht₁⟩
  tstep_s; intro_itree
  tstep_s; intro_itree
  apply tsim_mono_b_false
  simp only [expr_fill_cons,expr_fill_item]
  refine ih e₂ (by rw [rec_expr_depth]; omega) (BinOpRCtx v₁ op :: K) _ _ _ es₁ h₁ ς₁
    itree_mod_eq_proof hi.2 ?_
  intro v₂ t₂ es₂ h₂ ς₂ b₂ ht₂
  haveI : ITreeModEq t₂ _ := ⟨ht₂⟩
  tstep_s
  intro v hv
  intro _ hret
  simp only [expr_fill_cons,expr_fill_item]
  tstep_i
  refine ⟨v,hv,?_⟩
  apply hr v
  simpa only [interp_ret, ITree.bind_ret_l] using hret

private theorem load_s (e₁ : RecExpr) (ih : rec_s_ind fns n (Load e₁)) :
    rec_s_case fns n (Load e₁) := by
  rintro K k t ei es h ς ht ⟨rfl⟩ hi hr
  simp only [rec_itree_expr_inv] at hi
  haveI : ITreeModEq t _ := ⟨ht⟩
  tstep_s
  intro u hu
  simp only [rec_expr_itree,get_rec_heap] at hu
  haveI : ITreeModEq u _ := ⟨hu⟩
  tstep_s; intro_itree
  tstep_s; intro_itree
  refine ih e₁ (by rw [rec_expr_depth]; omega) (LoadCtx :: K) _ _ _ es h ς
    itree_mod_eq_proof hi ?_
  intro v₁ t₁ es₁ h₁ ς₁ b₁ ht₁
  haveI : ITreeModEq t₁ _ := ⟨ht₁⟩
  tstep_s
  intro l hl
  intro_itree
  tstep_s; intro_itree
  tstep_s
  intro v hv
  intro _ hret
  cases v₁ <;> simp only [val_to_loc,reduceCtorEq,Option.some.injEq] at hl
  subst l
  simp only [expr_fill_cons,expr_fill_item]
  tstep_i
  refine ⟨v,hv,?_⟩
  apply hr v
  simpa only [interp_ret, ITree.bind_ret_l] using hret

private theorem store_s (e₁ e₂ : RecExpr)
    (ih : rec_s_ind fns n (Store e₁ e₂)) : rec_s_case fns n (Store e₁ e₂) := by
  rintro K k t ei es h ς ht ⟨rfl⟩ hi hr
  simp only [rec_itree_expr_inv,Bool.and_eq_true] at hi
  haveI : ITreeModEq t _ := ⟨ht⟩
  tstep_s
  intro u hu
  simp only [rec_expr_itree,get_rec_heap,set_rec_heap] at hu
  haveI : ITreeModEq u _ := ⟨hu⟩
  tstep_s; intro_itree
  tstep_s; intro_itree
  refine ih e₁ (by rw [rec_expr_depth]; omega) (StoreLCtx e₂ :: K) _ _ _ es h ς
    itree_mod_eq_proof hi.1 ?_
  intro v₁ t₁ es₁ h₁ ς₁ b₁ ht₁
  haveI : ITreeModEq t₁ _ := ⟨ht₁⟩
  tstep_s; intro_itree
  tstep_s; intro_itree
  apply tsim_mono_b_false
  simp only [expr_fill_cons,expr_fill_item]
  refine ih e₂ (by rw [rec_expr_depth]; omega) (StoreRCtx v₁ :: K) _ _ _ es₁ h₁ ς₁
    itree_mod_eq_proof hi.2 ?_
  intro v₂ t₂ es₂ h₂ ς₂ b₂ ht₂
  haveI : ITreeModEq t₂ _ := ⟨ht₂⟩
  tstep_s
  intro l hl
  intro_itree
  tstep_s; intro_itree
  tstep_s
  intro halive
  intro_itree
  tstep_s; intro_itree
  tstep_s
  intro _ hret
  cases v₁ <;> simp only [val_to_loc,reduceCtorEq,Option.some.injEq] at hl
  subst l
  simp only [expr_fill_cons,expr_fill_item]
  tstep_i
  refine ⟨halive,?_⟩
  apply hr v₂
  simpa only [interp_ret, ITree.bind_ret_l] using hret

private theorem if_s (e₁ e₂ e₃ : RecExpr) (ih : rec_s_ind fns n (If e₁ e₂ e₃)) :
    rec_s_case fns n (If e₁ e₂ e₃) := by
  rintro K k t ei es h ς ht ⟨rfl⟩ hi hr
  simp only [rec_itree_expr_inv,Bool.and_eq_true] at hi
  haveI : ITreeModEq t _ := ⟨ht⟩
  tstep_s
  intro u hu
  simp only [rec_expr_itree] at hu
  haveI : ITreeModEq u _ := ⟨hu⟩
  tstep_s; intro_itree
  tstep_s; intro_itree
  refine ih e₁ (by rw [rec_expr_depth]; omega) (IfCtx e₂ e₃ :: K) _ _ _ es h ς
    itree_mod_eq_proof hi.1.1 ?_
  intro v₁ t₁ es₁ h₁ ς₁ b₁ ht₁
  haveI : ITreeModEq t₁ _ := ⟨ht₁⟩
  tstep_s
  intro b hb
  unfold itree_mod_rel
  dsimp only
  intro t₂ ht₂
  cases v₁ <;> simp only [val_to_bool,reduceCtorEq,Option.some.injEq] at hb
  subst b
  rename_i c
  cases c <;> simp only [Bool.false_eq_true,ite_false,ite_true] at ht₂
  all_goals
    haveI : ITreeModEq t₂ _ := ⟨ht₂⟩
    tstep_s; intro_itree
    tstep_s; intro_itree
    simp only [expr_fill_cons,expr_fill_item]
    tstep_i
    simp only [Bool.false_eq_true,ite_false,ite_true]
    apply tsim_mono_b_false
  · exact ih e₃ (by rw [rec_expr_depth]; omega) K k _ _ es₁ h₁ ς₁ itree_mod_eq_proof hi.2 hr
  · exact ih e₂ (by rw [rec_expr_depth]; omega) K k _ _ es₁ h₁ ς₁ itree_mod_eq_proof hi.1.2 hr

private theorem let_s (x : Ident) (e₁ e₂ : RecExpr) (ih : rec_s_ind fns n (LetE x e₁ e₂)) :
    rec_s_case fns n (LetE x e₁ e₂) := by
  rintro K k t ei es h ς ht ⟨rfl⟩ hi hr
  simp only [rec_itree_expr_inv,Bool.and_eq_true] at hi
  haveI : ITreeModEq t _ := ⟨ht⟩
  tstep_s
  intro u hu
  simp only [rec_expr_itree] at hu
  haveI : ITreeModEq u _ := ⟨hu⟩
  tstep_s; intro_itree
  tstep_s; intro_itree
  refine ih e₁ (by rw [rec_expr_depth]; omega) (LetECtx x e₂ :: K) _ _ _ es h ς
    itree_mod_eq_proof hi.1 ?_
  intro v₁ t₁ es₁ h₁ ς₁ b₁ ht₁
  haveI : ITreeModEq t₁ _ := ⟨ht₁⟩
  tstep_s; intro_itree
  tstep_s; intro_itree
  simp only [expr_fill_cons,expr_fill_item]
  tstep_i
  apply tsim_mono_b_false
  exact ih (Examples.subst x v₁ e₂) (by rw [rec_expr_depth_subst,rec_expr_depth]; omega)
    K k _ _ es₁ h₁ ς₁ itree_mod_eq_proof (rec_itree_expr_inv_subst x v₁ e₂ hi.2) hr

private theorem call_s (loop : rec_s_loop fns n) (e₁ : RecExpr) (args : List RecExpr)
    (ih : rec_s_ind fns n (RecExpr.Call e₁ args)) : rec_s_case fns n (RecExpr.Call e₁ args) := by
  rintro K k t ei es h ς ht ⟨rfl⟩ hi hr
  simp only [rec_itree_expr_inv,inv_allArgs,Bool.and_eq_true,List.all_eq_true] at hi
  haveI : ITreeModEq t _ := ⟨ht⟩
  tstep_s
  intro u hu
  simp only [rec_expr_itree,get_rec_fns,get_rec_label_state,set_rec_label_state,get_rec_heap] at hu
  haveI : ITreeModEq u _ := ⟨hu⟩
  tstep_s; intro_itree
  tstep_s; intro_itree
  refine ih e₁ (by rw [rec_expr_depth]; omega) (CallLCtx args :: K) _ _ _ es h ς
    itree_mod_eq_proof hi.1 ?_
  intro vf t₁ es₁ h₁ ς₁ b₁ ht₁
  dsimp only at ht₁
  rw [interp_bind, ITree.bind_bind] at ht₁
  apply tsim_mono_b_false
  refine rec_refines_rec_itree_call t₁ es₁ h₁ ς₁ fns _ K vf args false n ht₁ ?_ ?_
  · intro t' e' h' ς' K' a k' ha ht' hr'
    haveI : ITreeModEq t' _ := ⟨ht'⟩
    tstep_s; intro_itree
    have hd : rec_expr_depth a < rec_expr_depth (RecExpr.Call e₁ args) := by
      rw [rec_expr_depth,rec_expr_depth_mapArgs]
      have := max_list_elem_of_le (rec_expr_depth a) (args.map rec_expr_depth)
        (List.mem_map_of_mem ha)
      omega
    refine ih a hd K' k' _ _ e' h' ς' itree_mod_eq_proof (hi.2 a ha) ?_
    intro v t'' es' h'' ς'' b ht''
    apply tsim_mono_b_false
    exact hr' t'' es' h'' ς'' v ht''
  intro t₂ es₂ h₂ ς₂ vs ht₂
  haveI : ITreeModEq t₂ _ := ⟨ht₂⟩
  tstep_s
  intro f hv
  intro_itree
  cases vf <;> simp only [val_to_fn,reduceCtorEq,Option.some.injEq] at hv
  subst f
  rename_i f
  tstep_s
  unfold itree_mod_rel
  dsimp only
  intro t₃ ht₃
  simp only [interp_ret, ITree.bind_ret_l] at ht₃
  tstep_both
  constructor
  · intro fn ς' hf hc
    simp only [hf] at ht₃
    haveI : ITreeModEq t₃ _ := ⟨ht₃⟩
    tstep_trace; intro_itree
    tstep_trace
    refine ⟨ς',?_⟩
    intro_itree
    tstep_trace
    refine ⟨hc,?_⟩
    intro_itree
    tstep_trace; intro_itree
    tstep_trace; intro_itree
    tstep_trace
    intro hlen
    intro_itree
    refine TTraceEnd ?_ .nil
    refine ⟨hlen,?_⟩
    tstep_s; intro_itree
    tstep_s; intro_itree
    apply loop n _ _ (o_le.refl _)
    refine ⟨K,_,k,itree_mod_eq_proof,inferInstance,rfl,rfl,rfl,rfl,?_,hr⟩
    rw [rec_itree_expr_inv,subst_static]
    apply rec_itree_expr_inv_subst_l
    apply rec_itree_expr_inv_subst_l
    exact is_static_expr_rec_itree_expr_inv _ fn.fd_static
  · intro hf
    simp only [hf] at ht₃
    haveI : ITreeModEq t₃ _ := ⟨ht₃⟩
    tstep_trace; intro_itree
    tstep_trace; intro_itree
    tstep_trace
    refine ⟨tnil,.cons .nil,?_⟩
    intro_itree
    refine TTraceEnd ?_ .nil
    tstep_s; intro_itree
    tstep_s; intro_itree
    apply loop n _ _ (o_le.refl _)
    exact ⟨K,Waiting true,k,itree_mod_eq_proof,inferInstance,rfl,rfl,rfl,rfl,rfl,hr⟩

private theorem alloc_s (loop : rec_s_loop fns n) (xs : List (Ident × Int)) (e : RecExpr) :
    rec_s_case fns n (AllocA xs e) := by
  rintro K k t ei es h ς ht ⟨rfl⟩ hi hr
  simp only [rec_itree_expr_inv] at hi
  haveI : ITreeModEq t _ := ⟨ht⟩
  tstep_s
  intro u hu
  simp only [rec_expr_itree,get_rec_heap,get_rec_label_state,set_rec_heap,set_rec_label_state] at hu
  haveI : ITreeModEq u _ := ⟨hu⟩
  tstep_s
  intro hp
  intro_itree
  tstep_i
  intro ls ιs h' ς' ha hl
  refine ⟨hp,?_⟩
  tstep_s; intro_itree
  tstep_s; intro_itree
  tstep_s
  refine ⟨ls,?_⟩
  intro_itree
  tstep_s
  refine ⟨ιs,?_⟩
  intro_itree
  tstep_s
  refine ⟨h',?_⟩
  intro_itree
  tstep_s
  refine ⟨ς',?_⟩
  intro_itree
  tstep_s
  refine ⟨ha,?_⟩
  intro_itree
  tstep_s
  refine ⟨hl,?_⟩
  intro_itree
  iterate 4 (tstep_s; intro_itree)
  iterate 2 (tstep_s; intro_itree)
  apply loop n _ _ (o_le.refl _)
  refine ⟨FreeACtx (ls.zip (xs.map Prod.snd)) :: K,_,_,itree_mod_eq_proof,
    inferInstance,rfl,rfl,rfl,rfl,rec_itree_expr_inv_subst_l _ _ e hi,?_⟩
  intro v t₁ es₁ h₁ ς₁ b₁ ht₁
  haveI : ITreeModEq t₁ _ := ⟨ht₁⟩
  tstep_s; intro_itree
  tstep_s
  intro he
  intro_itree
  tstep_s; intro_itree
  tstep_s
  intro ςe
  intro_itree
  tstep_s
  intro hf
  intro_itree
  tstep_s
  intro hg
  intro_itree
  iterate 3 (tstep_s; intro_itree)
  tstep_s
  intro _ hret
  simp only [expr_fill_cons,expr_fill_item]
  tstep_i
  refine ⟨he,ςe,hf,hg,?_⟩
  apply hr v
  simpa only [interp_ret, ITree.bind_ret_l] using hret

private theorem waiting_s (loop : rec_s_loop fns n) (b : Bool) :
    rec_s_case fns n (Waiting b) := by
  rintro K k t ei es h ς ht ⟨rfl⟩ _ hr
  tstep_i
  constructor
  · intro f fn vs h' ς' hf
    haveI : ITreeModEq t _ := ⟨ht⟩
    tstep_s
    intro u hu
    simp only [rec_expr_itree,get_rec_fns,get_rec_heap,get_rec_label_state,set_rec_heap,set_rec_label_state] at hu
    haveI : ITreeModEq u _ := ⟨hu⟩
    tstep_s
    refine ⟨true,?_⟩
    unfold itree_mod_rel
    dsimp only
    intro t₁ ht₁
    simp only [ite_true] at ht₁
    haveI : ITreeModEq t₁ _ := ⟨ht₁⟩
    tstep_s; intro_itree
    tstep_s
    refine ⟨f,?_⟩
    intro_itree
    tstep_s
    refine ⟨vs,?_⟩
    intro_itree
    tstep_s
    refine ⟨h',?_⟩
    intro_itree
    tstep_s
    refine ⟨ς',?_⟩
    intro_itree
    tstep_s
    refine ⟨fn,hf,?_⟩
    intro_itree
    iterate 4 (tstep_s; intro_itree)
    tstep_s
    refine ⟨rfl,?_⟩
    intro_itree
    tstep_s; intro_itree
    tstep_s; intro_itree
    apply loop n _ _ (o_le.refl _)
    refine ⟨ReturnExtCtx b :: K,_,_,itree_mod_eq_proof,inferInstance,rfl,rfl,rfl,rfl,?_,?_⟩
    · simp only [rec_itree_expr_inv,inv_allArgs,rec_itree_expr_inv_forallb,Bool.and_self]
    intro v t₂ es₂ h₂ ς₂ b₂ ht₂
    haveI : ITreeModEq t₂ _ := ⟨ht₂⟩
    tstep_s; intro_itree
    simp only [expr_fill_cons,expr_fill_item]
    tstep_i
    tstep_s; intro_itree
    tstep_s
    refine ⟨rfl,?_⟩
    intro_itree
    tstep_s; intro_itree
    tstep_s; intro_itree
    apply loop n _ _ (o_le.refl _)
    exact ⟨K,Waiting b,k,itree_mod_eq_proof,inferInstance,rfl,rfl,rfl,rfl,rfl,hr⟩
  · intro v h' ς' hb
    haveI : ITreeModEq t _ := ⟨ht⟩
    tstep_s
    intro u hu
    simp only [rec_expr_itree,get_rec_fns,get_rec_heap,get_rec_label_state,set_rec_heap,set_rec_label_state] at hu
    haveI : ITreeModEq u _ := ⟨hu⟩
    tstep_s
    refine ⟨false,?_⟩
    unfold itree_mod_rel
    dsimp only
    intro t₁ ht₁
    simp only [Bool.false_eq_true,ite_false] at ht₁
    haveI : ITreeModEq t₁ _ := ⟨ht₁⟩
    tstep_s
    refine ⟨hb,?_⟩
    intro_itree
    tstep_s
    refine ⟨v,?_⟩
    intro_itree
    tstep_s
    refine ⟨h',?_⟩
    intro_itree
    tstep_s
    refine ⟨ς',?_⟩
    intro_itree
    iterate 4 (tstep_s; intro_itree)
    tstep_s
    refine ⟨rfl,?_⟩
    intro _ hret
    apply hr v
    simpa only [interp_ret, ITree.bind_ret_l] using hret

@[rocq_alias dimsum.core.itree.rec.rec_refines_rec_itree]
theorem rec_refines_rec_itree (fns : Fns) :
    trefines (rec_mod.{1} fns) (itree_mod rec_itree (rec_init fns)) := by
  apply tsim_implies_trefines
  intro n₀
  refine tsim_remember (mi := rec_trans) (ms := RT) (rec_s_inv fns) _ _ _ _ ?_ ?_ ?_
  · refine ⟨[],Waiting false,fun _ => NB,Std.Refl.refl _,inferInstance,rfl,rfl,rfl,rfl,rfl,?_⟩
    intro v t es h ς b _
    simp only [expr_fill_nil]
    tstep_i
  · rintro n m ⟨_,_,_,_⟩ ⟨t,⟨_,_,_,_⟩⟩ hm ⟨K,e,k,ht,hf,hh,hl,hfi,hfs,hi,hr⟩
    refine ⟨K,e,k,ht,hf,hh,hl,hfi,hfs,hi,?_⟩
    intro v t' es h' ς' b ht'
    exact tsim_mono _ _ _ m n _ (hr v t' es h' ς' b ht') hm
  rintro n _ loop ⟨ei,h,ς,fnsi⟩ ⟨t,⟨es,hs,ςs,fnss⟩⟩ ⟨K,e,k,ht,hf,hh,hl,hfi,hfs,hi,hr⟩
  subst hs ςs fnsi fnss
  have step : ∀ e, rec_s_case fns n e := by
    apply rec_expr_depth_ind
    intro e ih
    cases e with
    | Var x =>
      rintro K k t ei es h ς ht ⟨rfl⟩ _ _
      haveI : ITreeModEq t _ := ⟨ht⟩
      tstep_s
      intro u hu
      simp only [rec_expr_itree] at hu
      haveI : ITreeModEq u _ := ⟨hu⟩
      tstep_s
    | Val v =>
      rintro K k t ei es h ς ht ⟨rfl⟩ _ hr
      haveI : ITreeModEq t _ := ⟨ht⟩
      tstep_s
      intro u hu
      simp only [rec_expr_itree] at hu
      simp only [interp_ret, ITree.bind_ret_l] at hu
      exact hr v _ _ _ _ _ hu
    | BinOp e₁ op e₂ => exact binop_s e₁ op e₂ ih
    | Load e₁ => exact load_s e₁ ih
    | Store e₁ e₂ => exact store_s e₁ e₂ ih
    | If e₁ e₂ e₃ => exact if_s e₁ e₂ e₃ ih
    | LetE x e₁ e₂ => exact let_s x e₁ e₂ ih
    | Call e₁ args => exact call_s loop e₁ args ih
    | AllocA xs e₁ => exact alloc_s loop xs e₁
    | FreeA _ _ | ReturnExt _ _ =>
      rintro K k t ei es h ς _ ⟨rfl⟩ hi
      contradiction
    | Waiting b => exact waiting_s loop b
  exact @step e K k t ei es h ς ht hf hi hr

end DimSum.ITree
