/-
DimSum, dimsum/pseudo.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import Iris.Std.Namespaces
public import DimSum.ITreeMod
public import DimSum.Iris.ITree

/-! Pseudo, event selection, component state and recursive calls. -/

@[expose] public section

namespace DimSum

noncomputable section HotpotPseudo

open Iris Iris.BI Iris.OFE Iris.ProofMode IrisAdapter ITree
open Iris.Std Iris.Std.PartialMap Iris.Std.LawfulPartialMap Iris.Std.LawfulFiniteMap
open scoped Hotpot
local stepindex Nat
universe b e u v r w

section Selectors

section Operations
variable {E : Type b → Type v} {EV : Type e} {A : Type b}

@[rocq_alias dimsum.core.pseudo.sel_check]
def sel_check [choiceE -< E] (sel : EV → A → Prop) (e : EV) : itree E A :=
  ITree.bind (angelic A) fun x =>
    ITree.bind (assume (sel e x)) fun _ => Ret x

@[rocq_alias dimsum.core.pseudo.sel_select]
def sel_select [choiceE -< E] (sel : EV → A → Prop) (e : EV) : itree E (Option A) :=
  ITree.bind (angelic (ULift.{b} Bool)) fun i =>
    if i.down then ITree.bind (sel_check sel e) fun x => Ret (some x)
    else ITree.bind (assume (∀ x, ¬ sel e x)) fun _ => Ret none

@[rocq_alias dimsum.core.pseudo.void_sel]
def void_sel : EV → void → Prop := fun _ _ => False

end Operations

section Pure

variable {GF : BundledGFunctors.{u,u,u}} {EV : Type e} {X : Type w} {A : Type b} {ts : TgtSrc}
local bi (IProp GF)

@[rocq_alias dimsum.core.pseudo.sel_checkI]
def sel_checkI (ts : TgtSrc) (sel : EV → A → Prop) (e : EV) (Φ : A → IProp GF) : IProp GF :=
  iprop(∃/∀{ts} x : A, ⌜sel e x⌝ ∗/-∗{ts} Φ x)

@[rocq_alias dimsum.core.pseudo.sel_checkI_true]
theorem sel_checkI_true (x : A) (ts : TgtSrc) (sel : X → A → Prop) (e : X) (Q : A → IProp GF)
    (hinj : Inj Eq And (sel e)) (hx : sel e x) :
    ⊢ Q x -∗ sel_checkI ts sel e Q := by
  cases ts <;> simp only [sel_checkI,ts_ex_all,ts_star_wand]
  · iintro h
    iexists x
    iframe
    ipureintro
    exact hx
  iintro h %y %hy
  have := hinj.inj x y ⟨hx,hy⟩
  subst y
  iexact h

@[rocq_alias dimsum.core.pseudo.sel_checkI_wand]
theorem sel_checkI_wand (sel : X → A → Prop) (e : X) (P Q : A → IProp GF) :
    ⊢ sel_checkI ts sel e P -∗ (∀ x, P x -∗ Q x) -∗ sel_checkI ts sel e Q := by
  cases ts <;> simp only [sel_checkI,ts_ex_all,ts_star_wand]
  · iintro ⟨%x,%hx,hp⟩ hw
    iexists x
    isplit
    · ipureintro; exact hx
    iapply hw $$ %x hp
  iintro hp hw %x %hx
  iapply hw $$ %x
  iapply hp $$ %x %hx

private theorem ts_ex_all_lift_bool (ts : TgtSrc) (P : ULift.{b} Bool → IProp GF) :
    (P ⟨true⟩ ∨/∧{ts} P ⟨false⟩) ⊢ (∃/∀{ts} x, P x) := by
  refine (ts_ex_all_bool ts (fun x => P ⟨x⟩)).mpr.trans ?_
  cases ts <;> simp only [ts_ex_all]
  · iintro ⟨%x,h⟩
    iexists ULift.up x
    iexact h
  iintro h %x
  iapply h $$ %x.down

end Pure

variable {GF : BundledGFunctors.{(max (b+1) e)+1,(max (b+1) e)+1,(max (b+1) e)+1}}
  [DimsumGS GF] {EV : Type e} {X : Type w} {A S : Type b} {E : Type b → Type v}
  [gs : ITreeGS GF EV S E] {ts : TgtSrc}
local bi (IProp GF)
local notation "Lang" => itree_mod_lang (GF := GF) (EV := EV) (S := S) (E := E)
local notation "Handle" R:max => DSHandler (GF := GF) true ts (mtrans (Lang R))
local notation "Post" R:max => itree E R → IProp GF

@[rocq_alias dimsum.core.pseudo.sim_gen_sel_check]
theorem sim_gen_sel_check (sel : X → A → Prop) (π : Handle A) (e : X) (Φ : Post A) :
    ⊢ sel_checkI ts sel e (fun x => Φ (Ret x)) -∗
      WP (sel_check sel e) @ π {{ Φ }} := by
  iintro h
  unfold sel_check
  sim_bind
  iapply sim_gen_angelic (gs := gs) ts A π
  unfold sel_checkI
  iapply ts_ex_all_wand $$ h
  iintro %x hx
  imodintro
  sim_norm
  sim_bind
  iapply sim_gen_assume (gs := gs) ts _ π
  imod hx with ⟨-,h⟩
  imodintro
  sim_norm
  iapply sim_gen_expr_stop
  iexact h

@[rocq_alias dimsum.core.pseudo.sim_gen_sel_select]
theorem sim_gen_sel_select (sel : X → A → Prop) (π : Handle (Option A)) (e : X)
    (Φ : Post (Option A)) :
    ⊢ (sel_checkI ts sel e (fun x => Φ (Ret (some x))) ∨/∧{ts}
      ⌜∀ x, ¬ sel e x⌝ ∗/-∗{ts} Φ (Ret none)) -∗
      WP (sel_select sel e) @ π {{ Φ }} := by
  iintro h
  unfold sel_select
  sim_bind
  iapply sim_gen_angelic (gs := gs) ts (ULift.{b} Bool) π
  iapply ts_ex_all_lift_bool
  iapply ts_or_and_wand $$ h
  isplit
  · iintro hs
    imodintro
    sim_norm
    simp only [↓reduceIte]
    sim_bind
    iapply sim_gen_sel_check (gs := gs) sel π e
    iapply sel_checkI_wand $$ hs
    iintro %x hx
    sim_norm
    iapply sim_gen_expr_stop
    iexact hx
  · iintro hs
    imodintro
    sim_norm
    simp only [Bool.false_eq_true,↓reduceIte]
    sim_bind
    iapply sim_gen_assume (gs := gs) ts _ π
    iapply ts_star_wand_wand $$ hs
    iintro h
    imodintro
    sim_norm
    iapply sim_gen_expr_stop
    iexact h

@[rocq_alias dimsum.core.pseudo.sim_gen_sel_select_Some]
theorem sim_gen_sel_select_Some (sel : X → A → Prop) (π : Handle (Option A)) (e : X)
    (Φ : Post (Option A)) (x : A) (hinj : Inj Eq And (sel e)) (hx : sel e x) :
    ⊢ Φ (Ret (some x)) -∗ WP (sel_select sel e) @ π {{ Φ }} := by
  iintro h
  iapply sim_gen_sel_select
  iapply ts_or_and_left
  isplit
  · iintro %ht
    subst ts
    simp only [ts_star_wand]
    iintro %hn
    exact (hn x hx).elim
  iapply sel_checkI_true x ts sel e (fun x => Φ (Ret (some x))) hinj hx $$ h

@[rocq_alias dimsum.core.pseudo.sim_gen_sel_select_None]
theorem sim_gen_sel_select_None (sel : X → A → Prop) (π : Handle (Option A)) (e : X)
    (Φ : Post (Option A)) (hn : ∀ x, ¬ sel e x) :
    ⊢ Φ (Ret none) -∗ WP (sel_select sel e) @ π {{ Φ }} := by
  iintro h
  iapply sim_gen_sel_select
  iapply ts_or_and_right
  isplit
  · iintro %ht
    subst ts
    simp only [sel_checkI,ts_ex_all,ts_star_wand]
    iintro %x %hx
    exact (hn x hx).elim
  cases ts <;> simp only [ts_star_wand]
  · iframe; ipureintro; exact hn
  iintro -
  iexact h

@[rocq_alias dimsum.core.pseudo.sim_gen_sel_select_or]
theorem sim_gen_sel_select_or (sel : X → A → Prop) (π : Handle (Option A)) (e : X)
    (Φ : Post (Option A)) (hinj : Inj Eq And (sel e)) :
    ⊢ ((∃ x, ⌜sel e x⌝ ∗ Φ (Ret (some x))) ∨ ⌜∀ x, ¬ sel e x⌝ ∗ Φ (Ret none)) -∗
      WP (sel_select sel e) @ π {{ Φ }} := by
  iintro (⟨%x,%hx,h⟩|⟨%hn,h⟩)
  · iapply sim_gen_sel_select_Some sel π e Φ x hinj hx $$ h
  iapply sim_gen_sel_select_None sel π e Φ hn $$ h

end Selectors

@[rocq_alias dimsum.core.pseudo.inState]
structure InState (T : Type u) (S : Type b) where
  ins_get : S → T
  ins_modify : (T → T) → S → S
  ins_get_modify (f : T → T) (s : S) : ins_get (ins_modify f s) = f (ins_get s)

attribute [rocq_alias dimsum.core.pseudo.Build_inState] InState.mk
attribute [rocq_alias dimsum.core.pseudo.ins_get] InState.ins_get
attribute [rocq_alias dimsum.core.pseudo.ins_modify] InState.ins_modify
attribute [rocq_alias dimsum.core.pseudo.ins_get_modify] InState.ins_get_modify
export InState (ins_get ins_modify ins_get_modify)

section StateOps
variable {T : Type u} {S : Type b} {E : Type b → Type v}

@[rocq_alias dimsum.core.pseudo.inState_id]
def inState_id : InState S S := ⟨id,id,fun _ _ => rfl⟩

@[rocq_alias dimsum.core.pseudo.inState_prod_id_l]
def inState_prod_id_l {S₁ : Type u} {S₂ : Type v} : InState S₁ (S₁ × S₂) :=
  ⟨Prod.fst,fun f s => (f s.1,s.2),fun _ _ => rfl⟩

@[rocq_alias dimsum.core.pseudo.inState_prod_id_r]
def inState_prod_id_r {S₁ : Type u} {S₂ : Type v} : InState S₂ (S₁ × S₂) :=
  ⟨Prod.snd,fun f s => (s.1,f s.2),fun _ _ => rfl⟩

@[rocq_alias dimsum.core.pseudo.getInS]
def getInS [stateE S -< E] (I : InState T S) : itree E T :=
  ITree.bind get_state fun s => Ret (ins_get I s)

@[rocq_alias dimsum.core.pseudo.setInS]
def setInS [stateE S -< E] (I : InState T S) (t : T) : itree E PUnit.{b+1} :=
  modify_state (fun s => ins_modify I (fun _ => t) s)

end StateOps

@[rocq_alias dimsum.core.pseudo.inStateGlobalEntry]
structure InStateGlobalEntry (GF : BundledGFunctors.{w,w,w}) (S : Type b) where
  ins_entry_T : Type u
  ins_entry_ins : InState ins_entry_T S
  ins_entry_inv : ins_entry_T → IProp GF

attribute [rocq_alias dimsum.core.pseudo.InStateGlobalEntry] InStateGlobalEntry.mk
attribute [rocq_alias dimsum.core.pseudo.ins_entry_T] InStateGlobalEntry.ins_entry_T
attribute [rocq_alias dimsum.core.pseudo.ins_entry_ins] InStateGlobalEntry.ins_entry_ins
attribute [rocq_alias dimsum.core.pseudo.ins_entry_inv] InStateGlobalEntry.ins_entry_inv
export InStateGlobalEntry (ins_entry_T ins_entry_ins ins_entry_inv)

@[rocq_alias dimsum.core.pseudo.inStateGlobalPreG]
class InStateGlobalPreG (GF : BundledGFunctors.{w,w,w}) (S : Type b) where
  ins_global_invs : GMap Namespace (InStateGlobalEntry.{b,u,w} GF S)
  ins_global_disj (n₁ n₂ : Namespace) (e₁ e₂ : InStateGlobalEntry.{b,u,w} GF S) :
    n₁ ≠ n₂ → ins_global_invs !! n₁ = some e₁ → ins_global_invs !! n₂ = some e₂ →
    ∀ (f : e₁.ins_entry_T → e₁.ins_entry_T) (s : S),
      ins_get e₂.ins_entry_ins (ins_modify e₁.ins_entry_ins f s) = ins_get e₂.ins_entry_ins s

attribute [rocq_alias dimsum.core.pseudo.Build_inStateGlobalPreG] InStateGlobalPreG.mk
attribute [rocq_alias dimsum.core.pseudo.ins_global_invs] InStateGlobalPreG.ins_global_invs
attribute [rocq_alias dimsum.core.pseudo.ins_global_disj] InStateGlobalPreG.ins_global_disj
export InStateGlobalPreG (ins_global_invs ins_global_disj)

@[instance_reducible, rocq_alias dimsum.core.pseudo.InStateGlobalPreG1]
def InStateGlobalPreG1 (GF : BundledGFunctors.{w,w,w}) (S : Type b) (n : Namespace)
    (INV : S → IProp GF) : InStateGlobalPreG.{b,b,w} GF S where
  ins_global_invs := <[n := ⟨S,inState_id,INV⟩]> ∅
  ins_global_disj n₁ n₂ e₁ e₂ hn h₁ h₂ := by
    have he : ∀ (k : Namespace) (e : InStateGlobalEntry.{b,b,w} GF S),
        (<[n := ⟨S,inState_id,INV⟩]> (∅ : GMap Namespace (InStateGlobalEntry.{b,b,w} GF S))) !! k =
          some e → n = k := by
      intro k e hk
      apply Classical.byContradiction
      intro h
      rw [get?_insert_ne h,get?_empty] at hk
      contradiction
    exact (hn ((he _ _ h₁).symm.trans (he _ _ h₂))).elim

@[rocq_alias dimsum.core.pseudo.inStateGlobalG]
class InStateGlobalG (GF : BundledGFunctors.{w,w,w}) (S : Type b) where
  ins_global_pre : InStateGlobalPreG.{b,u,w} GF S
  ins_global_names : GMap Namespace GName
  ins_global_dom : (FiniteMap.dom_set ins_global_names : GSet Namespace) =
    FiniteMap.dom_set ins_global_pre.ins_global_invs

attribute [rocq_alias dimsum.core.pseudo.InStateGlobalG] InStateGlobalG.mk
attribute [instance_reducible, instance, rocq_alias dimsum.core.pseudo.ins_global_pre] InStateGlobalG.ins_global_pre
attribute [rocq_alias dimsum.core.pseudo.ins_global_names] InStateGlobalG.ins_global_names
attribute [rocq_alias dimsum.core.pseudo.ins_global_dom] InStateGlobalG.ins_global_dom
export InStateGlobalG (ins_global_pre ins_global_names ins_global_dom)

@[rocq_alias dimsum.core.pseudo.inStateG]
class InStateG (GF : BundledGFunctors.{w,w,w}) {S : Type b} {T : Type u}
    [p : InStateGlobalPreG.{b,u,w} GF S]
    (I : InState T S) (n : semiOutParam Namespace) (INV : semiOutParam (T → IProp GF)) : Prop where
  insg_in : p.ins_global_invs !! n = some ⟨T,I,INV⟩

attribute [rocq_alias dimsum.core.pseudo.Build_inStateG] InStateG.mk
attribute [rocq_alias dimsum.core.pseudo.insg_in] InStateG.insg_in
export InStateG (insg_in)

section Inference

variable {GF : BundledGFunctors.{w,w,w}} {S : Type b} {T : Type u}
  [p : InStateGlobalPreG.{b,u,w} GF S] {I : InState T S}

/-- When an entry is only partially specified, use its known field as a key.
Keep both fields as search inputs on `InStateG` itself. -/
class InStateG.Match {K : Type _} (key : Namespace → (T → IProp GF) → K) (k : K)
    (I : InState T S) (n : outParam Namespace) (INV : outParam (T → IProp GF)) : Prop where
  entry : InStateG GF (p := p) I n INV

variable {n : Namespace} {INV : T → IProp GF}

instance {K : Type _} {key : Namespace → (T → IProp GF) → K} [h : InStateG GF I n INV] :
    InStateG.Match key (key n INV) I n INV := ⟨h⟩

@[default_instance]
theorem InStateG.byName [h : InStateG.Match (fun a _ => a) n I n INV] :
    InStateG GF I n INV := h.entry

@[default_instance]
theorem InStateG.byInvariant [h : InStateG.Match (fun _ f => f) INV I n INV] :
    InStateG GF I n INV := h.entry

@[default_instance low]
theorem InStateG.byComponent [h : InStateG.Match (fun _ _ => ()) () I n INV] :
    InStateG GF I n INV := h.entry

end Inference

/-- Universe inclusion for state components. The two projections are inverse. -/
class InStateLift.{i,j} where
  carrier : Type i → Type j
  up {X : Type i} : X → carrier X
  down {X : Type i} : carrier X → X
  up_down {X : Type i} (x : carrier X) : up (down x) = x
  down_up {X : Type i} (x : X) : down (up x) = x

@[instance_reducible]
def inStateLift : InStateLift.{u,max u r} :=
  ⟨ULift.{r},ULift.up,ULift.down,fun _ => rfl,fun _ => rfl⟩

instance inStateLift_base : InStateLift.{0,r} := inStateLift.{0,r}
instance (priority := 1050) inStateLift_refl : InStateLift.{u,u} := inStateLift.{u,u}
instance (priority := 1050) inStateLift_succ : InStateLift.{u,u+1} := inStateLift.{u,u+1}

section Tokens

open scoped Classical
variable {GF : BundledGFunctors.{r+1,r+1,r+1}} [lift : InStateLift.{u,r}] [MStateG GF]
  {S : Type b} {T : Type u} [ig : InStateGlobalG.{b,u,_} GF S]
local bi (IProp GF)

@[rocq_alias dimsum.core.pseudo.ins_token_raw]
def ins_token_raw (n : Namespace) (t : T) : IProp GF :=
  iprop(∃ γ : GName, ⌜ig.ins_global_names !! n = some γ⌝ ∗
    MName.mk γ ⤳ (lift.up t))

@[rocq_alias dimsum.core.pseudo.ins_token]
def ins_token (I : InState T S) {n : Namespace} {INV : T → IProp GF}
    [InStateG GF I n INV] (t : T) : IProp GF :=
  ins_token_raw.{b,u,r} (S := S) n t

@[rocq_alias dimsum.core.pseudo.ins_inv]
def ins_inv (I : InState T S) {n : Namespace} {INV : T → IProp GF}
    [InStateG GF I n INV] : IProp GF :=
  iprop(∃ t, ins_token.{b,u,r} (n := n) (INV := INV) I t ∗ INV t)

@[rocq_alias dimsum.core.pseudo.ins_inv_t]
def ins_inv_t (I : InState T S) {n : Namespace} {INV : T → IProp GF}
    [InStateG GF I n INV] (t : T) : IProp GF :=
  iprop(ins_token.{b,u,r} (n := n) (INV := INV) I t ∗ INV t)

@[rocq_alias dimsum.core.pseudo.ins_col]
def ins_col (N : CoPset) : IProp GF :=
  iprop([∗map] n ↦ e ∈ PartialMap.filter (fun n _ => decide (Pos.Countable.encode n ∈ N))
    ig.ins_global_pre.ins_global_invs,
    ∃ t, ins_token_raw.{b,u,r} (S := S) n t ∗ e.ins_entry_inv t)

@[rocq_alias dimsum.core.pseudo.ins_state_interp]
def ins_state_interp (s : S) : IProp GF :=
  iprop([∗map] n ↦ e ∈ ig.ins_global_pre.ins_global_invs,
    ins_token_raw.{b,u,r} (S := S) n (ins_get e.ins_entry_ins s))

@[rocq_alias dimsum.core.pseudo.HasInsStateInterp]
class HasInsStateInterp {GF : BundledGFunctors.{r+1,r+1,r+1}} [lift : InStateLift.{u,r}]
    {EV : Type e} {S : Type b} {E : Type b → Type v} [gs : ITreeGS GF EV S E]
    [MStateG GF] [ig : InStateGlobalG.{b,u,_} GF S] : Prop where
  has_ins_state_interp : gs.itree_state_interp = ins_state_interp.{b,u,r} (GF := GF) (S := S)

attribute [rocq_alias dimsum.core.pseudo.Build_HasInsStateInterp] HasInsStateInterp.mk
attribute [rocq_alias dimsum.core.pseudo.has_ins_state_interp] HasInsStateInterp.has_ins_state_interp
export HasInsStateInterp (has_ins_state_interp)

open Iris.BI.BigSepM

omit ig in
@[rocq_alias dimsum.core.pseudo.ins_names_alloc]
theorem ins_names_alloc (m : GMap Namespace (InStateGlobalEntry.{b,u,_} GF S)) (s : S) :
    ⊢ |==> ∃ names : GMap Namespace GName,
      ⌜(FiniteMap.dom_set names : GSet Namespace) = FiniteMap.dom_set m⌝ ∗
      [∗map] n ↦ e ∈ m, ∃ γ : GName, ⌜names !! n = some γ⌝ ∗
        MName.mk γ ⤳ (lift.up (ins_get e.ins_entry_ins s)) ∗
        MName.mk γ ⤳ (lift.up (ins_get e.ins_entry_ins s)) := by
  induction m using LawfulFiniteMap.induction_on with
  | hemp =>
    imodintro
    iexists (∅ : GMap Namespace GName)
    rw [bigSepM_empty.to_eq,dom_empty_L,dom_empty_L]
    isplit
    · ipureintro; rfl
    itrivial
  | hins n e m hn ih =>
    imod ih with ⟨%names,%hd,h⟩
    letI : Inhabited (lift.carrier e.ins_entry_T) := ⟨lift.up (ins_get e.ins_entry_ins s)⟩
    imod mstate_var_alloc (lift.carrier e.ins_entry_T) with ⟨%γ,hv⟩
    imod mstate_var_split γ (lift.up (ins_get e.ins_entry_ins s)) $$ hv with ⟨h₁,h₂⟩
    imodintro
    iexists (<[n := γ.mname_gname]> names)
    isplit
    · ipureintro; rw [dom_insert_L,dom_insert_L,hd]
    rw [(bigSepM_insert hn).to_eq]
    isplitl [h₁ h₂]
    · iexists γ.mname_gname
      iframe
      ipureintro
      exact get?_insert_eq rfl
    iapply bigSepM_impl $$ h
    iintro !> %k %x %hx ⟨%γ',%hγ',h₁,h₂⟩
    iexists γ'
    iframe
    ipureintro
    have hne : n ≠ k := by
      rintro rfl
      rw [hn] at hx
      contradiction
    rwa [get?_insert_ne hne]

end Tokens

section Inclusion
open Iris.BI.BigSepM Iris.Std.LawfulSet
open scoped Classical
variable {GF : BundledGFunctors.{r+1,r+1,r+1}} [lift : InStateLift.{u,r}] [DimsumGS GF]
  {S : Type b} [ig : InStateGlobalG.{b,u,_} GF S] {T : Type u}
  (I : InState T S) (n : Namespace) (INV : T → IProp GF)
  [hi : InStateG GF I n INV]
local bi (IProp GF)

@[rocq_alias dimsum.core.pseudo.ins_col_open]
theorem ins_col_open (N : CoPset) (hN : Pos.Countable.encode n ∈ N) :
    ⊢ ins_col.{b,u,r} (S := S) (GF := GF) N -∗
      ∃ t, ins_token.{b,u,r} (n := n) (INV := INV) I t ∗ INV t ∗
        ins_col.{b,u,r} (S := S) (N \ {Pos.Countable.encode n}) := by
  let m := ig.ins_global_pre.ins_global_invs
  let f (N : CoPset) (k : Namespace) (_ : InStateGlobalEntry.{b,u,_} GF S) :=
    decide (Pos.Countable.encode k ∈ N)
  have hn : PartialMap.filter (f N) m !! n = some ⟨T,I,INV⟩ := by
    rw [get?_filter,show m !! n = some _ from hi.insg_in]
    simp [f,hN]
  unfold ins_col ins_token
  iintro h
  icases (bigSepM_delete hn).mp $$ h with ⟨⟨%t,ht,hv⟩,hr⟩
  iexists t
  iframe ht hv
  iapply big_sepM_impl_strong' $$ hr
  iintro !> %k %e h %hk
  rw [get?_filter] at hk
  cases he : ig.ins_global_pre.ins_global_invs !! k with
  | none => rw [he] at hk; contradiction
  | some y =>
    rw [he] at hk
    simp only [Option.bind_some,decide_eq_true_eq,mem_diff,mem_singleton] at hk
    split at hk
    · rename_i hx
      cases hk
      have hne : n ≠ k := fun h => hx.2 (congrArg Pos.Countable.encode h.symm)
      simp only [get?_delete_ne hne,get?_filter,m,he,Option.bind_some,f,decide_eq_true_eq,hx.1,↓reduceIte,Option.elim]
      iexact h
    contradiction

@[rocq_alias dimsum.core.pseudo.ins_col_close]
theorem ins_col_close (N : CoPset) (t : T) :
    ⊢ ins_col.{b,u,r} (S := S) (GF := GF) N -∗
      ins_token.{b,u,r} (n := n) (INV := INV) I t -∗ INV t -∗
      ins_col.{b,u,r} (S := S) (N ∪ {Pos.Countable.encode n}) := by
  unfold ins_col ins_token
  rw [bigSepM_filter,bigSepM_filter]
  iintro h ht hv
  icases (bigSepM_delete hi.insg_in).mp $$ h with ⟨-,hr⟩
  iapply (bigSepM_delete hi.insg_in).mpr
  isplitl [ht hv]
  · iintro -
    iexists t
    iframe
  iapply bigSepM_impl $$ hr
  iintro !> %k %e %hk h %hx
  have hne := (get?_delete_some_iff.mp hk).1
  iapply h
  ipureintro
  simp only [decide_eq_true_eq,mem_union,mem_singleton] at hx ⊢
  exact hx.resolve_right (fun he => hne (Pos.encode_inj he.symm))

@[rocq_alias dimsum.core.pseudo.ins_interp_get]
theorem ins_interp_get (s : S) (t : T) :
    ⊢ ins_state_interp.{b,u,r} (GF := GF) s -∗
      ins_token.{b,u,r} (n := n) (INV := INV) I t -∗ ⌜ins_get I s = t⌝ := by
  unfold ins_state_interp ins_token ins_token_raw
  iintro hs ⟨%γ,%hγ,ht⟩
  icases bigSepM_lookup hi.insg_in $$ hs with ⟨%γ',%hγ',hs⟩
  have h : γ = γ' := Option.some.inj (hγ.symm.trans hγ')
  subst γ'
  ihave %he := mstate_var_agree _ _ _ $$ hs ht
  ipureintro
  have he' := congrArg lift.down he
  rwa [lift.down_up,lift.down_up] at he'

@[rocq_alias dimsum.core.pseudo.ins_interp_set]
theorem ins_interp_set (t' : T) (s : S) (t : T) :
    ⊢ ins_state_interp.{b,u,r} (GF := GF) s -∗ ins_token.{b,u,r} (n := n) (INV := INV) I t ==∗
      (ins_state_interp.{b,u,r} (ins_modify I (fun _ => t') s) ∗
       ins_token.{b,u,r} (n := n) (INV := INV) I t') := by
  unfold ins_state_interp ins_token ins_token_raw
  iintro hs ⟨%γ,%hγ,ht⟩
  icases (bigSepM_delete hi.insg_in).mp $$ hs with ⟨⟨%γ',%hγ',hs⟩,hr⟩
  have h : γ = γ' := Option.some.inj (hγ.symm.trans hγ')
  subst γ'
  icases mstate_var_merge _ _ _ $$ hs ht with ⟨-,hf⟩
  imod mstate_var_split _ (lift.up t') $$ hf with ⟨hs,ht'⟩
  imodintro
  isplitr [ht']
  · iapply (bigSepM_delete hi.insg_in).mpr
    isplitl [hs]
    · simp only [ins_get_modify]
      iexists γ
      iframe
      ipureintro
      exact hγ
    iapply bigSepM_impl $$ hr
    iintro !> %k %e %hk hx
    obtain ⟨hne,hk⟩ := get?_delete_some_iff.mp hk
    have he := ig.ins_global_pre.ins_global_disj n k _ _ hne hi.insg_in hk (fun _ => t') s
    simp only at he
    rw [he]
    iexact hx
  iexists γ
  iframe
  ipureintro
  exact hγ

omit ig hi in
@[rocq_alias dimsum.core.pseudo.ins_init]
theorem ins_init {H : InStateGlobalPreG.{b,u,_} GF S} (s : S) :
    ⊢ |==> ∃ g : InStateGlobalG.{b,u,_} GF S, ⌜g.ins_global_pre = H⌝ ∗
      ins_state_interp.{b,u,r} (ig := g) s ∗
      [∗map] k ↦ e ∈ g.ins_global_pre.ins_global_invs,
        ∃ hk : InStateG GF (p := g.ins_global_pre) e.ins_entry_ins k e.ins_entry_inv,
          @ins_token.{b,u,r} GF lift _ S e.ins_entry_T g e.ins_entry_ins k e.ins_entry_inv hk
            (ins_get e.ins_entry_ins s) := by
  imod ins_names_alloc.{b,u,r} H.ins_global_invs s with ⟨%names,%hd,h⟩
  imodintro
  iexists (⟨H,names,hd⟩ : InStateGlobalG.{b,u,_} GF S)
  isplit
  · ipureintro; rfl
  unfold ins_state_interp ins_token ins_token_raw
  rw [← bigSepM_sep_eq]
  iapply bigSepM_impl $$ h
  iintro !> %k %e %hk ⟨%γ,%hγ,h₁,h₂⟩
  rcases e with ⟨T',I',V'⟩
  isplitl [h₁]
  · iexists γ
    iframe
    ipureintro
    exact hγ
  iexists (⟨hk⟩ : InStateG GF (p := H) I' k V'),γ
  iframe
  ipureintro
  exact hγ

end Inclusion

section StateRules
variable {GF : BundledGFunctors.{(max (b+1) e)+1,(max (b+1) e)+1,(max (b+1) e)+1}}
  [lift : InStateLift.{u,max (b+1) e}] [DimsumGS GF] {EV : Type e} {S : Type b}
  {E : Type b → Type v} [gs : ITreeGS GF EV S E] [ig : InStateGlobalG.{b,u,_} GF S]
  {T : Type u} (I : InState T S) (n : Namespace) (INV : T → IProp GF)
  [hi : InStateG GF I n INV] (ts : TgtSrc)
local bi (IProp GF)
local notation "Lang" => itree_mod_lang (GF := GF) (EV := EV) (S := S) (E := E)
local notation "Handle" R:max => DSHandler (GF := GF) true ts (mtrans (Lang R))
local notation "Post" R:max => itree E R → IProp GF
local notation "Tok" => ins_token (GF := GF) (n := n) (INV := INV) I
local notation "Interp" => HasInsStateInterp (ig := ig) (gs := gs) (lift := lift)

@[rocq_alias dimsum.core.pseudo.sim_gen_getInS]
theorem sim_gen_getInS (π : Handle T) (Φ : Post T) (t : T) [hs : Interp] :
    ⊢ Tok t -∗ (Tok t -∗ Φ (Ret t)) -∗ WP (getInS I) @ π {{ Φ }} := by
  iintro ht h
  unfold getInS
  sim_bind
  iapply sim_gen_get_state (gs := gs) ts π
  iintro %s hs'
  rw [hs.has_ins_state_interp]
  ihave %he := ins_interp_get I n INV s t $$ hs' ht
  subst t
  imodintro
  iframe
  imodintro
  sim_norm
  iapply sim_gen_expr_stop
  iapply h $$ ht

omit hi in
@[rocq_alias dimsum.core.pseudo.sim_gen_getInS']
theorem sim_gen_getInS' (π : Handle T) (Φ : Post T) [hs : Interp] :
    ⊢ (∀ t, Φ (Ret t)) -∗ WP (getInS I) @ π {{ Φ }} := by
  iintro h
  unfold getInS
  sim_bind
  iapply sim_gen_get_state (gs := gs) ts π
  iintro %s hs'
  rw [hs.has_ins_state_interp]
  imodintro
  iframe
  imodintro
  sim_norm
  iapply sim_gen_expr_stop
  iapply h $$ %(ins_get I s)

@[rocq_alias dimsum.core.pseudo.sim_gen_setInS]
theorem sim_gen_setInS (π : Handle PUnit.{b+1}) (Φ : Post PUnit.{b+1}) (t t' : T) [hs : Interp] :
    ⊢ Tok t -∗ (Tok t' -∗ Φ (Ret .unit)) -∗
      WP (setInS I t') @ π {{ Φ }} := by
  iintro ht h
  unfold setInS
  iapply sim_gen_modify_state (gs := gs) ts π
  iintro %s hs'
  rw [hs.has_ins_state_interp]
  imod ins_interp_set I n INV t' s t $$ hs' ht with ⟨hs',ht⟩
  imodintro
  iframe
  imodintro
  iapply h $$ ht

end StateRules

section Pseudo

@[rocq_alias dimsum.core.pseudo.pseudoE]
abbrev pseudoE (EV S : Type b) := callE (EV × Bool) EV +' moduleE (io_event EV) S

@[rocq_alias dimsum.core.pseudo.pseudo_fn]
structure PseudoFn (EV : TypeEvent.{b}) (S : TypeBelowState.{b}) where
  pfn_sel_A : TypeBelowState.{b}
  pfn_sel : EV → pfn_sel_A → Prop
  pfn : pfn_sel_A → itree (pseudoE EV S) EV

attribute [rocq_alias dimsum.core.pseudo.Build_pseudo_fn] PseudoFn.mk
attribute [rocq_alias dimsum.core.pseudo.pfn_sel_A] PseudoFn.pfn_sel_A
attribute [rocq_alias dimsum.core.pseudo.pfn_sel] PseudoFn.pfn_sel
attribute [rocq_alias dimsum.core.pseudo.pfn] PseudoFn.pfn
export PseudoFn (pfn_sel_A pfn_sel pfn)

section Dispatch
variable {EV S A : Type b}

@[rocq_alias dimsum.core.pseudo.pseudo_wait_body]
def pseudo_wait_body (f : PseudoFn EV S) (accept : Bool) : itree (pseudoE EV S) (Unit ⊕ EV) :=
  ITree.bind (demonic EV) fun e =>
  ITree.bind (visible (Incoming,e)) fun _ =>
  ITree.bind (angelic (ULift.{b} Bool)) fun i =>
    if i.down then Ret (.inr e) else
    ITree.bind (assume accept) fun _ =>
    ITree.bind (sel_check f.pfn_sel e) fun x =>
    ITree.bind (f.pfn x) fun e' =>
    ITree.bind (visible (Outgoing,e')) fun _ => Ret (.inl ())

@[rocq_alias dimsum.core.pseudo.pseudo_wait]
def pseudo_wait (f : PseudoFn EV S) (accept : Bool) : itree (pseudoE EV S) EV :=
  ITree.iter (fun _ : Unit => pseudo_wait_body f accept) ()

@[rocq_alias dimsum.core.pseudo.pseudo_sem]
def pseudo_sem (f : PseudoFn EV S) (arg : EV × Bool) : itree (pseudoE EV S) EV :=
  ITree.bind (sel_select f.pfn_sel arg.1) fun x =>
    match x with
    -- Internal dispatch ignores the reentry flag, as in pseudo.v 413–417.
    | some y => ITree.bind (f.pfn y) fun e' => Ret e'
    | none => ITree.bind (visible (Outgoing,arg.1)) fun _ => pseudo_wait f arg.2

@[rocq_alias dimsum.core.pseudo.pseudo_itree]
def pseudo_itree (f : PseudoFn EV S) : itree (moduleE (io_event EV) S) void :=
  ITree.bind (interp (recursive' (pseudo_sem f)) (pseudo_wait f true)) fun _ => UB

@[rocq_alias dimsum.core.pseudo.pcall]
def pcall (reentrant : Bool) (e : EV) (sel : EV → A → Prop) : itree (pseudoE EV S) A :=
  ITree.bind (ITree.call (e,reentrant)) fun e => sel_check sel e

end Dispatch

@[rocq_alias dimsum.core.pseudo.pseudoGS]
class PseudoGS (GF : BundledGFunctors.{w,w,w}) {EV S : Type b}
    (F : semiOutParam (PseudoFn EV S)) where
  pseudogs_ins_globalg : InStateGlobalG.{b,u,_} GF S

attribute [rocq_alias dimsum.core.pseudo.PseudoGS] PseudoGS.mk
attribute [instance_reducible, instance, rocq_alias dimsum.core.pseudo.pseudogs_ins_globalg] PseudoGS.pseudogs_ins_globalg
export PseudoGS (pseudogs_ins_globalg)

section Interpreter
variable {GF : BundledGFunctors.{b+2,b+2,b+2}} [lift : InStateLift.{u,b+1}] {EV S : Type b}

variable (GF EV S) in
@[rocq_alias dimsum.core.pseudo.pseudoGS_itreeGS]
instance pseudoGS_itreeGS (F : PseudoFn EV S) [MStateG GF] [pg : PseudoGS.{b,u,_} GF F]
    [lift : InStateLift.{u,b+1}] :
    ITreeGS GF (io_event EV) S (pseudoE EV S) where
  itreegs_interp := recursive' (pseudo_sem F)
  itreegs_choiceE := inferInstance
  itreegs_visibleE := inferInstance
  itreegs_stateE := inferInstance
  itreegs_visible_interp _ := rfl
  itreegs_demonic_interp _ := rfl
  itreegs_angelic_interp _ := rfl
  itreegs_get_state_interp := rfl
  itreegs_set_state_interp _ := rfl
  itree_state_interp := ins_state_interp (ig := pg.pseudogs_ins_globalg) (lift := lift)

@[rocq_alias dimsum.core.pseudo.pseudo_has_ins_state_interp]
instance pseudo_has_ins_state_interp (F : PseudoFn EV S) [MStateG GF] [pg : PseudoGS.{b,u,_} GF F] :
    HasInsStateInterp (lift := lift) (ig := pg.pseudogs_ins_globalg)
      (gs := pseudoGS_itreeGS GF EV S (lift := lift) F) :=
  HasInsStateInterp.mk (ig := pg.pseudogs_ins_globalg) (gs := pseudoGS_itreeGS GF EV S (lift := lift) F) rfl

variable [DimsumGS GF]

abbrev pseudo_mod_lang (F : PseudoFn EV S) [pg : PseudoGS.{b,u,_} GF F] (R : Type r) :=
  itree_mod_lang R (gs := pseudoGS_itreeGS GF EV S (lift := lift) (pg := pg) F)

end Interpreter

section Waiting
variable {ts : TgtSrc} {EV S : Type b} {B : Type r} {F : PseudoFn EV S}
  {GF : BundledGFunctors.{b+2,b+2,b+2}} [lift : InStateLift.{u,b+1}] [DimsumGS GF]
local bi (IProp GF)

@[rocq_alias dimsum.core.pseudo.pseudo_waiting]
def pseudo_waiting [pg : PseudoGS.{b,u,_} GF F]
    (accept : Bool) (sel : EV → B → Prop)
    (π : DSHandler (GF := GF) true ts (mtrans (pseudo_mod_lang (lift := lift) (pg := pg) F EV)))
    (Φ : B → IProp GF) : IProp GF :=
  WP (pseudo_wait F accept) @ π {{ v, ∃ e, ⌜v = Ret e⌝ ∗ sel_checkI ts sel e Φ }}

end Waiting

variable {GF : BundledGFunctors.{b+2,b+2,b+2}} [lift : InStateLift.{u,b+1}] [DimsumGS GF]
  {EV S : Type b} (F : PseudoFn EV S) [pg : PseudoGS.{b,u,_} GF F] {A : Type b} {ts : TgtSrc}
local bi (IProp GF)
local notation "Lang" => pseudo_mod_lang (lift := lift) (pg := pg) F
local notation "Handle" R:max => DSHandler (GF := GF) true ts (mtrans (Lang R))
local notation "Post" R:max => itree (pseudoE EV S) R → IProp GF
local notation "Tree" => itree (moduleE (io_event EV) S) void

@[rocq_alias dimsum.core.pseudo.sim_gen_pseudo_call']
theorem sim_gen_pseudo_call' (π : Handle EV) (e : EV × Bool) (Φ : Post EV) :
    ⊢ WP (Tau (ITree.bind (pseudo_sem F e) fun r => Tau (Ret r))) @ π {{ Φ }} -∗
      WP (ITree.call e) @ π {{ Φ }} := by
  rw [(sim_gen_expr_unfold _ π Φ).to_eq,(sim_gen_expr_unfold (ITree.call e) π Φ).to_eq]
  unfold sim_gen_expr_pre
  iintro h %σ %K %he hs
  iapply h $$ %σ %K [] hs
  ipureintro
  change σ.1 ≈ ↓ᵢ(ITree.bind (interp (recursive' (pseudo_sem F)) (ITree.call e)) K) at he
  change σ.1 ≈ ↓ᵢ(ITree.bind (interp (recursive' (pseudo_sem F))
    (Tau (ITree.bind (pseudo_sem F e) fun r => Tau (Ret r)))) K)
  rw [eq_itree_eq (interp_recursive'_call_eq _ _),eq_itree_eq (rec'_as_interp_eq _ _)] at he
  simp only [interp_tau,interp_bind,interp_ret]
  exact he

@[rocq_alias dimsum.core.pseudo.sim_gen_pseudo_call]
theorem sim_gen_pseudo_call (π : Handle EV) (e : EV × Bool) (Φ : Post EV) :
    ⊢ WP (pseudo_sem F e) @ π {{ v, ∃ r, ⌜v = Ret r⌝ ∗ Φ (Ret r) }} -∗
      WP (ITree.call e) @ π {{ Φ }} := by
  iintro h
  iapply sim_gen_pseudo_call' F π
  iapply sim_gen_Tau ts _ π
  imodintro
  sim_bind
  iapply sim_gen_expr_wand $$ h
  iintro %v ⟨%r,%he,hr⟩
  subst v
  sim_norm
  iapply sim_gen_Tau ts _ π
  imodintro
  iapply sim_gen_expr_stop
  iexact hr

@[rocq_alias dimsum.core.pseudo.sim_gen_pseudo_init]
theorem sim_gen_pseudo_init (π : Handle EV) (s : S) :
    ⊢ π.ds_handler_name ⤳ - -∗
      ins_state_interp (ig := pg.pseudogs_ins_globalg) (lift := lift) s -∗
      pseudo_waiting (lift := lift) (pg := pg) true void_sel π (fun x => nomatch x) -∗
      (↓ᵢ(pseudo_itree F),s) ≈≈> π := by
  iintro hγ hs hp
  iapply sim_gen_expr_elim (Λ := Lang EV) (fun _ => UB) (pseudo_wait F true) π
    (↓ᵢ(pseudo_itree F),s) (Std.Refl.refl _) $$ hγ hs
  unfold pseudo_waiting
  iapply sim_gen_expr_wand $$ hp
  iintro %v ⟨%e,%he,h⟩
  cases ts <;> simp only [sel_checkI,ts_ex_all,ts_star_wand]
  · icases h with ⟨%x,-⟩
    nomatch x
  subst v
  unfold sim_post
  iintro %σ %ht hγ hs
  rcases σ with ⟨t,s'⟩
  change t ≈ ↓ᵢ(ITree.bind (interp (recursive' (pseudo_sem F)) (Ret e)) (fun _ => UB)) at ht
  rw [interp_ret,ITree.bind_ret_l] at ht
  unfold UB angelic send at ht
  rw [bind_trigger] at ht
  iapply sim_gen_step_end
  simp only [ts_step,ts_all_ex,ts_ex_all,ts_wand_star,ts_star_wand,ts_ord_later]
  iexists none,(fun σ => ∃ x : PEmpty.{b+1}, σ = (↓ᵢ(show Tree from nomatch x),s'))
  isplit
  · ipureintro
    exact IAngelicS PEmpty t _ s' ht
  imodintro
  iintro %y %hy
  obtain ⟨x,_⟩ := hy
  nomatch x

@[rocq_alias dimsum.core.pseudo.pseudo_waiting_intro]
theorem pseudo_waiting_intro {B : Type r} (π : Handle EV) (accept : Bool) (sel : EV → B → Prop)
    (P : B → IProp GF) :
    ⊢ (∀/∃{ts} e : EV, ▷ₒ? ts (|~[(¿ e) @ π]~>
        (sel_checkI ts sel e P ∨/∧{ts}
          ⌜accept⌝ ∗/-∗{ts} sel_checkI ts F.pfn_sel e (fun x =>
            WP (F.pfn x) @ π {{ v, ∃ e', ⌜v = Ret e'⌝ ∗
              |~[(¡ e') @ π]~> pseudo_waiting (lift := lift) (pg := pg) accept sel π P }})))) -∗
      pseudo_waiting (lift := lift) (pg := pg) accept sel π P := by
  iintro h
  conv => rhs; rw [pseudo_waiting,pseudo_wait,ITree.unfold_iter]
  sim_bind
  conv => rhs; arg -2; unfold pseudo_wait_body
  sim_bind
  iapply sim_gen_demonic ts EV π
  iapply ts_all_ex_wand $$ h
  iintro %e he
  imod he with he
  sim_norm
  sim_bind
  iapply sim_gen_visible ts π
  imodintro
  imod he with he
  sim_norm
  sim_bind
  iapply sim_gen_angelic ts (ULift.{b} Bool) π
  iapply ts_ex_all_lift_bool
  iapply ts_or_and_wand $$ he
  isplit
  · iintro h
    imodintro
    sim_norm
    simp only [↓reduceIte]
    iapply sim_gen_expr_stop
    sim_norm
    simp only [ITree.onLeft]
    iapply sim_gen_expr_stop
    iexists e
    iframe
    ipureintro
    rfl
  · iintro h
    imodintro
    sim_norm
    simp only [Bool.false_eq_true,↓reduceIte]
    sim_bind
    iapply sim_gen_assume ts accept π
    imod h with ⟨-,h⟩
    imodintro
    sim_norm
    sim_bind
    iapply sim_gen_sel_check F.pfn_sel π e
    iapply sel_checkI_wand $$ h
    iintro %x h
    sim_norm
    sim_bind
    iapply sim_gen_expr_wand $$ h
    iintro %v ⟨%r,%hv,hr⟩
    subst v
    sim_norm
    sim_bind
    iapply sim_gen_visible ts π
    imodintro
    imod hr with hr
    sim_norm
    iapply sim_gen_expr_stop
    sim_norm
    simp only [ITree.onLeft]
    iapply sim_gen_Tau ts _ π
    imodintro
    unfold pseudo_waiting pseudo_wait
    iexact hr

@[rocq_alias dimsum.core.pseudo.sim_gen_pcall_ext]
theorem sim_gen_pcall_ext (sel : EV → A → Prop) (π : Handle A) (accept : Bool) (e : EV)
    (Φ : Post A) (_hinj : ∀ v, Inj Eq And (sel v)) (hn : ∀ x, ¬ F.pfn_sel e x) :
    ⊢ (|~[(¡ e) @ π]~>
        pseudo_waiting (lift := lift) (pg := pg) accept sel π (fun x => Φ (Ret x))) -∗
      WP (pcall accept e sel) @ π {{ Φ }} := by
  iintro h
  unfold pcall
  sim_bind
  iapply sim_gen_pseudo_call F
  unfold pseudo_sem
  sim_bind
  iapply sim_gen_sel_select_None F.pfn_sel π e _ hn
  sim_norm
  dsimp only
  sim_bind
  iapply sim_gen_visible ts π
  imodintro
  imod h with h
  sim_norm
  unfold pseudo_waiting
  iapply sim_gen_expr_wand $$ h
  iintro %v ⟨%r,%hv,hr⟩
  subst v
  iexists r
  isplit
  · ipureintro; rfl
  sim_norm
  iapply sim_gen_sel_check sel π r Φ $$ hr

@[rocq_alias dimsum.core.pseudo.sim_gen_pcall_int]
theorem sim_gen_pcall_int (x : F.pfn_sel_A) (sel : EV → A → Prop) (π : Handle A)
    (accept : Bool) (e : EV) (Φ : Post A) (hinj : Inj Eq And (F.pfn_sel e)) (hx : F.pfn_sel e x) :
    ⊢ sim_gen_expr (Λ := Lang EV) π (F.pfn x)
        (fun e => iprop(∃ v, ⌜e = Ret v⌝ ∗ sel_checkI ts sel v (fun x => Φ (Ret x)))) -∗
      WP (pcall accept e sel) @ π {{ Φ }} := by
  iintro h
  unfold pcall
  sim_bind
  iapply sim_gen_pseudo_call F
  unfold pseudo_sem
  sim_bind
  iapply sim_gen_sel_select_Some F.pfn_sel π e _ x hinj hx
  sim_norm
  dsimp only
  sim_bind
  iapply sim_gen_expr_wand $$ h
  iintro %v ⟨%r,%hv,hr⟩
  subst v
  sim_norm
  iapply sim_gen_expr_stop
  iexists r
  isplit
  · ipureintro; rfl
  sim_norm
  iapply sim_gen_sel_check sel π r Φ $$ hr

end Pseudo

end HotpotPseudo

end DimSum
