/-
DimSum, dimsum_examples/rec.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.ProofTechniques
public import DimSum.SeqProduct
public import DimSum.Link
public import DimSum.Prepost
public import DimSum.IOMod
import DimSum.Axioms
public import DimSum.Stdpp.Countable
public import DimSum.Stdpp.Union
public import DimSum.Stdpp.List

/-! Rec with provenance-bearing locations, labels, heaps and linking. -/

@[expose] public section

namespace DimSum.Examples

open Iris.Std Iris.Std.PartialMap Iris.Std.LawfulPartialMap Iris.Std.LawfulFiniteMap
  Iris.Std.LawfulFiniteSet

universe s u v

/-! ## Provenances and locations (6–139) -/

@[rocq_alias dimsum.examples.rec.block_id]
abbrev block_id := Int

@[rocq_alias dimsum.examples.rec.prov]
inductive Prov where
  | ProvBlock (z : block_id)
  | ProvStatic (f : Ident) (i : Int)
  deriving DecidableEq

attribute [rocq_alias dimsum.examples.rec.ProvBlock] Prov.ProvBlock
attribute [rocq_alias dimsum.examples.rec.ProvStatic] Prov.ProvStatic
export Prov (ProvBlock ProvStatic)

@[rocq_alias dimsum.examples.rec.loc]
abbrev Loc := Prov × Int

attribute [rocq_alias dimsum.examples.rec.prov_eq_dec] instDecidableEqProv

@[rocq_alias dimsum.examples.rec.prov_inhabited]
instance prov_inhabited : Inhabited Prov := ⟨ProvBlock 0⟩

@[rocq_alias dimsum.examples.rec.prov_countable]
instance prov_countable : Pos.Countable Prov :=
  inj_countable (A := block_id ⊕ Ident × Int)
    (fun p => match p with | ProvBlock z => .inl z | ProvStatic f i => .inr (f,i))
    (fun q => match q with | .inl z => some (ProvBlock z) | .inr (f,i) => some (ProvStatic f i))
    (by intro p; cases p <;> rfl)

instance : Ord Prov := ⟨compareOn Pos.Countable.encode⟩
instance : Std.TransOrd Prov := inferInstanceAs (Std.TransCmp (compareOn (Pos.Countable.encode (A := Prov))))
instance : Std.LawfulEqOrd Prov where
  eq_of_compare h := Pos.encode_inj (Std.compare_eq_iff_eq.mp h)
  compare_self {a} := (Std.compare_eq_iff_eq (a := Pos.Countable.encode a)).mpr rfl

@[rocq_alias dimsum.examples.rec.is_ProvBlock]
def is_ProvBlock : Prov → Prop
  | ProvBlock _ => True
  | _ => False

@[rocq_alias dimsum.examples.rec.is_ProvBlock_dec]
instance is_ProvBlock_dec (p : Prov) : Decidable (is_ProvBlock p) := by
  cases p <;> unfold is_ProvBlock <;> infer_instance

@[rocq_alias dimsum.examples.rec.is_ProvStatic]
def is_ProvStatic : Prov → Prop
  | ProvStatic _ _ => True
  | _ => False

@[rocq_alias dimsum.examples.rec.is_ProvStatic_dec]
instance is_ProvStatic_dec (p : Prov) : Decidable (is_ProvStatic p) := by
  cases p <;> unfold is_ProvStatic <;> infer_instance

@[rocq_alias dimsum.examples.rec.prov_to_block]
def prov_to_block : Prov → Option block_id
  | ProvBlock b => some b
  | _ => none

@[rocq_alias dimsum.examples.rec.prov_infinite]
instance prov_infinite : Infinite Prov :=
  inj_infinite ProvBlock prov_to_block (fun _ => rfl)

@[rocq_alias dimsum.examples.rec.fresh_map_is_Block]
theorem fresh_map_is_Block (s X : GSet Prov) (i p : Prov)
    (h : (fresh_map s X : GMap Prov Prov) !! i = some p) : is_ProvBlock p := by
  unfold fresh_map at h
  obtain ⟨j,hj,hfirst⟩ := (list_to_map_lookup_Some _ _ _).mp h
  have hp := (List.of_mem_zip (List.mem_iff_getElem?.mpr ⟨j,hj⟩)).2
  clear hj h hfirst
  generalize (FiniteSet.toList s).length = n at hp
  induction n generalizing X with
  | zero => cases hp
  | succ n ih =>
    rcases List.mem_cons.mp hp with rfl | ht
    · trivial
    · exact ih _ ht

@[rocq_alias dimsum.examples.rec.static_provs]
def static_provs {A : Type u} (f : Ident) (svars : List A) : List Prov :=
  svars.mapIdx (fun i _ => ProvStatic f i)

@[rocq_alias dimsum.examples.rec.static_locs]
def static_locs {A : Type u} (f : Ident) (svars : List A) : List Loc :=
  (static_provs f svars).map (fun p => (p,0))

@[rocq_alias dimsum.examples.rec.static_provs_length]
theorem static_provs_length (A : Type u) (f : Ident) (l : List A) :
    (static_provs f l).length = l.length := List.length_mapIdx

@[rocq_alias dimsum.examples.rec.static_provs_lookup]
theorem static_provs_lookup (A : Type u) (f : Ident) (svars : List A) (i : Nat) :
    (static_provs f svars)[i]? = svars[i]?.map (fun _ => ProvStatic f i) := List.getElem?_mapIdx

@[rocq_alias dimsum.examples.rec.static_provs_lookup_Some]
theorem static_provs_lookup_Some (A : Type u) (f : Ident) (svars : List A) (i : Nat) (x : Prov) :
    (static_provs f svars)[i]? = some x ↔ x = ProvStatic f i ∧ i < svars.length := by
  rw [static_provs_lookup]
  by_cases h : i < svars.length
  · simp [h,eq_comm]
  simp [h]

@[rocq_alias dimsum.examples.rec.static_provs_eq]
theorem static_provs_eq {A : Type u} {B : Type v} (f : Ident) (svars₁ : List A) (svars₂ : List B)
    (h : svars₁.length = svars₂.length) : static_provs f svars₁ = static_provs f svars₂ := by
  refine List.ext_getElem? fun i => Option.ext fun x => ?_
  rw [static_provs_lookup_Some,static_provs_lookup_Some,h]

@[rocq_alias dimsum.examples.rec.elem_of_static_provs]
theorem elem_of_static_provs (A : Type u) (p : Prov) (f : Ident) (svars : List A) :
    p ∈ static_provs f svars ↔ ∃ i : Nat, p = ProvStatic f i ∧ i < svars.length := by
  simp only [List.mem_iff_getElem?,static_provs_lookup_Some]

@[rocq_alias dimsum.examples.rec.NoDup_static_provs]
theorem NoDup_static_provs {A : Type u} (f : Ident) (svars : List A) :
    (static_provs f svars).Nodup := by
  apply List.nodup_iff_eq_of_getElem_eq.mpr
  intro i j hi hj he
  have hi' := (static_provs_lookup_Some _ f svars i _).mp (List.getElem?_eq_getElem hi)
  have hj' := (static_provs_lookup_Some _ f svars j _).mp (List.getElem?_eq_getElem hj)
  rw [hi'.1,hj'.1] at he
  exact Int.ofNat_inj.mp (Prov.ProvStatic.inj he).2

@[rocq_alias dimsum.examples.rec.static_provs_snoc]
theorem static_provs_snoc {A : Type u} (f : Ident) (svars : List A) (x : A) :
    static_provs f (svars ++ [x]) = static_provs f svars ++ [ProvStatic f svars.length] := by
  simp [static_provs,List.mapIdx_append]

@[rocq_alias dimsum.examples.rec.offset_loc]
def offset_loc (l : Loc) (z : Int) : Loc := (l.1,l.2 + z)

scoped infixl:65 " +ₗ " => offset_loc

@[rocq_alias dimsum.examples.rec.loc_eq]
theorem loc_eq (l₁ l₂ : Loc) : l₁ = l₂ ↔ l₁.1 = l₂.1 ∧ l₁.2 = l₂.2 := Prod.ext_iff

@[rocq_alias dimsum.examples.rec.offset_loc_0]
theorem offset_loc_0 (l : Loc) : l +ₗ 0 = l := by simp [offset_loc]

@[rocq_alias dimsum.examples.rec.offset_loc_assoc]
theorem offset_loc_assoc (l : Loc) (n₁ n₂ : Int) : l +ₗ n₁ +ₗ n₂ = l +ₗ (n₁ + n₂) := by
  simp [offset_loc,Int.add_assoc]

@[rocq_alias dimsum.examples.rec.offset_loc_inj_r]
instance offset_loc_inj_r (l : Loc) : Inj Eq Eq (fun i => l +ₗ i) where
  inj _ _ h := Int.add_left_cancel (Prod.mk.inj h).2

@[rocq_alias dimsum.examples.rec.offset_loc_inj_r2]
instance offset_loc_inj_r2 (l : Loc) (i : Int) : Inj Eq Eq (fun j => l +ₗ i +ₗ j) :=
  offset_loc_inj_r (l +ₗ i)

@[rocq_alias dimsum.examples.rec.offset_loc_S]
theorem offset_loc_S (l : Loc) (i : Nat) : l +ₗ (i + 1 : Nat) = l +ₗ 1 +ₗ i := by
  rw [offset_loc_assoc]
  congr 1
  omega

@[rocq_alias dimsum.examples.rec.offset_loc_add_sub]
theorem offset_loc_add_sub (l : Loc) (i j : Int) (h : i = -j) : l +ₗ i +ₗ j = l := by
  rw [offset_loc_assoc,show i + j = 0 by omega,offset_loc_0]

/-! ## Label parameters and syntax (141–251) -/

@[rocq_alias dimsum.examples.rec.RecLabelParams]
class RecLabelParams where
  label : Type
  label_eq_dec : DecidableEq label
  label_countable : Pos.Countable label
  label_state : Type
  initial_label_state : label_state
  label_state_alloc_list : List Int → List Loc → List label → label_state → label_state → Prop
  label_state_alloc_list_length (xs ls ιs σ σ') :
    label_state_alloc_list xs ls ιs σ σ' → xs.length = ls.length → xs.length = ιs.length
  label_state_alloc_list_inhabited (xs ls σ) : List.length xs = List.length ls →
    ∃ ιs σ', label_state_alloc_list xs ls ιs σ σ'
  label_state_free_list : List (Loc × Int) → label_state → label_state → Prop
  label_state_free_list_inhabited (xs σ) : ∃ σ', label_state_free_list xs σ σ'
  label_state_call : Ident → label_state → label_state → Prop
  label_state_call_inhabited (f σ) : ∃ σ', label_state_call f σ σ'
  static_labels : Ident → List Int → label_state → List label
  static_labels_length (f svars σ) : (static_labels f svars σ).length = svars.length

attribute [rocq_alias dimsum.examples.rec.label] RecLabelParams.label
attribute [rocq_alias dimsum.examples.rec.label_eq_dec] RecLabelParams.label_eq_dec
attribute [rocq_alias dimsum.examples.rec.label_countable] RecLabelParams.label_countable
attribute [rocq_alias dimsum.examples.rec.label_state] RecLabelParams.label_state
attribute [rocq_alias dimsum.examples.rec.initial_label_state] RecLabelParams.initial_label_state
attribute [rocq_alias dimsum.examples.rec.label_state_alloc_list] RecLabelParams.label_state_alloc_list
attribute [rocq_alias dimsum.examples.rec.label_state_alloc_list_length] RecLabelParams.label_state_alloc_list_length
attribute [rocq_alias dimsum.examples.rec.label_state_alloc_list_inhabited] RecLabelParams.label_state_alloc_list_inhabited
attribute [rocq_alias dimsum.examples.rec.label_state_free_list] RecLabelParams.label_state_free_list
attribute [rocq_alias dimsum.examples.rec.label_state_free_list_inhabited] RecLabelParams.label_state_free_list_inhabited
attribute [rocq_alias dimsum.examples.rec.label_state_call] RecLabelParams.label_state_call
attribute [rocq_alias dimsum.examples.rec.label_state_call_inhabited] RecLabelParams.label_state_call_inhabited
attribute [rocq_alias dimsum.examples.rec.static_labels] RecLabelParams.static_labels
attribute [rocq_alias dimsum.examples.rec.static_labels_length] RecLabelParams.static_labels_length
export RecLabelParams (label label_eq_dec label_countable label_state initial_label_state label_state_alloc_list label_state_alloc_list_length label_state_alloc_list_inhabited label_state_free_list label_state_free_list_inhabited label_state_call label_state_call_inhabited static_labels static_labels_length)

attribute [instance_reducible,instance] RecLabelParams.label_eq_dec RecLabelParams.label_countable

section Rec

variable [params : RecLabelParams]

@[rocq_alias dimsum.examples.rec.binop]
inductive RecBinOp where
  | AddOp | OffsetOp | EqOp | LeOp | LtOp

attribute [rocq_alias dimsum.examples.rec.AddOp] RecBinOp.AddOp
attribute [rocq_alias dimsum.examples.rec.OffsetOp] RecBinOp.OffsetOp
attribute [rocq_alias dimsum.examples.rec.EqOp] RecBinOp.EqOp
attribute [rocq_alias dimsum.examples.rec.LeOp] RecBinOp.LeOp
attribute [rocq_alias dimsum.examples.rec.LtOp] RecBinOp.LtOp
export RecBinOp (AddOp OffsetOp EqOp LeOp LtOp)

@[rocq_alias dimsum.examples.rec.val]
inductive RecVal where
  | ValNum (z : Int)
  | ValBool (b : Bool)
  | ValFn (f : Ident)
  | ValLoc (l : Loc) (ι : label)
  deriving DecidableEq

attribute [rocq_alias dimsum.examples.rec.ValNum] RecVal.ValNum
attribute [rocq_alias dimsum.examples.rec.ValBool] RecVal.ValBool
attribute [rocq_alias dimsum.examples.rec.ValFn] RecVal.ValFn
attribute [rocq_alias dimsum.examples.rec.ValLoc] RecVal.ValLoc
export RecVal (ValNum ValBool ValFn ValLoc)

@[rocq_alias dimsum.examples.rec.val_inhabited]
instance val_inhabited : Inhabited RecVal := ⟨ValNum 0⟩
instance : Coe Int RecVal := ⟨ValNum⟩

attribute [rocq_alias dimsum.examples.rec.val_eq_dec] instDecidableEqRecVal

@[rocq_alias dimsum.examples.rec.val_to_Z]
def val_to_Z : RecVal → Option Int
  | ValNum z => some z
  | _ => none

@[rocq_alias dimsum.examples.rec.val_to_bool]
def val_to_bool : RecVal → Option Bool
  | ValBool b => some b
  | _ => none

@[rocq_alias dimsum.examples.rec.val_to_fn]
def val_to_fn : RecVal → Option Ident
  | ValFn f => some f
  | _ => none

@[rocq_alias dimsum.examples.rec.val_to_loc]
def val_to_loc : RecVal → Option Loc
  | ValLoc l _ => some l
  | _ => none

@[rocq_alias dimsum.examples.rec.val_to_label]
def val_to_label : RecVal → Option label
  | ValLoc _ ι => some ι
  | _ => none

@[rocq_alias dimsum.examples.rec.expr]
inductive RecExpr where
  | Var (v : Ident)
  | Val (v : RecVal)
  | BinOp (e₁ : RecExpr) (op : RecBinOp) (e₂ : RecExpr)
  | Load (e : RecExpr)
  | Store (e₁ e₂ : RecExpr)
  | If (e e₁ e₂ : RecExpr)
  | LetE (v : Ident) (e₁ e₂ : RecExpr)
  | Call (e : RecExpr) (args : List RecExpr)
  | AllocA (ls : List (Ident × Int)) (e : RecExpr)
  | FreeA (ls : List (Loc × Int)) (e : RecExpr)
  | ReturnExt (canReturnFurther : Bool) (e : RecExpr)
  | Waiting (canReturn : Bool)

attribute [rocq_alias dimsum.examples.rec.Var] RecExpr.Var
attribute [rocq_alias dimsum.examples.rec.Val] RecExpr.Val
attribute [rocq_alias dimsum.examples.rec.BinOp] RecExpr.BinOp
attribute [rocq_alias dimsum.examples.rec.Load] RecExpr.Load
attribute [rocq_alias dimsum.examples.rec.Store] RecExpr.Store
attribute [rocq_alias dimsum.examples.rec.If] RecExpr.If
attribute [rocq_alias dimsum.examples.rec.LetE] RecExpr.LetE
attribute [rocq_alias dimsum.examples.rec.Call] RecExpr.Call
attribute [rocq_alias dimsum.examples.rec.AllocA] RecExpr.AllocA
attribute [rocq_alias dimsum.examples.rec.FreeA] RecExpr.FreeA
attribute [rocq_alias dimsum.examples.rec.ReturnExt] RecExpr.ReturnExt
attribute [rocq_alias dimsum.examples.rec.Waiting] RecExpr.Waiting
export RecExpr (Var Val BinOp Load Store If LetE Call AllocA FreeA ReturnExt Waiting)

@[rocq_alias dimsum.examples.rec.expr_inhabited]
instance expr_inhabited : Inhabited RecExpr := ⟨Val default⟩

@[rocq_alias dimsum.examples.rec.expr_ind]
theorem expr_ind (P : RecExpr → Prop)
    (var : ∀ x, P (Var x)) (val : ∀ v, P (Val v))
    (bin : ∀ e₁ op e₂, P e₁ → P e₂ → P (BinOp e₁ op e₂))
    (load : ∀ e, P e → P (Load e))
    (store : ∀ e₁ e₂, P e₁ → P e₂ → P (Store e₁ e₂))
    (cond : ∀ e e₁ e₂, P e → P e₁ → P e₂ → P (If e e₁ e₂))
    (letE : ∀ x e₁ e₂, P e₁ → P e₂ → P (LetE x e₁ e₂))
    (call : ∀ e args, P e → (∀ a ∈ args, P a) → P (Call e args))
    (alloc : ∀ ls e, P e → P (AllocA ls e))
    (free : ∀ ls e, P e → P (FreeA ls e))
    (ret : ∀ b e, P e → P (ReturnExt b e))
    (wait : ∀ b, P (Waiting b)) : ∀ e, P e := by
  refine RecExpr.rec (motive_1 := P) (motive_2 := fun xs => ∀ x ∈ xs, P x)
    var val bin load store cond letE call alloc free ret wait ?_ ?_
  · intro _ h
    cases h
  intro x xs hx hs y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact hx
  exact hs y hy

@[rocq_alias dimsum.examples.rec.val_inj]
instance val_inj : Inj Eq Eq Val where
  inj _ _ := RecExpr.Val.inj

@[rocq_alias dimsum.examples.rec.to_val]
def to_val : RecExpr → Option RecVal
  | Val v => some v
  | _ => none

@[rocq_alias dimsum.examples.rec.assigned_vars]
def assigned_vars : RecExpr → List Ident
  | Var _ | Val _ | Waiting _ => []
  | BinOp e₁ _ e₂ | Store e₁ e₂ => assigned_vars e₁ ++ assigned_vars e₂
  | Load e | AllocA _ e | FreeA _ e | ReturnExt _ e => assigned_vars e
  | If e e₁ e₂ => assigned_vars e ++ (assigned_vars e₁ ++ assigned_vars e₂)
  | LetE x e₁ e₂ => [x] ++ (assigned_vars e₁ ++ assigned_vars e₂)
  | Call e args => assigned_vars e ++ (mapArgs args).flatten
where
  mapArgs : List RecExpr → List (List Ident)
    | [] => []
    | a :: rest => assigned_vars a :: mapArgs rest

@[simp] theorem assigned_vars_mapArgs (es : List RecExpr) :
    assigned_vars.mapArgs es = es.map assigned_vars := by
  induction es with
  | nil => rfl
  | cons e es ih => rw [assigned_vars.mapArgs,List.map_cons,ih]

/-! ## Substitution (269–356) -/

@[rocq_alias dimsum.examples.rec.subst]
def subst (x : Ident) (v : RecVal) : RecExpr → RecExpr
  | Var y => if x = y then Val v else Var y
  | Val w => Val w
  | BinOp e₁ o e₂ => BinOp (subst x v e₁) o (subst x v e₂)
  | Load e => Load (subst x v e)
  | Store e₁ e₂ => Store (subst x v e₁) (subst x v e₂)
  | If e e₁ e₂ => If (subst x v e) (subst x v e₁) (subst x v e₂)
  | LetE y e₁ e₂ => LetE y (subst x v e₁) (if x ≠ y then subst x v e₂ else e₂)
  | Call e args => Call (subst x v e) (mapArgs args)
  | AllocA ls e => AllocA ls (subst x v e)
  | FreeA ls e => FreeA ls (subst x v e)
  | ReturnExt b e => ReturnExt b (subst x v e)
  | Waiting b => Waiting b
where
  mapArgs : List RecExpr → List RecExpr
    | [] => []
    | a :: rest => subst x v a :: mapArgs rest

@[simp] theorem subst_mapArgs (x : Ident) (v : RecVal) (es : List RecExpr) :
    subst.mapArgs x v es = es.map (subst x v) := by
  induction es with
  | nil => rfl
  | cons e es ih => rw [subst.mapArgs,List.map_cons,ih]

@[rocq_alias dimsum.examples.rec.subst_l]
def subst_l : List Ident → List RecVal → RecExpr → RecExpr
  | x :: xs, v :: vs, e => subst_l xs vs (subst x v e)
  | _, _, e => e

def subst_map (xs : GMap Ident RecVal) : RecExpr → RecExpr
  | Var y => match xs !! y with | some v => Val v | none => Var y
  | Val v => Val v
  | BinOp e₁ o e₂ => BinOp (subst_map xs e₁) o (subst_map xs e₂)
  | Load e => Load (subst_map xs e)
  | Store e₁ e₂ => Store (subst_map xs e₁) (subst_map xs e₂)
  | If e e₁ e₂ => If (subst_map xs e) (subst_map xs e₁) (subst_map xs e₂)
  | LetE y e₁ e₂ => LetE y (subst_map xs e₁) (subst_map (delete xs y) e₂)
  | Call e args => Call (subst_map xs e) (mapArgs xs args)
  | AllocA ls e => AllocA ls (subst_map xs e)
  | FreeA ls e => FreeA ls (subst_map xs e)
  | ReturnExt b e => ReturnExt b (subst_map xs e)
  | Waiting b => Waiting b
where
  mapArgs : GMap Ident RecVal → List RecExpr → List RecExpr
    | _, [] => []
    | m, a :: rest => subst_map m a :: mapArgs m rest

@[simp] theorem subst_map_mapArgs (xs : GMap Ident RecVal) (es : List RecExpr) :
    subst_map.mapArgs xs es = es.map (subst_map xs) := by
  induction es with
  | nil => rfl
  | cons e es ih => rw [subst_map.mapArgs,List.map_cons,ih]

attribute [rocq_alias dimsum.examples.rec.subst_map] subst_map

@[rocq_alias dimsum.examples.rec.subst_map_empty]
theorem subst_map_empty (e : RecExpr) : subst_map ∅ e = e := by
  induction e using expr_ind <;> simp only [subst_map,get?_empty,delete_empty,subst_map_mapArgs, *]
  rename_i e args ih ihs
  rw [List.map_congr_left (g := id) (fun x hx => ihs x hx),List.map_id]

@[rocq_alias dimsum.examples.rec.subst_map_subst]
theorem subst_map_subst (x : Ident) (v : RecVal) (e : RecExpr) (xs : GMap Ident RecVal) :
    subst_map (<[x := v]>xs) e = subst_map xs (subst x v e) := by
  induction e using expr_ind generalizing xs <;>
    simp only [subst_map,subst,subst_map_mapArgs,subst_mapArgs,List.map_map, *]
  case var y =>
    by_cases h : x = y
    · rw [ite_eq_left h,subst_map,get?_insert_eq h]
    rw [ite_eq_right h,subst_map,get?_insert_ne h]
  case letE y e₁ e₂ ih₁ ih₂ =>
    by_cases h : x = y
    · subst y
      rw [ite_eq_right (by simp : ¬ x ≠ x),delete_insert]
    rw [ite_eq_left h,delete_insert_of_ne h,ih₂]
  case call e args ih ihs =>
    exact congrArg _ (List.map_congr_left (fun a ha => ihs a ha xs))

@[rocq_alias dimsum.examples.rec.subst_map_subst_map]
theorem subst_map_subst_map (e : RecExpr) (xs ys : GMap Ident RecVal) :
    subst_map (xs ∪ₘ ys) e = subst_map ys (subst_map xs e) := by
  induction xs using LawfulFiniteMap.induction_on generalizing e with
  | hemp => rw [map_empty_union,subst_map_empty]
  | hins x v xs _ ih => rw [← insert_union_l,subst_map_subst,subst_map_subst,ih]

@[rocq_alias dimsum.examples.rec.subst_subst_map]
theorem subst_subst_map (x : Ident) (v : RecVal) (e : RecExpr) (xs : GMap Ident RecVal) :
    subst_map (xs ∪ₘ <[x := v]>∅) e = subst x v (subst_map xs e) := by
  rw [subst_map_subst_map,subst_map_subst,subst_map_empty]

@[rocq_alias dimsum.examples.rec.subst_subst_map_delete]
theorem subst_subst_map_delete (x : Ident) (v : RecVal) (e : RecExpr) (xs : GMap Ident RecVal) :
    subst_map (<[x := v]>xs) e = subst x v (subst_map (delete xs x) e) := by
  rw [← subst_subst_map,← insert_union_r _ _ _ _ (get?_delete_eq rfl),map_union_empty,insert_delete]

@[rocq_alias dimsum.examples.rec.subst_l_subst_map]
theorem subst_l_subst_map (xs : List Ident) (vs : List RecVal) (e : RecExpr)
    (h : xs.length = vs.length) :
    subst_l xs vs e = subst_map (ofList (xs.zip vs)) e := by
  induction xs generalizing vs e with
  | nil =>
    cases vs with
    | nil => exact (subst_map_empty _).symm
    | cons => contradiction
  | cons x xs ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      rw [subst_l,List.zip_cons_cons,ofList_cons,subst_map_subst,ih _ _ (Nat.succ.inj h)]

/-! ## Evaluation contexts (358–446) -/

@[rocq_alias dimsum.examples.rec.expr_ectx]
inductive ExprEctx where
  | BinOpLCtx (op : RecBinOp) (e₂ : RecExpr)
  | BinOpRCtx (v₁ : RecVal) (op : RecBinOp)
  | LoadCtx
  | StoreLCtx (e₂ : RecExpr)
  | StoreRCtx (v₁ : RecVal)
  | IfCtx (e₂ e₃ : RecExpr)
  | LetECtx (v : Ident) (e₂ : RecExpr)
  | CallLCtx (el : List RecExpr)
  | CallCtx (v : RecVal) (vl : List RecVal) (el : List RecExpr)
  | FreeACtx (ls : List (Loc × Int))
  | ReturnExtCtx (canReturnFurther : Bool)

attribute [rocq_alias dimsum.examples.rec.BinOpLCtx] ExprEctx.BinOpLCtx
attribute [rocq_alias dimsum.examples.rec.BinOpRCtx] ExprEctx.BinOpRCtx
attribute [rocq_alias dimsum.examples.rec.LoadCtx] ExprEctx.LoadCtx
attribute [rocq_alias dimsum.examples.rec.StoreLCtx] ExprEctx.StoreLCtx
attribute [rocq_alias dimsum.examples.rec.StoreRCtx] ExprEctx.StoreRCtx
attribute [rocq_alias dimsum.examples.rec.IfCtx] ExprEctx.IfCtx
attribute [rocq_alias dimsum.examples.rec.LetECtx] ExprEctx.LetECtx
attribute [rocq_alias dimsum.examples.rec.CallLCtx] ExprEctx.CallLCtx
attribute [rocq_alias dimsum.examples.rec.CallCtx] ExprEctx.CallCtx
attribute [rocq_alias dimsum.examples.rec.FreeACtx] ExprEctx.FreeACtx
attribute [rocq_alias dimsum.examples.rec.ReturnExtCtx] ExprEctx.ReturnExtCtx
export ExprEctx (BinOpLCtx BinOpRCtx LoadCtx StoreLCtx StoreRCtx IfCtx LetECtx CallLCtx CallCtx FreeACtx ReturnExtCtx)

@[rocq_alias dimsum.examples.rec.expr_fill_item]
def expr_fill_item (Ki : ExprEctx) (e : RecExpr) : RecExpr :=
  match Ki with
  | BinOpLCtx op e₂ => BinOp e op e₂
  | BinOpRCtx v₁ op => BinOp (Val v₁) op e
  | LoadCtx => Load e
  | StoreLCtx e₂ => Store e e₂
  | StoreRCtx v₁ => Store (Val v₁) e
  | IfCtx e₂ e₃ => If e e₂ e₃
  | LetECtx v e₂ => LetE v e e₂
  | CallLCtx el => Call e el
  | CallCtx v vl el => Call (Val v) (vl.map Val ++ e :: el)
  | FreeACtx ls => FreeA ls e
  | ReturnExtCtx b => ReturnExt b e

@[rocq_alias dimsum.examples.rec.expr_fill_item_inj]
instance expr_fill_item_inj (Ki : ExprEctx) : Inj Eq Eq (expr_fill_item Ki) where
  inj x y h := by cases Ki <;> simpa [expr_fill_item] using h

@[rocq_alias dimsum.examples.rec.list_expr_val_eq_inv]
theorem list_expr_val_eq_inv (vl₁ vl₂ : List RecVal) (e₁ e₂ : RecExpr) (el₁ el₂ : List RecExpr)
    (h₁ : to_val e₁ = none) (h₂ : to_val e₂ = none)
    (h : vl₁.map Val ++ e₁ :: el₁ = vl₂.map Val ++ e₂ :: el₂) :
    vl₁ = vl₂ ∧ e₁ = e₂ ∧ el₁ = el₂ := by
  induction vl₁ generalizing vl₂ with
  | nil =>
    cases vl₂ with
    | nil => exact ⟨rfl,List.cons.inj h⟩
    | cons => rw [(List.cons.inj h).1] at h₁; contradiction
  | cons x xs ih =>
    cases vl₂ with
    | nil => rw [← (List.cons.inj h).1] at h₂; contradiction
    | cons y ys =>
      obtain ⟨he,ht⟩ := List.cons.inj h
      obtain ⟨rfl,he'⟩ := ih ys ht
      exact ⟨congrArg (· :: xs) (RecExpr.Val.inj he),he'⟩

@[rocq_alias dimsum.examples.rec.list_expr_val_inv]
theorem list_expr_val_inv (vl₁ vl₂ : List RecVal) (e₂ : RecExpr) (el₂ : List RecExpr)
    (h : vl₁.map Val = vl₂.map Val ++ e₂ :: el₂) : (to_val e₂).isSome := by
  induction vl₁ generalizing vl₂ with
  | nil => cases vl₂ <;> contradiction
  | cons x xs ih =>
    cases vl₂ with
    | nil => rw [← (List.cons.inj h).1]; rfl
    | cons => exact ih _ (List.cons.inj h).2

@[rocq_alias dimsum.examples.rec.fill_item_val]
theorem fill_item_val (Ki : ExprEctx) (e : RecExpr)
    (h : (to_val (expr_fill_item Ki e)).isSome) : (to_val e).isSome := by
  cases Ki <;> contradiction

@[rocq_alias dimsum.examples.rec.expr_fill_item_no_val_inj]
theorem expr_fill_item_no_val_inj (Ki₁ Ki₂ : ExprEctx) (e₁ e₂ : RecExpr)
    (h₁ : to_val e₁ = none) (h₂ : to_val e₂ = none)
    (h : expr_fill_item Ki₁ e₁ = expr_fill_item Ki₂ e₂) : Ki₁ = Ki₂ := by
  cases Ki₁ <;> cases Ki₂ <;> simp [expr_fill_item] at h ⊢
  all_goals first | grind [to_val] | skip
  obtain ⟨rfl,h⟩ := h
  obtain ⟨rfl,rfl,rfl⟩ := list_expr_val_eq_inv _ _ _ _ _ _ h₁ h₂ h
  exact ⟨rfl,rfl,rfl⟩

@[rocq_alias dimsum.examples.rec.expr_fill]
def expr_fill (K : List ExprEctx) (e : RecExpr) : RecExpr :=
  K.foldl (flip expr_fill_item) e

@[rocq_alias dimsum.examples.rec.expr_fill_app]
theorem expr_fill_app (K₁ K₂ : List ExprEctx) (e : RecExpr) :
    expr_fill (K₂ ++ K₁) e = expr_fill K₁ (expr_fill K₂ e) := List.foldl_append

@[rocq_alias dimsum.examples.rec.fill_val]
theorem fill_val (K : List ExprEctx) (e : RecExpr) (h : (to_val (expr_fill K e)).isSome) :
    (to_val e).isSome := by
  induction K using FromMathlib.List.reverseRec with
  | nil => exact h
  | append_singleton K Ki ih =>
    rw [expr_fill_app] at h
    exact ih (fill_item_val Ki _ h)

@[rocq_alias dimsum.examples.rec.expr_fill_Waiting_inj]
theorem expr_fill_Waiting_inj (K₁ K₂ : List ExprEctx) (b₁ b₂ : Bool)
    (h : expr_fill K₁ (Waiting b₁) = expr_fill K₂ (Waiting b₂)) : K₁ = K₂ ∧ b₁ = b₂ := by
  have hn (K : List ExprEctx) (b : Bool) : to_val (expr_fill K (Waiting b)) = none := by
    apply Classical.byContradiction
    intro he
    have h' := fill_val K _ (Option.isSome_iff_ne_none.mpr he)
    contradiction
  induction K₁ using FromMathlib.List.reverseRec generalizing K₂ with
  | nil =>
    cases K₂ using FromMathlib.List.reverseCases with
    | nil => exact ⟨rfl,RecExpr.Waiting.inj h⟩
    | append_singleton K Ki => rw [expr_fill_app] at h; cases Ki <;> contradiction
  | append_singleton K₁ i ih =>
    rw [expr_fill_app] at h
    cases K₂ using FromMathlib.List.reverseCases with
    | nil => cases i <;> contradiction
    | append_singleton K₂ j =>
      rw [expr_fill_app] at h
      obtain rfl := expr_fill_item_no_val_inj i j _ _ (hn K₁ b₁) (hn K₂ b₂) h
      obtain ⟨rfl,rfl⟩ := ih K₂ (Inj.inj (f := expr_fill_item i) _ _ h)
      exact ⟨rfl,rfl⟩

/-! ## Static expressions (448–508) -/

@[rocq_alias dimsum.examples.rec.is_static_expr]
def is_static_expr (allowLoc : Bool) : RecExpr → Bool
  | Var _ => true
  | Val v => allowLoc || (match v with | ValLoc _ _ => false | _ => true)
  | BinOp e₁ _ e₂ | Store e₁ e₂ | LetE _ e₁ e₂ =>
    is_static_expr allowLoc e₁ && is_static_expr allowLoc e₂
  | Load e => is_static_expr allowLoc e
  | If e e₁ e₂ => is_static_expr allowLoc e && is_static_expr allowLoc e₁ && is_static_expr allowLoc e₂
  | Call e args => is_static_expr allowLoc e && allArgs args
  | AllocA _ e | FreeA _ e => allowLoc && is_static_expr allowLoc e
  | ReturnExt _ _ | Waiting _ => false
where
  allArgs : List RecExpr → Bool
    | [] => true
    | a :: rest => is_static_expr allowLoc a && allArgs rest

@[simp] theorem is_static_expr_allArgs (bl : Bool) (es : List RecExpr) :
    is_static_expr.allArgs bl es = es.all (is_static_expr bl) := by
  induction es with
  | nil => rfl
  | cons x xs ih => rw [is_static_expr.allArgs,List.all_cons,ih]

@[rocq_alias dimsum.examples.rec.is_static_expr_forallb]
theorem is_static_expr_forallb (vs : List RecVal) : (vs.map Val).all (is_static_expr true) := by
  simp [List.all_eq_true,is_static_expr]

@[rocq_alias dimsum.examples.rec.is_static_expr_subst]
theorem is_static_expr_subst (x : Ident) (v : RecVal) (e : RecExpr) :
    is_static_expr true e → is_static_expr true (subst x v e) := by
  induction e using expr_ind <;>
    simp only [subst,subst_mapArgs,is_static_expr,is_static_expr_allArgs,Bool.and_eq_true,List.all_eq_true]
  case var y => split <;> simp [is_static_expr]
  case letE y => split <;> grind
  case call e args ih ihs =>
    rintro ⟨he,ha⟩
    refine ⟨ih he,?_⟩
    intro y hy
    obtain ⟨a,h,rfl⟩ := List.mem_map.mp hy
    exact ihs a h (ha a h)
  all_goals grind

@[rocq_alias dimsum.examples.rec.is_static_expr_subst_l]
theorem is_static_expr_subst_l (xs : List Ident) (vs : List RecVal) (e : RecExpr) :
    is_static_expr true e → is_static_expr true (subst_l xs vs e) := by
  induction xs generalizing vs e with
  | nil => exact id
  | cons x xs ih =>
    cases vs with
    | nil => exact id
    | cons v vs => exact fun h => ih vs _ (is_static_expr_subst x v e h)

@[rocq_alias dimsum.examples.rec.is_static_expr_expr_fill]
theorem is_static_expr_expr_fill (bl : Bool) (K : List ExprEctx) (e : RecExpr) :
    is_static_expr bl (expr_fill K e) ↔
      is_static_expr bl (expr_fill K (Var [])) ∧ is_static_expr bl e := by
  induction K using FromMathlib.List.reverseRec with
  | nil => exact ⟨fun h => ⟨rfl,h⟩,And.right⟩
  | append_singleton K Ki ih =>
    rw [expr_fill_app,expr_fill_app]
    change is_static_expr bl (expr_fill_item Ki _) ↔ is_static_expr bl (expr_fill_item Ki _) ∧ _
    cases Ki <;> simp only [expr_fill_item,is_static_expr,is_static_expr_allArgs,
      List.all_append,List.all_cons,Bool.and_eq_true,ih] <;> grind

@[rocq_alias dimsum.examples.rec.is_static_expr_mono]
theorem is_static_expr_mono (e : RecExpr) : is_static_expr false e → is_static_expr true e := by
  induction e using expr_ind <;>
    simp only [is_static_expr,is_static_expr_allArgs,Bool.and_eq_true,List.all_eq_true]
  case call e args ih ihs => exact fun ⟨h,g⟩ => ⟨ih h,fun x hx => ihs x hx (g x hx)⟩
  all_goals grind

/-! ## Expression depth and function definitions (510–551) -/

@[rocq_alias dimsum.examples.rec.rec_expr_depth]
def rec_expr_depth : RecExpr → Nat
  | Var _ | Val _ | Waiting _ => 0
  | Load e | AllocA _ e | FreeA _ e | ReturnExt _ e => Nat.succ (rec_expr_depth e)
  | BinOp e₁ _ e₂ | Store e₁ e₂ | LetE _ e₁ e₂ =>
    Nat.succ (max (rec_expr_depth e₁) (rec_expr_depth e₂))
  | If e₁ e₂ e₃ => Nat.succ (max (max (rec_expr_depth e₁) (rec_expr_depth e₂)) (rec_expr_depth e₃))
  | Call e args => Nat.succ (max (rec_expr_depth e) (max_list (mapArgs args)))
where
  mapArgs : List RecExpr → List Nat
    | [] => []
    | e :: es => rec_expr_depth e :: mapArgs es

@[simp] theorem rec_expr_depth_mapArgs (es : List RecExpr) :
    rec_expr_depth.mapArgs es = es.map rec_expr_depth := by
  induction es with
  | nil => rfl
  | cons x xs ih => rw [rec_expr_depth.mapArgs,List.map_cons,ih]

@[rocq_alias dimsum.examples.rec.rec_expr_depth_ind]
theorem rec_expr_depth_ind (P : RecExpr → Prop)
    (ih : ∀ e, (∀ e', rec_expr_depth e' < rec_expr_depth e → P e') → P e) : ∀ e, P e := by
  intro e
  generalize he : rec_expr_depth e = n
  induction n using Nat.strongRecOn generalizing e with
  | ind n h => exact ih e fun e' lt => h _ (he ▸ lt) e' rfl

@[rocq_alias dimsum.examples.rec.rec_expr_depth_subst]
theorem rec_expr_depth_subst (x : Ident) (v : RecVal) (e : RecExpr) :
    rec_expr_depth (subst x v e) = rec_expr_depth e := by
  induction e using expr_ind <;>
    simp only [subst,subst_mapArgs,rec_expr_depth,rec_expr_depth_mapArgs,List.map_map, *]
  case var => split <;> rfl
  case letE _ _ _ _ ih => split <;> simp [ih]
  case call e args ih ihs =>
    rw [List.map_congr_left (f := rec_expr_depth ∘ subst x v) (g := rec_expr_depth) ihs]

@[rocq_alias dimsum.examples.rec.fndef]
structure FnDef where
  fd_args : List Ident
  fd_static_vars : List (Ident × Int)
  fd_vars : List (Ident × Int)
  fd_body : RecExpr
  fd_static : is_static_expr false fd_body

attribute [rocq_alias dimsum.examples.rec.fd_args] FnDef.fd_args
attribute [rocq_alias dimsum.examples.rec.fd_static_vars] FnDef.fd_static_vars
attribute [rocq_alias dimsum.examples.rec.fd_vars] FnDef.fd_vars
attribute [rocq_alias dimsum.examples.rec.fd_body] FnDef.fd_body
attribute [rocq_alias dimsum.examples.rec.fd_static] FnDef.fd_static
export FnDef (fd_args fd_static_vars fd_vars fd_body fd_static)

@[rocq_alias dimsum.examples.rec.fndef_eq]
theorem fndef_eq (fn₁ fn₂ : FnDef) :
    fn₁ = fn₂ ↔ fn₁.fd_args = fn₂.fd_args ∧ fn₁.fd_static_vars = fn₂.fd_static_vars ∧
      fn₁.fd_vars = fn₂.fd_vars ∧ fn₁.fd_body = fn₂.fd_body := by
  cases fn₁
  cases fn₂
  simp only [FnDef.mk.injEq]

end Rec

end DimSum.Examples
