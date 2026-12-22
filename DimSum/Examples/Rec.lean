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
import DimSum.Stdpp.Array
public import DimSum.Stdpp.Countable
public import DimSum.Stdpp.Union
public import DimSum.Stdpp.List
public import DimSum.Stdpp.Finite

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

attribute [rocq_alias dimsum.examples.rec.ProvBlock] Prov.ProvBlock
attribute [rocq_alias dimsum.examples.rec.ProvStatic] Prov.ProvStatic
export Prov (ProvBlock ProvStatic)

@[rocq_alias dimsum.examples.rec.loc]
abbrev Loc := Prov × Int

@[instance, rocq_alias dimsum.examples.rec.prov_eq_dec]
opaque prov_eq_dec : DecidableEq Prov := by
  intro x y
  cases x <;> cases y <;>
    simp only [reduceCtorEq,Prov.ProvBlock.injEq,Prov.ProvStatic.injEq] <;>
    infer_instance

@[instance, rocq_alias dimsum.examples.rec.prov_inhabited]
opaque prov_inhabited : Inhabited Prov := ⟨ProvBlock 0⟩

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
  generalize (Stdpp.elements s).length = n at hp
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
theorem offset_loc_0 (l : Loc) : l +ₗ 0 = l :=
  (loc_eq _ _).mpr ⟨rfl,Int.add_zero l.2⟩

@[rocq_alias dimsum.examples.rec.offset_loc_assoc]
theorem offset_loc_assoc (l : Loc) (n₁ n₂ : Int) : l +ₗ n₁ +ₗ n₂ = l +ₗ (n₁ + n₂) :=
  (loc_eq _ _).mpr ⟨rfl,Int.add_assoc l.2 n₁ n₂⟩

@[rocq_alias dimsum.examples.rec.offset_loc_inj_r]
instance offset_loc_inj_r (l : Loc) : Inj Eq Eq (fun i => l +ₗ i) where
  inj i j h := (Z_add_inj l.2).inj i j (Prod.mk.inj h).2

@[rocq_alias dimsum.examples.rec.offset_loc_inj_r2]
instance offset_loc_inj_r2 (l : Loc) (i : Int) : Inj Eq Eq (fun j => l +ₗ i +ₗ j) :=
  offset_loc_inj_r (l +ₗ i)

@[rocq_alias dimsum.examples.rec.offset_loc_S]
theorem offset_loc_S (l : Loc) (i : Nat) : l +ₗ (i + 1 : Nat) = l +ₗ 1 +ₗ i := by
  refine (loc_eq _ _).mpr ⟨rfl,?_⟩
  dsimp only [offset_loc]
  omega

@[rocq_alias dimsum.examples.rec.offset_loc_add_sub]
theorem offset_loc_add_sub (l : Loc) (i j : Int) (h : i = -j) : l +ₗ i +ₗ j = l := by
  refine (loc_eq _ _).mpr ⟨rfl,?_⟩
  dsimp only [offset_loc]
  omega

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

attribute [rocq_alias dimsum.examples.rec.Build_RecLabelParams] RecLabelParams.mk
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

attribute [rocq_alias dimsum.examples.rec.ValNum] RecVal.ValNum
attribute [rocq_alias dimsum.examples.rec.ValBool] RecVal.ValBool
attribute [rocq_alias dimsum.examples.rec.ValFn] RecVal.ValFn
attribute [rocq_alias dimsum.examples.rec.ValLoc] RecVal.ValLoc
export RecVal (ValNum ValBool ValFn ValLoc)

@[rocq_alias dimsum.examples.rec.val_inhabited]
instance val_inhabited : Inhabited RecVal := ⟨ValNum 0⟩
instance : Coe Int RecVal := ⟨ValNum⟩

@[instance, rocq_alias dimsum.examples.rec.val_eq_dec]
opaque val_eq_dec : DecidableEq RecVal := by
  intro x y
  cases x <;> cases y <;>
    simp only [reduceCtorEq,RecVal.ValNum.injEq,RecVal.ValBool.injEq,RecVal.ValFn.injEq,RecVal.ValLoc.injEq] <;>
    infer_instance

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

@[simp] theorem expr_fill_nil (e : RecExpr) : expr_fill [] e = e := rfl

@[simp] theorem expr_fill_cons (Ki : ExprEctx) (K : List ExprEctx) (e : RecExpr) :
    expr_fill (Ki :: K) e = expr_fill K (expr_fill_item Ki e) := rfl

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

attribute [rocq_alias dimsum.examples.rec.Build_fndef] FnDef.mk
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

/-! ## Heap states and provenances (553–625) -/

@[rocq_alias dimsum.examples.rec.heap_state]
structure HeapState where
  Heap ::
  h_heap : GMap Loc RecVal
  h_provs : GSet Prov
  heap_wf (l : Loc) : (h_heap !! l).isSome → l.1 ∈ h_provs

attribute [rocq_alias dimsum.examples.rec.Heap] HeapState.Heap
attribute [rocq_alias dimsum.examples.rec.h_heap] HeapState.h_heap
attribute [rocq_alias dimsum.examples.rec.h_provs] HeapState.h_provs
attribute [rocq_alias dimsum.examples.rec.heap_wf] HeapState.heap_wf
export HeapState (Heap h_heap h_provs heap_wf)

@[rocq_alias dimsum.examples.rec.heap_state_eq]
theorem heap_state_eq (h₁ h₂ : HeapState) : h₁ = h₂ ↔
    h₁.h_heap = h₂.h_heap ∧ h₁.h_provs = h₂.h_provs := by
  refine ⟨fun h => h ▸ ⟨rfl,rfl⟩,?_⟩
  rcases h₁ with ⟨m,p,w⟩
  rcases h₂ with ⟨m',p',w'⟩
  dsimp only
  rintro ⟨rfl,rfl⟩
  exact congrArg (Heap m p) (AxProofIrrelevance _ w w')

@[rocq_alias dimsum.examples.rec.h_used_blocks]
def h_used_blocks (h : HeapState) : GSet block_id := set_omap prov_to_block h.h_provs

@[rocq_alias dimsum.examples.rec.h_static_provs]
def h_static_provs (h : HeapState) : GSet Prov :=
  FiniteSet.filter (fun x => decide (is_ProvStatic x)) h.h_provs

@[rocq_alias dimsum.examples.rec.elem_of_h_static_provs]
theorem elem_of_h_static_provs (h : HeapState) (p : Prov) :
    p ∈ h_static_provs h ↔ is_ProvStatic p ∧ p ∈ h.h_provs := by
  rw [h_static_provs,FiniteSet.mem_filter,decide_eq_true_iff,and_comm]

@[rocq_alias dimsum.examples.rec.elem_of_h_provs]
theorem elem_of_h_provs (p : Prov) (h : HeapState) : p ∈ h.h_provs ↔
    p ∈ h_static_provs h ∨ ∃ b, p = ProvBlock b ∧ b ∈ h_used_blocks h := by
  simp only [elem_of_h_static_provs,h_used_blocks,elem_of_set_omap]
  constructor
  · intro hp
    cases p with
    | ProvStatic => exact .inl ⟨trivial,hp⟩
    | ProvBlock b => exact .inr ⟨b,rfl,_,hp,rfl⟩
  rintro (⟨_,hp⟩ | ⟨b,rfl,q,hq,he⟩)
  · exact hp
  cases q with
  | ProvStatic => contradiction
  | ProvBlock => cases he; exact hq

@[rocq_alias dimsum.examples.rec.h_provs_blocks]
theorem h_provs_blocks (b : block_id) (h : HeapState) : ProvBlock b ∈ h.h_provs ↔ b ∈ h_used_blocks h := by
  rw [h_used_blocks,elem_of_set_omap]
  refine ⟨fun hb => ⟨_,hb,rfl⟩,?_⟩
  rintro ⟨(_ | _),hp,he⟩
  · cases he; exact hp
  contradiction

@[rocq_alias dimsum.examples.rec.h_provs_static]
theorem h_provs_static (p : Prov) (h : HeapState) (hp : is_ProvStatic p) :
    p ∈ h.h_provs ↔ p ∈ h_static_provs h := by
  rw [elem_of_h_static_provs]
  exact ⟨fun hm => ⟨hp,hm⟩,And.right⟩

@[rocq_alias dimsum.examples.rec.subseteq_h_provs]
theorem subseteq_h_provs (s : GSet Prov) (h : HeapState) :
    s ⊆ h.h_provs ↔ (∀ b, ProvBlock b ∈ s → b ∈ h_used_blocks h) ∧
      (∀ f i, ProvStatic f i ∈ s → ProvStatic f i ∈ h_static_provs h) := by
  constructor
  · intro hs
    exact ⟨fun b hb => (h_provs_blocks b h).mp (hs _ hb),
      fun f i hp => (h_provs_static (ProvStatic f i) h trivial).mp (hs _ hp)⟩
  rintro ⟨hb,hs⟩ (b | ⟨f,i⟩) hp
  · exact (h_provs_blocks _ _).mpr (hb b hp)
  exact (h_provs_static (ProvStatic f i) h trivial).mpr (hs f i hp)

@[rocq_alias dimsum.examples.rec.lookup_heap_is_Some_elem_of_h_provs]
theorem lookup_heap_is_Some_elem_of_h_provs (l : Loc) (h : HeapState) :
    (h.h_heap !! l).isSome → l.1 ∈ h.h_provs := h.heap_wf l

@[rocq_alias dimsum.examples.rec.lookup_heap_Some_elem_of_h_provs]
theorem lookup_heap_Some_elem_of_h_provs (l : Loc) (h : HeapState) (v : RecVal)
    (hv : h.h_heap !! l = some v) : l.1 ∈ h.h_provs :=
  lookup_heap_is_Some_elem_of_h_provs l h (Option.isSome_of_eq_some hv)

@[rocq_alias dimsum.examples.rec.not_elem_of_h_provs_lookup_heap]
theorem not_elem_of_h_provs_lookup_heap (l : Loc) (h : HeapState) (hn : l.1 ∉ h.h_provs) :
    h.h_heap !! l = none := Option.not_isSome_iff_eq_none.mp (fun hm =>
  hn (lookup_heap_is_Some_elem_of_h_provs l h hm))

/-! ## Block projections (627–693) -/

@[rocq_alias dimsum.examples.rec.h_block]
def h_block (h : HeapState) (p : Prov) : GMap Int RecVal :=
  (map_curry h.h_heap : GMap Prov (GMap Int RecVal)) !!! p

@[rocq_alias dimsum.examples.rec.h_block_lookup]
theorem h_block_lookup (h : HeapState) (p : Prov) (z : Int) :
    h_block h p !! z = h.h_heap !! (p,z) :=
  lookup_total_gmap_curry (M := GMap Prov) (N := GMap Int) h.h_heap p z

@[rocq_alias dimsum.examples.rec.h_block_lookup2]
theorem h_block_lookup2 (h : HeapState) (l : Loc) :
    h.h_heap !! l = h_block h l.1 !! l.2 := (h_block_lookup h _ _).symm

theorem lookup_kmap_block (p : Prov) (b : GMap Int RecVal) (l : Loc) :
    (FiniteMap.kmap (Prod.mk p) b : GMap Loc RecVal) !! l =
      if p = l.1 then b !! l.2 else none := by
  apply Option.ext
  intro v
  rw [lookup_kmap_Some]
  rcases l with ⟨q,z⟩
  dsimp only
  by_cases h : p = q
  · subst q
    simp
  simp [h,Ne.symm h]

@[rocq_alias dimsum.examples.rec.h_heap_difference_block]
theorem h_heap_difference_block (h : HeapState) (p : Prov) :
    PartialMap.difference h.h_heap (FiniteMap.kmap (Prod.mk p) (h_block h p)) =
      PartialMap.filter (fun l _ => decide (l.1 ≠ p)) h.h_heap := by
  apply LawfulPartialMap.equiv_iff_eq.mp
  rintro ⟨q,z⟩
  erw [get?_difference (m₁ := h.h_heap),lookup_kmap_block,get?_filter]
  dsimp only
  by_cases he : p = q
  · subst q
    rw [h_block_lookup2 h (p,z)]
    cases h_block h p !! z <;> simp
  simp [he,Ne.symm he]

@[rocq_alias dimsum.examples.rec.h_block_dom_eq]
theorem h_block_dom_eq (h h' : HeapState) (p : Prov)
    (he : (FiniteMap.dom_set h.h_heap : GSet Loc) = FiniteMap.dom_set h'.h_heap) :
    (FiniteMap.dom_set (h_block h p) : GSet Int) = FiniteMap.dom_set (h_block h' p) := by
  apply LawfulSet.ext
  intro z
  rw [mem_dom_set,mem_dom_set,h_block_lookup,h_block_lookup,← mem_dom_set (S := GSet Loc),he,mem_dom_set]

@[rocq_alias dimsum.examples.rec.h_blocks]
def h_blocks (h : HeapState) : GMap Prov (GMap Int RecVal) :=
  FiniteMap.ofSetWith (h_block h) h.h_provs

@[rocq_alias dimsum.examples.rec.h_blocks_lookup_Some]
theorem h_blocks_lookup_Some (h : HeapState) (p : Prov) (b : GMap Int RecVal) :
    h_blocks h !! p = some b ↔ p ∈ h.h_provs ∧ b = h_block h p := by
  rw [h_blocks,lookup_set_to_map_Some,eq_comm (a := b)]

@[rocq_alias dimsum.examples.rec.h_blocks_lookup_is_Some]
theorem h_blocks_lookup_is_Some (h : HeapState) (p : Prov) :
    (h_blocks h !! p).isSome ↔ p ∈ h.h_provs := by
  simp only [Option.isSome_iff_exists,h_blocks_lookup_Some]
  exact ⟨fun ⟨_,hp,_⟩ => hp,fun hp => ⟨_,hp,rfl⟩⟩

@[rocq_alias dimsum.examples.rec.h_blocks_lookup_None]
theorem h_blocks_lookup_None (h : HeapState) (p : Prov) : h_blocks h !! p = none ↔ p ∉ h.h_provs := by
  simp only [← Option.not_isSome_iff_eq_none,Option.isSome_iff_exists,h_blocks_lookup_Some]
  exact not_congr ⟨fun ⟨_,hp,_⟩ => hp,fun hp => ⟨_,hp,rfl⟩⟩

@[rocq_alias dimsum.examples.rec.h_blocks_dom]
theorem h_blocks_dom (h : HeapState) : FiniteMap.dom_set (h_blocks h) = h.h_provs := by
  apply LawfulSet.ext
  intro p
  rw [mem_dom_set,h_blocks_lookup_is_Some]

@[rocq_alias dimsum.examples.rec.heap_state_blocks_eq]
theorem heap_state_blocks_eq (h₁ h₂ : HeapState) : h₁ = h₂ ↔ h_blocks h₁ = h_blocks h₂ := by
  refine ⟨congrArg h_blocks,fun he => (heap_state_eq h₁ h₂).mpr ⟨?_,?_⟩⟩
  · apply LawfulPartialMap.equiv_iff_eq.mp
    intro l
    apply Option.ext
    intro v
    have transport (h k : HeapState) (hk : h_blocks h = h_blocks k) (hv : h.h_heap !! l = some v) :
        k.h_heap !! l = some v := by
      have hb := (h_blocks_lookup_Some _ _ _).mpr ⟨lookup_heap_Some_elem_of_h_provs _ _ _ hv,rfl⟩
      rw [hk,h_blocks_lookup_Some] at hb
      rw [h_block_lookup2,← hb.2,← h_block_lookup2]
      exact hv
    exact ⟨transport _ _ he,transport _ _ he.symm⟩
  rw [← h_blocks_dom,← h_blocks_dom h₂,he]

/-! ## Zero-initialized blocks (696–758) -/

@[rocq_alias dimsum.examples.rec.zero_block]
def zero_block (n : Int) : GMap Int RecVal := FiniteMap.map_seqZ 0 (List.replicate n.toNat (ValNum 0))

@[rocq_alias dimsum.examples.rec.zero_block_lookup_None]
theorem zero_block_lookup_None (k i : Int) :
    zero_block k !! i = none ↔ ¬ (0 ≤ i ∧ i < k) := by
  rw [zero_block,lookup_map_seqZ_None,List.length_replicate]
  omega

@[rocq_alias dimsum.examples.rec.zero_block_lookup_Some]
theorem zero_block_lookup_Some (k i : Int) (x : RecVal) :
    zero_block k !! i = some x ↔ x = ValNum 0 ∧ 0 ≤ i ∧ i < k := by
  rw [zero_block,lookup_map_seqZ_Some,List.getElem?_replicate]
  split
  · rw [Option.some.injEq]
    grind
  grind

@[rocq_alias dimsum.examples.rec.zero_block_insert_zero]
theorem zero_block_insert_zero (k i : Int) (h : 0 ≤ i ∧ i < k) :
    <[i := ValNum 0]>(zero_block k) = zero_block k := by
  apply LawfulPartialMap.equiv_iff_eq.mp
  intro j
  by_cases he : i = j
  · subst j
    exact (get?_insert_eq rfl).trans ((zero_block_lookup_Some _ _ _).mpr ⟨rfl,h⟩).symm
  exact get?_insert_ne he

@[rocq_alias dimsum.examples.rec.zero_block_lookup_is_Some]
theorem zero_block_lookup_is_Some (i k : Int) : (zero_block k !! i).isSome ↔ 0 ≤ i ∧ i < k := by
  simp only [Option.isSome_iff_exists,zero_block_lookup_Some,exists_eq_left]

@[rocq_alias dimsum.examples.rec.elem_of_dom_zero_block]
theorem elem_of_dom_zero_block (i k : Int) :
    i ∈ (FiniteMap.dom_set (zero_block k) : GSet Int) ↔ 0 ≤ i ∧ i < k := by
  rw [mem_dom_set,zero_block_lookup_is_Some]

private theorem zeroKeys (sz : Int) :
    NoDupKeys ((seqZ 0 sz).map (fun x => (x,ValNum 0))) := by
  simp only [NoDupKeys,List.map_map,Function.comp_def,List.map_id_fun']
  apply List.nodup_iff_eq_of_getElem_eq.mpr
  intro i j hi hj he
  have hi' := ((lookup_seqZ _ _ _ _).mp (List.getElem?_eq_getElem hi)).1
  have hj' := ((lookup_seqZ _ _ _ _).mp (List.getElem?_eq_getElem hj)).1
  rw [hi',hj'] at he
  exact Int.ofNat_inj.mp ((Z_add_inj 0).inj _ _ he)

@[rocq_alias dimsum.examples.rec.zero_block_list]
theorem zero_block_list (sz : Int) :
    zero_block sz = ofList ((seqZ 0 sz).map fun x => (x,ValNum 0)) := by
  apply LawfulPartialMap.equiv_iff_eq.mp
  intro i
  apply Option.ext
  intro x
  rw [zero_block_lookup_Some,← mem_ofList (zeroKeys sz)]
  simp only [List.mem_map,elem_of_seqZ,Prod.mk.injEq,Int.zero_add]
  refine ⟨fun h => ⟨i,h.2,rfl,h.1.symm⟩,?_⟩
  rintro ⟨_,hi,rfl,rfl⟩
  exact ⟨rfl,hi⟩

omit params in
@[rocq_alias dimsum.examples.rec.map_seqZ_dom_eq]
theorem map_seqZ_dom_eq {A : Type u} (z : Int) (vs vs' : List A) (hl : vs.length = vs'.length) :
    (FiniteMap.dom_set (FiniteMap.map_seqZ z vs : GMap Int A) : GSet Int) =
      FiniteMap.dom_set (FiniteMap.map_seqZ z vs' : GMap Int A) := by
  induction vs generalizing z vs' with
  | nil =>
    cases vs' with
    | nil => rfl
    | cons => contradiction
  | cons x xs ih =>
    cases vs' with
    | nil => contradiction
    | cons y ys =>
      have he := ih (z+1) ys (Nat.succ.inj hl)
      apply LawfulSet.ext
      intro i
      rw [mem_dom_set,mem_dom_set,map_seqZ_cons,map_seqZ_cons,get?_insert,get?_insert]
      split
      · rfl
      rw [← mem_dom_set (S := GSet Int),he,mem_dom_set]

section Logic

open Iris Iris.BI Iris.BI.BIBase BigSepM BigSepL
local stepindex Nat
variable {PROP : Type _} [BI PROP]
local bi PROP

@[rocq_alias dimsum.examples.rec.big_sepM_zero_block]
theorem big_sepM_zero_block (n : Int) (Φ : Int → RecVal → PROP) :
    ([∗map] k ↦ y ∈ zero_block n, Φ k y) ⊣⊢ ([∗list] k ∈ seqZ 0 n, Φ k (ValNum 0)) := by
  rw [zero_block_list]
  refine BiEntails.trans (bigSepM_ofList (zeroKeys n)) ?_
  rw [bigSepL_map]
  exact .rfl

end Logic

/-! ## Live locations, freshness and value updates (761–868) -/

@[rocq_alias dimsum.examples.rec.heap_alive]
def heap_alive (h : HeapState) (l : Loc) : Prop := (h.h_heap !! l).isSome

@[rocq_alias dimsum.examples.rec.heap_range]
def heap_range (h : HeapState) (l : Loc) (a : Int) : Prop :=
  ∀ l' : Loc, l'.1 = l.1 → ((h.h_heap !! l').isSome ↔ l.2 ≤ l'.2 ∧ l'.2 < l.2 + a)

@[rocq_alias dimsum.examples.rec.heap_is_fresh]
def heap_is_fresh (h : HeapState) (l : Loc) : Prop :=
  l.1 ∉ h.h_provs ∧ l.2 = 0 ∧ is_ProvBlock l.1

@[rocq_alias dimsum.examples.rec.heap_fresh]
def heap_fresh (bs : GSet block_id) (h : HeapState) : Loc :=
  (ProvBlock (set_fresh (bs ∪ h_used_blocks h)),0)

@[rocq_alias dimsum.examples.rec.heap_fresh_is_fresh]
theorem heap_fresh_is_fresh (bs : GSet block_id) (h : HeapState) :
    heap_is_fresh h (heap_fresh bs h) := by
  refine ⟨?_,rfl,trivial⟩
  intro hp
  have hb := (h_provs_blocks _ h).mp hp
  exact Infinite.is_fresh _ (FiniteSet.mem_toList.mpr (LawfulSet.mem_union.mpr (.inr hb)))

@[rocq_alias dimsum.examples.rec.heap_fresh_not_in]
theorem heap_fresh_not_in (bs : GSet block_id) (h : HeapState) (b : block_id)
    (he : (heap_fresh bs h).1 = ProvBlock b) : b ∉ bs := by
  obtain rfl := Prov.ProvBlock.inj he
  intro hb
  exact Infinite.is_fresh _ (FiniteSet.mem_toList.mpr (LawfulSet.mem_union.mpr (.inl hb)))

attribute [irreducible] heap_fresh

@[rocq_alias dimsum.examples.rec.heap_empty]
instance heap_empty : EmptyCollection HeapState where
  emptyCollection := Heap ∅ ∅ (by intro l; rw [get?_empty]; simp)

@[rocq_alias dimsum.examples.rec.h_blocks_empty]
theorem h_blocks_empty : h_blocks ∅ = ∅ := by
  apply LawfulPartialMap.equiv_iff_eq.mp
  intro p
  rw [get?_empty,h_blocks_lookup_None]
  exact LawfulSet.mem_empty

@[rocq_alias dimsum.examples.rec.heap_update]
def heap_update (h : HeapState) (l : Loc) (v : RecVal) : HeapState :=
  Heap (alter (fun _ => v) l h.h_heap) h.h_provs
    (fun i hi => h.heap_wf i ((lookup_alter_is_Some _ _ _ _).mp hi))

@[rocq_alias dimsum.examples.rec.h_static_provs_heap_update]
theorem h_static_provs_heap_update (h : HeapState) (l : Loc) (v : RecVal) :
    h_static_provs (heap_update h l v) = h_static_provs h := rfl

@[rocq_alias dimsum.examples.rec.h_provs_heap_update]
theorem h_provs_heap_update (h : HeapState) (l : Loc) (v : RecVal) :
    (heap_update h l v).h_provs = h.h_provs := rfl

@[rocq_alias dimsum.examples.rec.heap_alive_update]
theorem heap_alive_update (h : HeapState) (l l' : Loc) (v : RecVal) :
    heap_alive h l → heap_alive (heap_update h l' v) l :=
  (lookup_alter_is_Some (fun _ => v) h.h_heap l' l).mpr

@[rocq_alias dimsum.examples.rec.h_block_heap_update]
theorem h_block_heap_update (h : HeapState) (l : Loc) (v : RecVal) (p : Prov) :
    h_block (heap_update h l v) p =
      if p = l.1 then alter (fun _ => v) l.2 (h_block h p) else h_block h p := by
  apply LawfulPartialMap.equiv_iff_eq.mp
  intro z
  rw [h_block_lookup]
  dsimp only [heap_update]
  rcases l with ⟨q,i⟩
  dsimp only
  by_cases hp : p = q
  · subst q
    rw [ite_eq_left rfl]
    by_cases hi : i = z
    · subst i
      rw [lookup_alter_eq,lookup_alter_eq,h_block_lookup]
    rw [lookup_alter_ne _ _ (by simp [hi]),lookup_alter_ne _ _ hi,h_block_lookup]
  rw [ite_eq_right hp,lookup_alter_ne _ _ (by simp [Ne.symm hp]),h_block_lookup]

private theorem h_blocks_alter (h h' : HeapState) (p : Prov) (f : GMap Int RecVal → GMap Int RecVal)
    (hp : h'.h_provs = h.h_provs)
    (he : ∀ q, h_block h' q = if q = p then f (h_block h q) else h_block h q) :
    h_blocks h' = alter f p (h_blocks h) := by
  apply LawfulPartialMap.equiv_iff_eq.mp
  intro q
  by_cases hq : p = q
  · subst q
    rw [lookup_alter_eq]
    apply Option.ext
    intro b
    simp only [h_blocks_lookup_Some,hp,he,ite_true,Option.map_eq_some_iff]
    grind
  rw [lookup_alter_ne _ _ hq]
  apply Option.ext
  intro b
  rw [h_blocks_lookup_Some,h_blocks_lookup_Some,hp,he,ite_eq_right (Ne.symm hq)]

@[rocq_alias dimsum.examples.rec.h_blocks_heap_update]
theorem h_blocks_heap_update (h : HeapState) (l : Loc) (v : RecVal) :
    h_blocks (heap_update h l v) = alter (fun b => alter (fun _ => v) l.2 b) l.1 (h_blocks h) :=
  h_blocks_alter _ _ _ _ rfl (h_block_heap_update h l v)

@[rocq_alias dimsum.examples.rec.heap_update_big]
def heap_update_big (h : HeapState) (m : GMap Loc RecVal) : HeapState :=
  Heap (map_union_weak m h.h_heap) h.h_provs (by
    intro l hl
    apply h.heap_wf
    rw [map_union_weak,get?_bindAlter] at hl
    cases he : h.h_heap !! l with
    | none => rw [he] at hl; contradiction
    | some => rfl)

@[rocq_alias dimsum.examples.rec.heap_update_big_empty]
theorem heap_update_big_empty (h : HeapState) : heap_update_big h ∅ = h :=
  (heap_state_eq _ _).mpr ⟨map_union_weak_empty _,rfl⟩

@[rocq_alias dimsum.examples.rec.heap_update_big_update]
theorem heap_update_big_update (h : HeapState) (l : Loc) (v : RecVal) (m : GMap Loc RecVal) :
    heap_update_big (heap_update h l v) m = heap_update_big h (m ∪ₘ <[l := v]>∅) := by
  refine (heap_state_eq _ _).mpr ⟨?_,rfl⟩
  apply LawfulPartialMap.equiv_iff_eq.mp
  intro i
  dsimp only [heap_update_big,heap_update,map_union_weak]
  rw [get?_bindAlter,get?_bindAlter,lookup_union]
  by_cases he : l = i
  · subst i
    rw [lookup_alter_eq,get?_insert_eq rfl]
    cases h.h_heap !! l <;> cases m !! l <;> rfl
  rw [lookup_alter_ne _ _ he,get?_insert_ne he,get?_empty]
  cases m !! i <;> rfl

/-! ## Replacing and allocating blocks (869–986) -/

theorem heap_filter_lookup (m : GMap Loc RecVal) (P : Prov → Prop) [DecidablePred P] (l : Loc) :
    PartialMap.filter (fun k _ => decide (P k.1)) m !! l = if P l.1 then m !! l else none := by
  by_cases hp : P l.1
  · rw [ite_eq_left hp]
    exact map_lookup_filter_true (fun a : Loc × RecVal => P a.1.1) m l (fun _ _ => hp)
  rw [get?_filter]
  cases m !! l <;> simp [hp]

@[rocq_alias dimsum.examples.rec.heap_update_block]
def heap_update_block (h : HeapState) (p : Prov) (b : GMap Int RecVal) : HeapState :=
  Heap (FiniteMap.kmap (Prod.mk p) b ∪ₘ PartialMap.filter (fun l _ => decide (l.1 ≠ p)) h.h_heap)
    ({p} ∪ h.h_provs) (by
      intro l
      rw [lookup_union_is_Some,lookup_kmap_block,heap_filter_lookup _ (· ≠ p),mem_union,mem_singleton]
      by_cases hp : p = l.1
      · exact fun _ => .inl hp.symm
      rw [ite_eq_right hp,ite_eq_left (Ne.symm hp)]
      rintro (he | hm)
      · contradiction
      exact .inr (h.heap_wf l hm))

@[rocq_alias dimsum.examples.rec.h_static_provs_update_block]
theorem h_static_provs_update_block (h : HeapState) (p : Prov) (b : GMap Int RecVal) (hp : p ∈ h.h_provs) :
    h_static_provs (heap_update_block h p b) = h_static_provs h := by
  apply LawfulSet.ext
  intro q
  simp only [elem_of_h_static_provs,heap_update_block,mem_union,mem_singleton]
  grind

@[rocq_alias dimsum.examples.rec.h_block_heap_update_block]
theorem h_block_heap_update_block (h : HeapState) (p : Prov) (b : GMap Int RecVal) (q : Prov) :
    h_block (heap_update_block h p b) q = if p = q then b else h_block h q := by
  apply LawfulPartialMap.equiv_iff_eq.mp
  intro z
  rw [h_block_lookup]
  dsimp only [heap_update_block]
  rw [lookup_union,lookup_kmap_block,heap_filter_lookup _ (· ≠ p)]
  by_cases he : p = q
  · subst q
    simp
  simp [he,Ne.symm he,h_block_lookup]

private theorem h_blocks_put (h h' : HeapState) (p : Prov) (b : GMap Int RecVal)
    (hp : ∀ q, q ∈ h'.h_provs ↔ q = p ∨ q ∈ h.h_provs)
    (he : ∀ q, h_block h' q = if p = q then b else h_block h q) :
    h_blocks h' = <[p := b]>(h_blocks h) := by
  apply LawfulPartialMap.equiv_iff_eq.mp
  intro q
  by_cases hq : p = q
  · subst q
    rw [get?_insert_eq rfl,h_blocks_lookup_Some,he,ite_eq_left rfl]
    exact ⟨(hp p).mpr (.inl rfl),rfl⟩
  rw [get?_insert_ne hq]
  apply Option.ext
  intro x
  rw [h_blocks_lookup_Some,h_blocks_lookup_Some,hp,he,ite_eq_right hq,or_iff_right (Ne.symm hq)]

@[rocq_alias dimsum.examples.rec.h_blocks_heap_update_block]
theorem h_blocks_heap_update_block (h : HeapState) (p : Prov) (b : GMap Int RecVal) :
    h_blocks (heap_update_block h p b) = <[p := b]>(h_blocks h) := by
  apply h_blocks_put _ _ _ _ _ (h_block_heap_update_block h p b)
  intro q
  simp only [heap_update_block,mem_union,mem_singleton]

@[rocq_alias dimsum.examples.rec.heap_alloc_h]
def heap_alloc_h (m : GMap Loc RecVal) (p : Prov) (n : Int) : GMap Loc RecVal :=
  FiniteMap.kmap (Prod.mk p) (zero_block n) ∪ₘ m

@[rocq_alias dimsum.examples.rec.heap_alloc_h_lookup]
theorem heap_alloc_h_lookup (m : GMap Loc RecVal) (n : Int) (p : Prov) (l : Loc)
    (he : p = l.1) (hi : 0 ≤ l.2 ∧ l.2 < n) : heap_alloc_h m p n !! l = some (ValNum 0) := by
  rw [heap_alloc_h,lookup_union_Some_raw,lookup_kmap_block,ite_eq_left he]
  exact .inl ((zero_block_lookup_Some _ _ _).mpr ⟨rfl,hi⟩)

@[rocq_alias dimsum.examples.rec.heap_alloc_h_is_Some]
theorem heap_alloc_h_is_Some (m : GMap Loc RecVal) (p : Prov) (n : Int) (l : Loc) :
    (heap_alloc_h m p n !! l).isSome ↔ (m !! l).isSome ∨ l.1 = p ∧ 0 ≤ l.2 ∧ l.2 < n := by
  rw [heap_alloc_h,lookup_union_is_Some,lookup_kmap_block,or_comm]
  by_cases he : p = l.1
  · rw [ite_eq_left he,← mem_dom_set (S := GSet Int),elem_of_dom_zero_block,he,and_iff_right rfl]
  simp [he,Ne.symm he]

attribute [irreducible] heap_alloc_h

@[rocq_alias dimsum.examples.rec.heap_alloc]
def heap_alloc (h : HeapState) (l : Loc) (n : Int) : HeapState :=
  Heap (heap_alloc_h h.h_heap l.1 n) ({l.1} ∪ h.h_provs) (by
    intro k
    rw [heap_alloc_h_is_Some,mem_union,mem_singleton]
    exact fun hm => hm.elim (fun he => .inr (h.heap_wf k he)) (fun he => .inl he.1))

@[rocq_alias dimsum.examples.rec.h_static_provs_heap_alloc]
theorem h_static_provs_heap_alloc (h : HeapState) (l : Loc) (n : Int) (hb : is_ProvBlock l.1) :
    h_static_provs (heap_alloc h l n) = h_static_provs h := by
  apply LawfulSet.ext
  intro p
  simp only [elem_of_h_static_provs,heap_alloc,mem_union,mem_singleton]
  constructor
  · rintro ⟨hs,rfl | hp⟩
    · cases hp' : l.1 <;> simp [hp',is_ProvBlock,is_ProvStatic] at hb hs
    exact ⟨hs,hp⟩
  exact fun ⟨hs,hp⟩ => ⟨hs,.inr hp⟩

@[rocq_alias dimsum.examples.rec.h_provs_heap_alloc]
theorem h_provs_heap_alloc (h : HeapState) (l : Loc) (n : Int) :
    (heap_alloc h l n).h_provs = {l.1} ∪ h.h_provs := rfl

@[rocq_alias dimsum.examples.rec.heap_alive_alloc]
theorem heap_alive_alloc (h : HeapState) (l l' : Loc) (n : Int) (he : l.1 = l'.1)
    (hi : 0 ≤ l.2 ∧ l.2 < n) : heap_alive (heap_alloc h l' n) l :=
  (heap_alloc_h_is_Some _ _ _ _).mpr (.inr ⟨he,hi⟩)

@[rocq_alias dimsum.examples.rec.h_block_heap_alloc]
theorem h_block_heap_alloc (h : HeapState) (l : Loc) (n : Int) (hf : heap_is_fresh h l) :
    h_block (heap_alloc h l n) l.1 = zero_block n := by
  apply LawfulPartialMap.equiv_iff_eq.mp
  intro i
  erw [h_block,lookup_total_gmap_curry]
  dsimp only [heap_alloc]
  unfold heap_alloc_h
  rw [lookup_union_l,lookup_kmap_block,ite_eq_left rfl]
  exact Option.not_isSome_iff_eq_none.mp fun hi =>
    hf.1 (lookup_heap_is_Some_elem_of_h_provs (l.1,i) h hi)

@[rocq_alias dimsum.examples.rec.h_block_heap_alloc_ne]
theorem h_block_heap_alloc_ne (h : HeapState) (l : Loc) (n : Int) (p : Prov) (hp : l.1 ≠ p) :
    h_block (heap_alloc h l n) p = h_block h p := by
  apply LawfulPartialMap.equiv_iff_eq.mp
  intro i
  erw [h_block,h_block,lookup_total_gmap_curry,lookup_total_gmap_curry]
  dsimp only [heap_alloc]
  unfold heap_alloc_h
  rw [lookup_union_r]
  exact (lookup_kmap_None _ _ _).mpr fun _ e => (hp (Prod.mk.inj e.symm).1).elim

@[rocq_alias dimsum.examples.rec.h_blocks_heap_alloc]
theorem h_blocks_heap_alloc (h : HeapState) (l : Loc) (n : Int) (hf : heap_is_fresh h l) :
    h_blocks (heap_alloc h l n) = <[l.1 := zero_block n]>(h_blocks h) := by
  apply h_blocks_put
  · intro q
    rw [h_provs_heap_alloc,mem_union,mem_singleton]
  intro q
  split
  · subst q
    exact h_block_heap_alloc h l n hf
  exact h_block_heap_alloc_ne h l n q (by assumption)

/-! ## Adding and removing cells and provenances (988–1132) -/

@[rocq_alias dimsum.examples.rec.heap_alloc_loc]
def heap_alloc_loc (h : HeapState) (l : Loc) (v : RecVal) (hp : l.1 ∈ h.h_provs) : HeapState :=
  Heap (<[l := v]>h.h_heap) h.h_provs (by
    intro i
    by_cases he : l = i
    · subst i; exact fun _ => hp
    rw [get?_insert_ne he]
    exact h.heap_wf i)

@[rocq_alias dimsum.examples.rec.h_block_heap_alloc_loc]
theorem h_block_heap_alloc_loc (h : HeapState) (p : Prov) (l : Loc) (v : RecVal) (hp : l.1 ∈ h.h_provs) :
    h_block (heap_alloc_loc h l v hp) p =
      if p = l.1 then <[l.2 := v]>(h_block h p) else h_block h p := by
  apply LawfulPartialMap.equiv_iff_eq.mp
  intro i
  erw [h_block,lookup_total_gmap_curry]
  rcases l with ⟨q,j⟩
  by_cases he : p = q
  · subst q
    simp [heap_alloc_loc,get?_insert,h_block_lookup]
  simp [heap_alloc_loc,get?_insert,h_block_lookup,he,Ne.symm he]

private theorem h_blocks_replace (h h' : HeapState) (p : Prov) (b : GMap Int RecVal)
    (hm : p ∈ h.h_provs) (hp : h'.h_provs = h.h_provs)
    (he : ∀ q, h_block h' q = if q = p then b else h_block h q) :
    h_blocks h' = <[p := b]>(h_blocks h) := by
  apply h_blocks_put
  · intro q
    rw [hp]
    exact ⟨Or.inr,fun hq => hq.elim (fun h => h ▸ hm) id⟩
  intro q
  rw [he]
  by_cases hq : p = q <;> simp [hq,Ne.symm]

@[rocq_alias dimsum.examples.rec.h_blocks_heap_alloc_loc]
theorem h_blocks_heap_alloc_loc (h : HeapState) (l : Loc) (v : RecVal) (b : GMap Int RecVal)
    (hp : l.1 ∈ h.h_provs) (hb : h_blocks h !! l.1 = some b) :
    h_blocks (heap_alloc_loc h l v hp) = <[l.1 := <[l.2 := v]>b]>(h_blocks h) := by
  rw [(h_blocks_lookup_Some _ _ _).mp hb |>.2]
  apply h_blocks_replace h (heap_alloc_loc h l v hp) _ _ hp rfl
  intro q
  rw [h_block_heap_alloc_loc]
  split <;> grind

@[rocq_alias dimsum.examples.rec.heap_add_blocks]
def heap_add_blocks (h : HeapState) (blocks : GSet block_id) : HeapState :=
  Heap h.h_heap (FiniteSet.map ProvBlock blocks ∪ h.h_provs)
    (fun l hl => mem_union.mpr (.inr (h.heap_wf l hl)))

@[rocq_alias dimsum.examples.rec.h_static_provs_heap_add_blocks]
theorem h_static_provs_heap_add_blocks (h : HeapState) (ps : GSet block_id) :
    h_static_provs (heap_add_blocks h ps) = h_static_provs h := by
  apply LawfulSet.ext
  intro p
  simp only [elem_of_h_static_provs,heap_add_blocks,mem_union,FiniteSet.mem_map]
  cases p <;> simp [is_ProvStatic]

theorem heap_filter_wf (h : HeapState) (P : Prov → Prop) [DecidablePred P] (l : Loc)
    (hl : (PartialMap.filter (fun k _ => decide (P k.1)) h.h_heap !! l).isSome) :
    l.1 ∈ h.h_provs ∧ P l.1 := by
  rw [heap_filter_lookup _ P] at hl
  split at hl
  · exact ⟨h.heap_wf _ hl,by assumption⟩
  contradiction

@[rocq_alias dimsum.examples.rec.heap_free]
def heap_free (h : HeapState) (l : Loc) : HeapState :=
  Heap (PartialMap.filter (fun k _ => decide (k.1 ≠ l.1)) h.h_heap) h.h_provs
    (by
      intro i hi
      rw [heap_filter_lookup _ (· ≠ l.1)] at hi
      split at hi
      · exact h.heap_wf i hi
      contradiction)

@[rocq_alias dimsum.examples.rec.h_static_provs_heap_free]
theorem h_static_provs_heap_free (h : HeapState) (l : Loc) :
    h_static_provs (heap_free h l) = h_static_provs h := rfl

@[rocq_alias dimsum.examples.rec.h_provs_heap_free]
theorem h_provs_heap_free (h : HeapState) (l : Loc) : (heap_free h l).h_provs = h.h_provs := rfl

@[rocq_alias dimsum.examples.rec.heap_free_update]
theorem heap_free_update (h : HeapState) (l l' : Loc) (v : RecVal) (he : l'.1 = l.1) :
    heap_free (heap_update h l' v) l = heap_free h l := by
  refine (heap_state_eq _ _).mpr ⟨?_,rfl⟩
  apply LawfulPartialMap.equiv_iff_eq.mp
  intro i
  dsimp only [heap_free,heap_update]
  rw [heap_filter_lookup _ (· ≠ l.1),heap_filter_lookup _ (· ≠ l.1)]
  split
  · rw [lookup_alter_ne _ _ (by grind)]
  rfl

@[rocq_alias dimsum.examples.rec.h_block_free]
theorem h_block_free (h : HeapState) (l : Loc) (p : Prov) :
    h_block (heap_free h l) p = if p = l.1 then ∅ else h_block h p := by
  apply LawfulPartialMap.equiv_iff_eq.mp
  intro i
  erw [h_block,lookup_total_gmap_curry]
  dsimp only [heap_free]
  rw [heap_filter_lookup _ (· ≠ l.1)]
  by_cases hp : p = l.1 <;> simp [hp,get?_empty,h_block_lookup]

@[rocq_alias dimsum.examples.rec.h_blocks_free]
theorem h_blocks_free (h : HeapState) (l : Loc) :
    h_blocks (heap_free h l) = alter (fun _ => ∅) l.1 (h_blocks h) :=
  h_blocks_alter _ _ _ _ rfl (h_block_free h l)

@[rocq_alias dimsum.examples.rec.heap_remove_loc]
def heap_remove_loc (h : HeapState) (l : Loc) : HeapState :=
  Heap (delete h.h_heap l) h.h_provs (by
    intro i
    by_cases he : l = i
    · rw [get?_delete_eq he]; simp
    rw [get?_delete_ne he]
    exact h.heap_wf i)

@[rocq_alias dimsum.examples.rec.h_block_heap_remove_loc]
theorem h_block_heap_remove_loc (h : HeapState) (p : Prov) (l : Loc) :
    h_block (heap_remove_loc h l) p = if p = l.1 then delete (h_block h p) l.2 else h_block h p := by
  apply LawfulPartialMap.equiv_iff_eq.mp
  intro i
  erw [h_block,lookup_total_gmap_curry]
  rcases l with ⟨q,j⟩
  by_cases he : p = q
  · subst q
    simp [heap_remove_loc,get?_delete,h_block_lookup]
  simp [heap_remove_loc,get?_delete,h_block_lookup,he,Ne.symm he]

@[rocq_alias dimsum.examples.rec.h_blocks_heap_remove_loc]
theorem h_blocks_heap_remove_loc (h : HeapState) (l : Loc) (b : GMap Int RecVal)
    (hb : h_blocks h !! l.1 = some b) :
    h_blocks (heap_remove_loc h l) = <[l.1 := delete b l.2]>(h_blocks h) := by
  obtain ⟨hm,rfl⟩ := (h_blocks_lookup_Some _ _ _).mp hb
  apply h_blocks_replace h (heap_remove_loc h l) _ _ hm rfl
  intro q
  rw [h_block_heap_remove_loc]
  split <;> grind

@[rocq_alias dimsum.examples.rec.heap_remove_prov]
def heap_remove_prov (h : HeapState) (p : Prov) : HeapState :=
  Heap (PartialMap.filter (fun l _ => decide (l.1 ≠ p)) h.h_heap) (h.h_provs \ {p}) (by
    intro l hl
    rw [mem_diff,mem_singleton]
    exact heap_filter_wf h (· ≠ p) l hl)

@[rocq_alias dimsum.examples.rec.h_block_remove_prov]
theorem h_block_remove_prov (h : HeapState) (p p' : Prov) :
    h_block (heap_remove_prov h p') p = if p = p' then ∅ else h_block h p := by
  apply LawfulPartialMap.equiv_iff_eq.mp
  intro i
  erw [h_block,lookup_total_gmap_curry]
  dsimp only [heap_remove_prov]
  rw [heap_filter_lookup _ (· ≠ p')]
  by_cases hp : p = p' <;> simp [hp,get?_empty,h_block_lookup]

@[rocq_alias dimsum.examples.rec.h_blocks_heap_remove_prov]
theorem h_blocks_heap_remove_prov (h : HeapState) (p : Prov) :
    h_blocks (heap_remove_prov h p) = delete (h_blocks h) p := by
  apply LawfulPartialMap.equiv_iff_eq.mp
  intro q
  apply Option.ext
  intro b
  rw [h_blocks_lookup_Some,get?_delete_some_iff,h_blocks_lookup_Some,h_block_remove_prov]
  simp only [heap_remove_prov,mem_diff,mem_singleton]
  grind

/-! ## Merge, restriction and reconstruction (1133–1259) -/

@[rocq_alias dimsum.examples.rec.heap_merge]
def heap_merge (h₁ h₂ : HeapState) : HeapState :=
  Heap (h₁.h_heap ∪ₘ h₂.h_heap) (h₁.h_provs ∪ h₂.h_provs) (by
    intro l
    rw [lookup_union_is_Some,mem_union]
    exact Or.imp (h₁.heap_wf l) (h₂.heap_wf l))

@[rocq_alias dimsum.examples.rec.h_static_provs_heap_merge]
theorem h_static_provs_heap_merge (h₁ h₂ : HeapState) :
    h_static_provs (heap_merge h₁ h₂) = h_static_provs h₁ ∪ h_static_provs h₂ := by
  apply LawfulSet.ext
  intro p
  simp only [elem_of_h_static_provs,heap_merge,mem_union]
  grind

@[rocq_alias dimsum.examples.rec.h_provs_heap_merge]
theorem h_provs_heap_merge (h₁ h₂ : HeapState) :
    (heap_merge h₁ h₂).h_provs = h₁.h_provs ∪ h₂.h_provs := rfl

@[rocq_alias dimsum.examples.rec.heap_merge_left_id]
instance heap_merge_left_id : Std.LawfulLeftIdentity heap_merge ∅ where
  left_id _ := (heap_state_eq _ _).mpr ⟨map_empty_union _,LawfulSet.union_empty_left⟩

@[rocq_alias dimsum.examples.rec.heap_merge_right_id]
instance heap_merge_right_id : Std.LawfulRightIdentity heap_merge ∅ where
  right_id _ := (heap_state_eq _ _).mpr ⟨map_union_empty _,LawfulSet.union_empty_right⟩

@[rocq_alias dimsum.examples.rec.heap_merge_assoc]
instance heap_merge_assoc : Std.Associative heap_merge where
  assoc _ _ _ := (heap_state_eq _ _).mpr ⟨(map_union_assoc _ _ _).symm,LawfulSet.union_assoc.symm⟩

@[rocq_alias dimsum.examples.rec.h_block_heap_merge]
theorem h_block_heap_merge (h₁ h₂ : HeapState) (p : Prov) (hd : h₁.h_provs ## h₂.h_provs) :
    h_block (heap_merge h₁ h₂) p = if p ∈ h₁.h_provs then h_block h₁ p else h_block h₂ p := by
  have hd' : h₁.h_heap ##ₘ h₂.h_heap := by
    intro l hl
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp hl.1
    obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp hl.2
    exact hd l.1 ⟨lookup_heap_Some_elem_of_h_provs l h₁ x hx,lookup_heap_Some_elem_of_h_provs l h₂ y hy⟩
  apply LawfulPartialMap.equiv_iff_eq.mp
  intro z
  apply Option.ext
  intro v
  rw [h_block_lookup]
  dsimp only [heap_merge]
  rw [lookup_union_Some _ _ _ _ hd']
  split
  · rename_i hp
    rw [h_block_lookup,or_iff_left]
    exact fun hv => hd p ⟨hp,lookup_heap_Some_elem_of_h_provs _ h₂ v hv⟩
  · rename_i hp
    rw [h_block_lookup,or_iff_right]
    exact fun hv => hp (lookup_heap_Some_elem_of_h_provs _ h₁ v hv)

@[rocq_alias dimsum.examples.rec.h_blocks_heap_merge]
theorem h_blocks_heap_merge (h₁ h₂ : HeapState) (hd : h₁.h_provs ## h₂.h_provs) :
    h_blocks (heap_merge h₁ h₂) = h_blocks h₁ ∪ₘ h_blocks h₂ := by
  have hd' : h_blocks h₁ ##ₘ h_blocks h₂ := by
    intro p
    rw [← mem_dom_set (S := GSet Prov),← mem_dom_set (S := GSet Prov),h_blocks_dom,h_blocks_dom]
    exact hd p
  apply LawfulPartialMap.equiv_iff_eq.mp
  intro p
  apply Option.ext
  intro b
  rw [h_blocks_lookup_Some,h_provs_heap_merge,h_block_heap_merge _ _ _ hd,mem_union,
    lookup_union_Some _ _ _ _ hd',h_blocks_lookup_Some,h_blocks_lookup_Some]
  specialize hd p
  split <;> grind

@[rocq_alias dimsum.examples.rec.heap_restrict]
def heap_restrict (h : HeapState) (P : Prov → Prop) [DecidablePred P] : HeapState :=
  Heap (PartialMap.filter (fun l _ => decide (P l.1)) h.h_heap) h.h_provs
    (fun l hl => (heap_filter_wf h P l hl).1)

@[rocq_alias dimsum.examples.rec.h_static_provs_heap_restrict]
theorem h_static_provs_heap_restrict (h : HeapState) (P : Prov → Prop) [DecidablePred P] :
    h_static_provs (heap_restrict h P) = h_static_provs h := rfl

@[rocq_alias dimsum.examples.rec.h_provs_heap_restrict]
theorem h_provs_heap_restrict (h : HeapState) (P : Prov → Prop) [DecidablePred P] :
    (heap_restrict h P).h_provs = h.h_provs := rfl

@[rocq_alias dimsum.examples.rec.heap_from_blocks]
def heap_from_blocks (bs : GMap Prov (GMap Int RecVal)) : HeapState :=
  Heap (map_uncurry bs) (FiniteMap.dom_set bs) (by
    rintro ⟨p,z⟩
    rw [lookup_map_uncurry,mem_dom_set]
    dsimp only
    cases bs !! p <;> simp)

@[rocq_alias dimsum.examples.rec.h_static_provs_heap_from_blocks]
theorem h_static_provs_heap_from_blocks (bs : GMap Prov (GMap Int RecVal)) :
    h_static_provs (heap_from_blocks bs) =
      FiniteSet.filter (fun p => decide (is_ProvStatic p)) (FiniteMap.dom_set bs) := rfl

@[rocq_alias dimsum.examples.rec.h_provs_heap_from_blocks]
theorem h_provs_heap_from_blocks (bs : GMap Prov (GMap Int RecVal)) :
    (heap_from_blocks bs).h_provs = FiniteMap.dom_set bs := rfl

@[rocq_alias dimsum.examples.rec.heap_from_blocks_empty]
theorem heap_from_blocks_empty : heap_from_blocks ∅ = ∅ := by
  refine (heap_state_eq _ _).mpr ⟨?_,?_⟩
  · apply LawfulPartialMap.equiv_iff_eq.mp
    rintro ⟨p,z⟩
    change (map_uncurry (∅ : GMap Prov (GMap Int RecVal)) : GMap Loc RecVal) !! (p,z) =
      (∅ : GMap Loc RecVal) !! (p,z)
    rw [lookup_map_uncurry,get?_empty,get?_empty]
    rfl
  apply LawfulSet.ext
  intro p
  rw [h_provs_heap_from_blocks,mem_dom_set,get?_empty]
  exact iff_of_false (by simp) mem_empty

@[rocq_alias dimsum.examples.rec.heap_from_blocks_insert]
theorem heap_from_blocks_insert (p : Prov) (b : GMap Int RecVal) (bs : GMap Prov (GMap Int RecVal))
    (hp : bs !! p = none) :
    heap_from_blocks (<[p := b]>bs) =
      heap_merge (heap_from_blocks (<[p := b]>∅)) (heap_from_blocks bs) := by
  refine (heap_state_eq _ _).mpr ⟨?_,?_⟩
  · apply LawfulPartialMap.equiv_iff_eq.mp
    rintro ⟨q,z⟩
    dsimp only [heap_from_blocks,heap_merge]
    rw [lookup_union,lookup_map_uncurry,lookup_map_uncurry,lookup_map_uncurry]
    by_cases he : p = q
    · subst q
      rw [get?_insert_eq rfl,get?_insert_eq rfl,hp,Option.bind_some]
      cases b !! z <;> rfl
    rw [get?_insert_ne he,get?_insert_ne he,get?_empty]
    rfl
  apply LawfulSet.ext
  intro q
  simp only [h_provs_heap_merge,h_provs_heap_from_blocks,mem_union,mem_dom_set,get?_insert,get?_empty]
  split <;> simp

@[rocq_alias dimsum.examples.rec.h_block_heap_from_blocks]
theorem h_block_heap_from_blocks (bs : GMap Prov (GMap Int RecVal)) (p : Prov) :
    h_block (heap_from_blocks bs) p = bs !!! p := by
  apply LawfulPartialMap.equiv_iff_eq.mp
  intro z
  rw [h_block_lookup]
  dsimp only [heap_from_blocks,getD]
  rw [lookup_map_uncurry]
  cases bs !! p with
  | none => exact (get?_empty z).symm
  | some => rfl

@[rocq_alias dimsum.examples.rec.h_blocks_heap_from_blocks]
theorem h_blocks_heap_from_blocks (bs : GMap Prov (GMap Int RecVal)) :
    h_blocks (heap_from_blocks bs) = bs := by
  apply LawfulPartialMap.equiv_iff_eq.mp
  intro p
  apply Option.ext
  intro b
  rw [h_blocks_lookup_Some,h_provs_heap_from_blocks,mem_dom_set,h_block_heap_from_blocks,getD]
  cases bs !! p <;> simp [eq_comm]

@[rocq_alias dimsum.examples.rec.heap_from_blocks_h_blocks]
theorem heap_from_blocks_h_blocks (h : HeapState) : heap_from_blocks (h_blocks h) = h :=
  (heap_state_blocks_eq _ _).mpr (h_blocks_heap_from_blocks _)

private theorem singleton_prov (p q : Prov) (b : GMap Int RecVal) :
    q ∈ (heap_from_blocks (<[p := b]>∅)).h_provs ↔ p = q := by
  rw [h_provs_heap_from_blocks,mem_dom_set,get?_insert,get?_empty]
  split <;> simp [*]

@[rocq_alias dimsum.examples.rec.h_block_heap_merge_block]
theorem h_block_heap_merge_block (p q : Prov) (b : GMap Int RecVal) (h : HeapState) (hp : p ∉ h.h_provs) :
    h_block (heap_merge (heap_from_blocks (<[p := b]>∅)) h) q = if p = q then b else h_block h q := by
  have hd : (heap_from_blocks (<[p := b]>∅)).h_provs ## h.h_provs := by
    intro i hi
    obtain rfl := (singleton_prov _ _ _).mp hi.1
    exact hp hi.2
  rw [h_block_heap_merge _ _ _ hd]
  by_cases he : p = q
  · subst q
    rw [ite_eq_left ((singleton_prov p p b).mpr rfl),ite_eq_left rfl,h_block_heap_from_blocks,
      getD,get?_insert_eq rfl]
    rfl
  rw [ite_eq_right (mt (singleton_prov p q b).mp he),ite_eq_right he]

@[rocq_alias dimsum.examples.rec.h_blocks_heap_merge_block]
theorem h_blocks_heap_merge_block (p : Prov) (b : GMap Int RecVal) (h : HeapState) (hp : p ∉ h.h_provs) :
    h_blocks (heap_merge (heap_from_blocks (<[p := b]>∅)) h) = <[p := b]>(h_blocks h) := by
  apply h_blocks_put
  · intro q
    rw [h_provs_heap_merge,mem_union,singleton_prov,eq_comm (a := q)]
  exact fun q => h_block_heap_merge_block p q b h hp

/-! ## Allocation lists and heap ranges (1261–1402) -/

@[rocq_alias dimsum.examples.rec.heap_fresh_list]
def heap_fresh_list : List Int → GSet block_id → HeapState → List Loc
  | [], _, _ => []
  | x::xs, bs, h =>
    let l := heap_fresh bs h
    l :: heap_fresh_list xs bs (heap_alloc h l x)

@[rocq_alias dimsum.examples.rec.heap_alloc_list]
def heap_alloc_list : List Int → List Loc → HeapState → HeapState → Prop
  | [], ls, h, h' => ls = [] ∧ h' = h
  | x::xs, ls, h, h' => ∃ l ls', ls = l::ls' ∧ heap_is_fresh h l ∧
      heap_alloc_list xs ls' (heap_alloc h l x) h'

@[rocq_alias dimsum.examples.rec.heap_free_list]
def heap_free_list : List (Loc × Int) → HeapState → HeapState → Prop
  | [], h, h' => h' = h
  | x::xs, h, h' => is_ProvBlock x.1.1 ∧ heap_range h x.1 x.2 ∧
      heap_free_list xs (heap_free h x.1) h'

@[rocq_alias dimsum.examples.rec.heap_alloc_list_length]
theorem heap_alloc_list_length (xs : List Int) (ls : List Loc) (h h' : HeapState)
    (ha : heap_alloc_list xs ls h h') : xs.length = ls.length := by
  induction xs generalizing ls h with
  | nil => rw [heap_alloc_list] at ha; rw [ha.1]; rfl
  | cons x xs ih =>
    obtain ⟨l,ls',rfl,_,ht⟩ := ha
    exact congrArg Nat.succ (ih ls' _ ht)

private theorem allocated_loc (vs : List Int) (ls : List Loc) (h₁ h₂ : HeapState) (i : Nat) (l : Loc)
    (ha : heap_alloc_list vs ls h₁ h₂) (hl : ls[i]? = some l) : is_ProvBlock l.1 ∧ l.2 = 0 := by
  induction vs generalizing i ls h₁ with
  | nil => rw [heap_alloc_list] at ha; simp [ha.1] at hl
  | cons x xs ih =>
    obtain ⟨a,ls',rfl,⟨_,ho,hb⟩,ht⟩ := ha
    cases i with
    | zero => cases Option.some.inj hl; exact ⟨hb,ho⟩
    | succ i => exact ih ls' _ i ht hl

@[rocq_alias dimsum.examples.rec.heap_alloc_list_is_block]
theorem heap_alloc_list_is_block (vs : List Int) (ls : List Loc) (h₁ h₂ : HeapState) (i : Nat) (l : Loc)
    (ha : heap_alloc_list vs ls h₁ h₂) (hl : ls[i]? = some l) : is_ProvBlock l.1 :=
  (allocated_loc vs ls h₁ h₂ i l ha hl).1

@[rocq_alias dimsum.examples.rec.heap_alloc_list_offset_zero]
theorem heap_alloc_list_offset_zero (vs : List Int) (ls : List Loc) (h₁ h₂ : HeapState) (i : Nat) (l : Loc)
    (ha : heap_alloc_list vs ls h₁ h₂) (hl : ls[i]? = some l) : l.2 = 0 :=
  (allocated_loc vs ls h₁ h₂ i l ha hl).2

@[rocq_alias dimsum.examples.rec.heap_alloc_list_fresh]
theorem heap_alloc_list_fresh (xs : List Int) (bs : GSet block_id) (h : HeapState) :
    ∃ h', heap_alloc_list xs (heap_fresh_list xs bs h) h h' := by
  induction xs generalizing h with
  | nil => exact ⟨h,rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨h',ht⟩ := ih (heap_alloc h (heap_fresh bs h) x)
    exact ⟨h',_,_,rfl,heap_fresh_is_fresh bs h,ht⟩

@[rocq_alias dimsum.examples.rec.heap_range_alloc]
theorem heap_range_alloc (h : HeapState) (l : Loc) (z : Int) (hf : heap_is_fresh h l) :
    heap_range (heap_alloc h l z) l z := by
  intro l' he
  dsimp only [heap_alloc]
  unfold heap_alloc_h
  rw [lookup_union_is_Some,lookup_kmap_is_Some,hf.2.1,Int.zero_add]
  simp only [zero_block_lookup_is_Some]
  constructor
  · rintro (⟨i,rfl,hi⟩ | hi)
    · exact hi
    exact (hf.1 (he ▸ lookup_heap_is_Some_elem_of_h_provs l' h hi)).elim
  exact fun hi => .inl ⟨l'.2,Prod.ext he rfl,hi⟩

@[rocq_alias dimsum.examples.rec.heap_range_alloc_other]
theorem heap_range_alloc_other (h : HeapState) (l : Loc) (z : Int) (l' : Loc) (z' : Int)
    (hne : l.1 ≠ l'.1) (hr : heap_range h l' z') : heap_range (heap_alloc h l z) l' z' := by
  intro k hk
  dsimp only [heap_alloc]
  unfold heap_alloc_h
  rw [lookup_union_is_Some,lookup_kmap_is_Some,← hr k hk,or_iff_right]
  simp only [zero_block_lookup_is_Some]
  rintro ⟨_,rfl,_⟩
  exact hne hk

@[rocq_alias dimsum.examples.rec.heap_range_update]
theorem heap_range_update (h : HeapState) (l : Loc) (z : Int) (l' : Loc) (v : RecVal) :
    heap_range h l z ↔ heap_range (heap_update h l' v) l z := by
  simp only [heap_range,heap_update,lookup_alter_is_Some]

@[rocq_alias dimsum.examples.rec.heap_range_free_other]
theorem heap_range_free_other (h : HeapState) (l : Loc) (z : Int) (l' : Loc)
    (hne : l.1 ≠ l'.1) (hr : heap_range h l z) : heap_range (heap_free h l') l z := by
  intro k hk
  dsimp only [heap_free]
  rw [heap_filter_lookup _ (· ≠ l'.1),ite_eq_left (hk.symm ▸ hne),hr k hk]

@[rocq_alias dimsum.examples.rec.heap_range_dom_h_block]
theorem heap_range_dom_h_block (hs : HeapState) (ls : Loc) (n : Int) (ho : ls.2 = 0) :
    heap_range hs ls n ↔ (FiniteMap.dom_set (h_block hs ls.1) : GSet Int) =
      FiniteMap.dom_set (zero_block n) := by
  constructor
  · intro hr
    apply LawfulSet.ext
    intro i
    rw [elem_of_dom_zero_block,mem_dom_set,h_block_lookup,hr (ls.1,i) rfl,ho,Int.zero_add]
  intro he ⟨p,i⟩ hp
  change p = ls.1 at hp
  subst p
  rw [← h_block_lookup,← mem_dom_set (S := GSet Int),he,elem_of_dom_zero_block,ho,Int.zero_add]

@[rocq_alias dimsum.examples.rec.heap_range_dom_h_block1]
theorem heap_range_dom_h_block1 (hs : HeapState) (ls : Loc) (n : Int) (ho : ls.2 = 0)
    (hr : heap_range hs ls n) : (FiniteMap.dom_set (h_block hs ls.1) : GSet Int) =
      FiniteMap.dom_set (zero_block n) :=
  (heap_range_dom_h_block hs ls n ho).mp hr

/-! ## Preservation (1405–1461) -/

@[rocq_alias dimsum.examples.rec.heap_preserved]
def heap_preserved (m : GMap Prov (GMap Int RecVal)) (h : HeapState) : Prop :=
  ∀ (l : Loc) h', m !! l.1 = some h' → h.h_heap !! l = h' !! l.2

@[rocq_alias dimsum.examples.rec.heap_preserved_mono]
theorem heap_preserved_mono (m₁ m₂ : GMap Prov (GMap Int RecVal)) (h : HeapState)
    (hp : heap_preserved m₁ h) (hs : m₂ ⊆ m₁) : heap_preserved m₂ h :=
  fun l b hb => hp l b (hs _ _ hb)

@[rocq_alias dimsum.examples.rec.heap_preserved_union]
theorem heap_preserved_union (m₁ m₂ : GMap Prov (GMap Int RecVal)) (h : HeapState)
    (h₁ : heap_preserved m₁ h) (h₂ : heap_preserved m₂ h) : heap_preserved (m₁ ∪ₘ m₂) h := by
  intro l b hb
  rcases (lookup_union_Some_raw _ _ _ _).mp hb with h | ⟨_,h⟩
  · exact h₁ l b h
  exact h₂ l b h

@[rocq_alias dimsum.examples.rec.heap_preserved_lookup_r]
theorem heap_preserved_lookup_r (m : GMap Prov (GMap Int RecVal)) (h : HeapState) (h' : GMap Int RecVal)
    (l : Loc) (v : Option RecVal) (hl : h.h_heap !! l = v)
    (hp : heap_preserved m h) (hb : m !! l.1 = some h') : h' !! l.2 = v :=
  (hp l h' hb).symm.trans hl

@[rocq_alias dimsum.examples.rec.heap_preserved_update]
theorem heap_preserved_update (l : Loc) (v : RecVal) (h : HeapState) (m : GMap Prov (GMap Int RecVal))
    (hp : heap_preserved m h) (hn : m !! l.1 = none) : heap_preserved m (heap_update h l v) := by
  intro k b hb
  have he : l ≠ k := by rintro rfl; rw [hn] at hb; contradiction
  dsimp only [heap_update]
  rw [lookup_alter_ne _ _ he,hp k b hb]

@[rocq_alias dimsum.examples.rec.heap_preserved_alloc]
theorem heap_preserved_alloc (l : Loc) (n : Int) (h : HeapState) (m : GMap Prov (GMap Int RecVal))
    (hp : heap_preserved m h) (hn : m !! l.1 = none) : heap_preserved m (heap_alloc h l n) := by
  intro k b hb
  have he : l.1 ≠ k.1 := by intro e; rw [← e,hn] at hb; contradiction
  dsimp only [heap_alloc]
  unfold heap_alloc_h
  rw [lookup_union_r _ _ _ (by rw [lookup_kmap_block,ite_eq_right he]),hp k b hb]

@[rocq_alias dimsum.examples.rec.heap_preserved_free]
theorem heap_preserved_free (l : Loc) (h : HeapState) (m : GMap Prov (GMap Int RecVal))
    (hp : heap_preserved m h) (hn : m !! l.1 = none) : heap_preserved m (heap_free h l) := by
  intro k b hb
  have he : k.1 ≠ l.1 := by intro e; rw [e,hn] at hb; contradiction
  dsimp only [heap_free]
  rw [heap_filter_lookup _ (· ≠ l.1),ite_eq_left he,hp k b hb]

@[rocq_alias dimsum.examples.rec.heap_preserved_insert_const]
theorem heap_preserved_insert_const (p : Prov) (m : GMap Prov (GMap Int RecVal)) (h : HeapState)
    (hp : heap_preserved (delete m p) h) : heap_preserved (<[p := h_block h p]>m) h := by
  intro l b hb
  by_cases he : p = l.1
  · rw [get?_insert_eq he] at hb
    rw [← Option.some.inj hb,he,h_block_lookup]
  rw [get?_insert_ne he] at hb
  apply hp
  rw [get?_delete_ne he,hb]

/-! ## Initial heap (1463–1587) -/

@[rocq_alias dimsum.examples.rec.fd_init_heap]
def fd_init_heap (f : Ident) (statics : List (Ident × Int)) : GMap Prov (GMap Int RecVal) :=
  ofList (List.zipWith (fun p sv => (p,zero_block sv.2)) (static_provs f statics) statics)

@[rocq_alias dimsum.examples.rec.fd_init_heap_lookup_Some]
theorem fd_init_heap_lookup_Some (f : Ident) (statics : List (Ident × Int)) (p : Prov) (h : GMap Int RecVal) :
    fd_init_heap f statics !! p = some h ↔
      ∃ (i : Nat) (s : Ident × Int), statics[i]? = some s ∧ (static_provs f statics)[i]? = some p ∧ h = zero_block s.2 := by
  rw [fd_init_heap,list_to_map_lookup_Some_NoDup]
  · apply exists_congr
    intro i
    rw [List.getElem?_zipWith]
    cases (static_provs f statics)[i]? <;> cases statics[i]? <;> simp [eq_comm]
  apply List.nodup_iff_eq_of_getElem_eq.mpr
  intro i j hi hj he
  have hp (k : Nat) (p : Prov) (hk : ((static_provs f statics).zipWith
      (fun q s => (q,zero_block s.2)) statics |>.map Prod.fst)[k]? = some p) :
      p = ProvStatic f k := by
    rw [List.getElem?_map,List.getElem?_zipWith] at hk
    cases hq : (static_provs f statics)[k]? <;> cases hs : statics[k]? <;> simp [hq,hs] at hk
    exact hk.symm.trans ((static_provs_lookup_Some _ _ _ _ _).mp hq).1
  rw [hp i _ (List.getElem?_eq_getElem hi),hp j _ (List.getElem?_eq_getElem hj)] at he
  exact Int.ofNat_inj.mp (Prov.ProvStatic.inj he).2

@[rocq_alias dimsum.examples.rec.fds_init_heap]
def fds_init_heap (fns : GMap Ident (List (Ident × Int))) : GMap Prov (GMap Int RecVal) :=
  map_fold (fun f fn h => fd_init_heap f fn ∪ₘ h) ∅ fns

@[rocq_alias dimsum.examples.rec.fds_init_heap_empty]
theorem fds_init_heap_empty : fds_init_heap ∅ = ∅ := map_fold_empty _ _

private theorem fd_static_disjoint (f₁ f₂ : Ident) (s₁ s₂ : List (Ident × Int))
    (hne : f₁ ≠ f₂) : fd_init_heap f₁ s₁ ##ₘ fd_init_heap f₂ s₂ := by
  intro p h
  obtain ⟨b₁,h₁⟩ := Option.isSome_iff_exists.mp h.1
  obtain ⟨b₂,h₂⟩ := Option.isSome_iff_exists.mp h.2
  obtain ⟨i,_,_,hp,_⟩ := (fd_init_heap_lookup_Some _ _ _ _).mp h₁
  obtain ⟨j,_,_,hq,_⟩ := (fd_init_heap_lookup_Some _ _ _ _).mp h₂
  rw [static_provs_lookup_Some] at hp hq
  exact hne (Prov.ProvStatic.inj (hp.1.symm.trans hq.1)).1

@[rocq_alias dimsum.examples.rec.fds_init_heap_insert]
theorem fds_init_heap_insert (f : Ident) (fn : List (Ident × Int)) (fns : GMap Ident (List (Ident × Int)))
    (hn : fns !! f = none) :
    fds_init_heap (<[f := fn]>fns) = fd_init_heap f fn ∪ₘ fds_init_heap fns := by
  unfold fds_init_heap
  apply map_fold_insert_L _ _ _ _ _ _ hn
  intro f₁ f₂ s₁ s₂ y hne _ _
  rw [map_union_assoc,map_union_assoc,map_union_comm _ _ (fd_static_disjoint f₁ f₂ s₁ s₂ hne)]

@[rocq_alias dimsum.examples.rec.fd_init_heap_map_disjoint]
theorem fd_init_heap_map_disjoint (f₁ f₂ : Ident) (s₁ s₂ : List (Ident × Int))
    (hne : f₁ ≠ f₂) : fd_init_heap f₁ s₁ ##ₘ fd_init_heap f₂ s₂ :=
  fd_static_disjoint f₁ f₂ s₁ s₂ hne

@[rocq_alias dimsum.examples.rec.fds_init_heap_map_disjoint]
theorem fds_init_heap_map_disjoint (f : Ident) (s : List (Ident × Int)) (fns : GMap Ident (List (Ident × Int))) :
    fns !! f = none → fd_init_heap f s ##ₘ fds_init_heap fns := by
  apply map_fold_weak_ind (fun x m => m !! f = none → fd_init_heap f s ##ₘ x)
    (fun g gs h => fd_init_heap g gs ∪ₘ h) ∅ _ _ fns
  · exact fun _ => LawfulPartialMap.disjoint_empty_right _
  intro g gs m x _ ih hn p h
  obtain ⟨he,hne⟩ := get?_insert_none_iff.mp hn
  rcases (lookup_union_is_Some _ _ _).mp h.2 with hg | hx
  · exact fd_init_heap_map_disjoint _ _ _ _ (Ne.symm hne) p ⟨h.1,hg⟩
  exact ih he p ⟨h.1,hx⟩

@[rocq_alias dimsum.examples.rec.fds_init_heap_lookup_Some]
theorem fds_init_heap_lookup_Some (fns : GMap Ident (List (Ident × Int))) (p : Prov) (h : GMap Int RecVal) :
    fds_init_heap fns !! p = some h ↔
      ∃ f statics, fns !! f = some statics ∧ fd_init_heap f statics !! p = some h := by
  apply map_fold_weak_ind (fun x m => x !! p = some h ↔
    ∃ f statics, m !! f = some statics ∧ fd_init_heap f statics !! p = some h)
    (fun g gs y => fd_init_heap g gs ∪ₘ y) ∅ _ _ fns
  · simp only [get?_empty,reduceCtorEq,false_and,exists_false]
  intro g gs m x hn ih
  rw [lookup_union_Some_raw,ih]
  constructor
  · rintro (hh | ⟨_,f,ss,hf,hb⟩)
    · exact ⟨g,gs,get?_insert_eq rfl,hh⟩
    have hne : g ≠ f := by rintro rfl; rw [hn] at hf; contradiction
    exact ⟨f,ss,(get?_insert_ne hne).trans hf,hb⟩
  rintro ⟨f,ss,hf,hb⟩
  rcases get?_insert_some_iff.mp hf with ⟨rfl,rfl⟩ | ⟨hne,hf⟩
  · exact .inl hb
  refine .inr ⟨?_,f,ss,hf,hb⟩
  cases he : fd_init_heap g gs !! p with
  | none => rfl
  | some b => exact False.elim (fd_init_heap_map_disjoint _ _ _ _ hne p
      ⟨Option.isSome_of_eq_some he,Option.isSome_of_eq_some hb⟩)

private theorem static_lookup (f : Ident) (ss : List (Ident × Int)) (p : Prov) (b : GMap Int RecVal) :
    fd_init_heap f ss !! p = some b ↔
      ∃ (i : Nat) (z : Int), (ss.map Prod.snd)[i]? = some z ∧ p = ProvStatic f i ∧ b = zero_block z := by
  simp only [fd_init_heap_lookup_Some,static_provs_lookup_Some,List.getElem?_map,Option.map_eq_some_iff]
  constructor
  · rintro ⟨i,s,hs,⟨rfl,_⟩,rfl⟩
    exact ⟨i,s.2,⟨s,hs,rfl⟩,rfl,rfl⟩
  rintro ⟨i,_,⟨s,hs,rfl⟩,rfl,rfl⟩
  exact ⟨i,s,hs,⟨rfl,List.getElem?_eq_some_iff.mp hs |>.choose⟩,rfl⟩

omit params in
private theorem lookup_snoc_Some {A : Type u} {l : List A} {a b : A} {i : Nat} :
    (l ++ [a])[i]? = some b ↔ l[i]? = some b ∨ i = l.length ∧ a = b := by
  rw [List.getElem?_append,List.getElem?_singleton]
  split
  · rename_i h
    rw [or_iff_left (fun he => (Nat.ne_of_lt h) he.1)]
  rename_i h
  rw [List.getElem?_eq_none (by omega)]
  split
  · rename_i he; simp [show i = l.length by omega]
  rename_i he
  simp [show i ≠ l.length by omega]

@[rocq_alias dimsum.examples.rec.fd_init_heap_snoc]
theorem fd_init_heap_snoc (f : Ident) (statics : List (Ident × Int)) (s : Ident × Int) :
    fd_init_heap f (statics ++ [s]) =
      <[ProvStatic f statics.length := zero_block s.2]>(fd_init_heap f statics) := by
  apply LawfulPartialMap.equiv_iff_eq.mp
  intro p
  apply Option.ext
  intro b
  rw [get?_insert_some_iff,fd_init_heap_lookup_Some,fd_init_heap_lookup_Some,static_provs_snoc]
  simp only [lookup_snoc_Some,static_provs_length,static_provs_lookup_Some]
  constructor
  · rintro ⟨i,x,hx,hp,rfl⟩
    rcases hx with hx | ⟨rfl,rfl⟩
    · have hi := (List.getElem?_eq_some_iff.mp hx).choose
      have he := (hp.resolve_right (fun h => (Nat.ne_of_lt hi) h.1)).1
      refine .inr ⟨?_,i,x,hx,⟨he,hi⟩,rfl⟩
      rw [he]
      intro he'
      have := (Prov.ProvStatic.inj he').2
      omega
    exact .inl ⟨(hp.resolve_left (fun h => Nat.lt_irrefl _ h.2)).2,rfl⟩
  rintro (⟨rfl,rfl⟩ | ⟨_,i,x,hi,hp,rfl⟩)
  · exact ⟨_,s,.inr ⟨rfl,rfl⟩,.inr ⟨rfl,rfl⟩,rfl⟩
  exact ⟨i,x,.inl hi,.inl hp,rfl⟩

@[rocq_alias dimsum.examples.rec.fd_init_heap_ext]
theorem fd_init_heap_ext (f : Ident) (s₁ s₂ : List (Ident × Int)) (he : s₁.map Prod.snd = s₂.map Prod.snd) :
    fd_init_heap f s₁ = fd_init_heap f s₂ := by
  apply LawfulPartialMap.equiv_iff_eq.mp
  intro p
  apply Option.ext
  intro b
  rw [static_lookup,static_lookup,he]

@[rocq_alias dimsum.examples.rec.fds_init_heap_union]
theorem fds_init_heap_union (fns₁ fns₂ : GMap Ident (List (Ident × Int))) :
    fns₁ ##ₘ fns₂ → fds_init_heap (fns₁ ∪ₘ fns₂) = fds_init_heap fns₁ ∪ₘ fds_init_heap fns₂ := by
  induction fns₁ using LawfulFiniteMap.induction_on with
  | hemp => intro _; rw [map_empty_union,fds_init_heap_empty,map_empty_union]
  | hins f s m hn ih =>
    intro hd
    obtain ⟨hf,hm⟩ := (disjoint_insert_left_iff hn).mp hd
    rw [← insert_union_l,fds_init_heap_insert _ _ _ ((lookup_union_None _ _ _).mpr ⟨hn,hf⟩),
      fds_init_heap_insert _ _ _ hn,ih hm,map_union_assoc]

@[rocq_alias dimsum.examples.rec.fds_init_heap_disj]
theorem fds_init_heap_disj (fns₁ fns₂ : GMap Ident (List (Ident × Int))) :
    fns₁ ##ₘ fns₂ → fds_init_heap fns₁ ##ₘ fds_init_heap fns₂ := by
  induction fns₁ using LawfulFiniteMap.induction_on with
  | hemp => intro _; rw [fds_init_heap_empty]; exact LawfulPartialMap.disjoint_empty_left _
  | hins f s m hn ih =>
    intro hd
    obtain ⟨hf,hm⟩ := (disjoint_insert_left_iff hn).mp hd
    rw [fds_init_heap_insert _ _ _ hn]
    intro p h
    rcases (lookup_union_is_Some _ _ _).mp h.1 with h₁ | h₁
    · exact fds_init_heap_map_disjoint f s _ hf p ⟨h₁,h.2⟩
    exact ih hm p ⟨h₁,h.2⟩

/-! ## State and events (1589–1678) -/

@[rocq_alias dimsum.examples.rec.rec_state]
structure RecState : Type s where
  Rec ::
  st_expr : RecExpr
  st_heap : HeapState
  st_label : label_state
  st_fns : GMap Ident FnDef

attribute [rocq_alias dimsum.examples.rec.Rec] RecState.Rec
attribute [rocq_alias dimsum.examples.rec.st_expr] RecState.st_expr
attribute [rocq_alias dimsum.examples.rec.st_heap] RecState.st_heap
attribute [rocq_alias dimsum.examples.rec.st_label] RecState.st_label
attribute [rocq_alias dimsum.examples.rec.st_fns] RecState.st_fns
export RecState (Rec st_expr st_heap st_label st_fns)

@[rocq_alias dimsum.examples.rec.rec_state_inhabited]
instance rec_state_inhabited : Inhabited RecState.{s} := ⟨Rec default ∅ initial_label_state ∅⟩

@[rocq_alias dimsum.examples.rec.rec_init]
def rec_init (fns : GMap Ident FnDef) : RecState.{s} :=
  Rec (Waiting false) ∅ initial_label_state fns

@[rocq_alias dimsum.examples.rec.rec_ev]
inductive RecEvent where
  | ERCall (fn : Ident) (args : List RecVal) (h : HeapState) (ς : label_state)
  | ERReturn (ret : RecVal) (h : HeapState) (ς : label_state)

attribute [rocq_alias dimsum.examples.rec.ERCall] RecEvent.ERCall
attribute [rocq_alias dimsum.examples.rec.ERReturn] RecEvent.ERReturn
export RecEvent (ERCall ERReturn)

@[rocq_alias dimsum.examples.rec.rec_ev_inhabited]
instance rec_ev_inhabited : Inhabited RecEvent := ⟨ERReturn default ∅ initial_label_state⟩

@[rocq_alias dimsum.examples.rec.rec_event]
abbrev rec_event := io_event RecEvent

@[rocq_alias dimsum.examples.rec.vals_of_event]
def vals_of_event : RecEvent → List RecVal
  | ERCall _ vs _ _ => vs
  | ERReturn v _ _ => [v]

@[rocq_alias dimsum.examples.rec.heap_of_event]
def heap_of_event : RecEvent → HeapState
  | ERCall _ _ h _ | ERReturn _ h _ => h

@[rocq_alias dimsum.examples.rec.label_state_of_event]
def label_state_of_event : RecEvent → label_state
  | ERCall _ _ _ ς | ERReturn _ _ ς => ς

@[rocq_alias dimsum.examples.rec.event_set_vals_heap_label_state]
def event_set_vals_heap_label_state (e : RecEvent) (vs : List RecVal) (h : HeapState) (ς : label_state) :
    RecEvent :=
  match e with
  | ERCall f _ _ _ => ERCall f vs h ς
  | ERReturn _ _ _ => ERReturn (vs[0]?.getD default) h ς

@[rocq_alias dimsum.examples.rec.heap_of_event_event_set_vals_heap_label_state]
theorem heap_of_event_event_set_vals_heap_label_state (e : RecEvent) (vs : List RecVal)
    (h : HeapState) (ς : label_state) : heap_of_event (event_set_vals_heap_label_state e vs h ς) = h := by
  cases e <;> rfl

@[rocq_alias dimsum.examples.rec.vals_of_event_event_set_vals_heap_label_state]
theorem vals_of_event_event_set_vals_heap_label_state (e : RecEvent) (vs : List RecVal)
    (h : HeapState) (ς : label_state) (hl : vs.length = (vals_of_event e).length) :
    vals_of_event (event_set_vals_heap_label_state e vs h ς) = vs := by
  cases e with
  | ERCall => rfl
  | ERReturn =>
    obtain ⟨_,rfl⟩ := List.length_eq_one_iff.mp hl
    rfl

@[rocq_alias dimsum.examples.rec.label_state_of_event_event_set_vals_heap_label_state]
theorem label_state_of_event_event_set_vals_heap_label_state (e : RecEvent) (vs : List RecVal)
    (h : HeapState) (ς : label_state) : label_state_of_event (event_set_vals_heap_label_state e vs h ς) = ς := by
  cases e <;> rfl

@[rocq_alias dimsum.examples.rec.event_set_vals_heap_label_state_idemp]
theorem event_set_vals_heap_label_state_idemp (e : RecEvent)
    (vs₁ : List RecVal) (h₁ : HeapState) (ς₁ : label_state)
    (vs₂ : List RecVal) (h₂ : HeapState) (ς₂ : label_state) :
    event_set_vals_heap_label_state (event_set_vals_heap_label_state e vs₁ h₁ ς₁) vs₂ h₂ ς₂ =
      event_set_vals_heap_label_state e vs₂ h₂ ς₂ := by cases e <;> rfl

@[rocq_alias dimsum.examples.rec.event_set_vals_heap_label_state_split_assume_inj]
instance event_set_vals_heap_label_state_split_assume_inj (e : RecEvent) :
    SplitAssumeInj3 Eq Eq Eq Eq (event_set_vals_heap_label_state e) := ⟨trivial⟩

@[rocq_alias dimsum.examples.rec.event_set_vals_heap]
def event_set_vals_heap (e : RecEvent) (vs : List RecVal) (h : HeapState) : RecEvent :=
  match e with
  | ERCall f _ _ ς => ERCall f vs h ς
  | ERReturn _ _ ς => ERReturn (vs[0]?.getD default) h ς

@[rocq_alias dimsum.examples.rec.heap_of_event_event_set_vals_heap]
theorem heap_of_event_event_set_vals_heap (e : RecEvent) (vs : List RecVal) (h : HeapState) :
    heap_of_event (event_set_vals_heap e vs h) = h := by cases e <;> rfl

@[rocq_alias dimsum.examples.rec.vals_of_event_event_set_vals_heap]
theorem vals_of_event_event_set_vals_heap (e : RecEvent) (vs : List RecVal)
    (h : HeapState) (hl : vs.length = (vals_of_event e).length) :
    vals_of_event (event_set_vals_heap e vs h) = vs := by
  cases e with
  | ERCall => rfl
  | ERReturn =>
    obtain ⟨_,rfl⟩ := List.length_eq_one_iff.mp hl
    rfl

@[rocq_alias dimsum.examples.rec.label_state_of_event_event_set_vals_heap]
theorem label_state_of_event_event_set_vals_heap (e : RecEvent) (vs : List RecVal) (h : HeapState) :
    label_state_of_event (event_set_vals_heap e vs h) = label_state_of_event e := by cases e <;> rfl

@[rocq_alias dimsum.examples.rec.event_set_vals_heap_idemp]
theorem event_set_vals_heap_idemp (e : RecEvent) (vs₁ : List RecVal) (h₁ : HeapState)
    (vs₂ : List RecVal) (h₂ : HeapState) :
    event_set_vals_heap (event_set_vals_heap e vs₁ h₁) vs₂ h₂ = event_set_vals_heap e vs₂ h₂ := by
  cases e <;> rfl

@[rocq_alias dimsum.examples.rec.event_set_vals_heap_split_assume_inj]
instance event_set_vals_heap_split_assume_inj (e : RecEvent) :
    SplitAssumeInj2 Eq Eq Eq (event_set_vals_heap e) := ⟨trivial⟩

/-! ## Operational semantics (1680–1837) -/

@[rocq_alias dimsum.examples.rec.eval_binop]
def eval_binop (op : RecBinOp) (v₁ v₂ : RecVal) : Option RecVal := do
  match op with
  | AddOp => return ValNum ((← val_to_Z v₁) + (← val_to_Z v₂))
  | OffsetOp =>
    let l ← val_to_loc v₁
    let ι ← val_to_label v₁
    return ValLoc (l +ₗ (← val_to_Z v₂)) ι
  | EqOp =>
    match v₁ with
    | ValNum z₁ => return ValBool (decide (z₁ = (← val_to_Z v₂)))
    | ValBool b₁ => return ValBool (decide (b₁ = (← val_to_bool v₂)))
    | _ => none
  | LeOp => return ValBool (decide ((← val_to_Z v₁) ≤ (← val_to_Z v₂)))
  | LtOp => return ValBool (decide ((← val_to_Z v₁) < (← val_to_Z v₂)))

@[rocq_alias dimsum.examples.rec.subst_static]
def subst_static (f : Ident) (static_vars : List (Ident × Int)) (labels : List label) : RecExpr → RecExpr :=
  subst_l (static_vars.map Prod.fst) (List.zipWith ValLoc (static_locs f static_vars) labels)

@[rocq_alias dimsum.examples.rec.head_step]
inductive head_step : RecState.{s} → Option rec_event → (RecState.{s} → Prop) → Prop where
  | BinOpS {v₁ op v₂ h ς fns} :
    head_step (Rec (BinOp (Val v₁) op (Val v₂)) h ς fns) none
      (fun σ => ∃ v, eval_binop op v₁ v₂ = some v ∧ σ = Rec (Val v) h ς fns)
  | LoadS {v₁ h ς fns} :
    head_step (Rec (Load (Val v₁)) h ς fns) none
      (fun σ => ∃ l v, val_to_loc v₁ = some l ∧ h.h_heap !! l = some v ∧ σ = Rec (Val v) h ς fns)
  | StoreS {v₁ v h ς fns} :
    head_step (Rec (Store (Val v₁) (Val v)) h ς fns) none
      (fun σ => ∃ l, val_to_loc v₁ = some l ∧ heap_alive h l ∧ σ = Rec (Val v) (heap_update h l v) ς fns)
  | IfS {v fns e₁ e₂ h ς} :
    head_step (Rec (If (Val v) e₁ e₂) h ς fns) none
      (fun σ => ∃ b, val_to_bool v = some b ∧ σ = Rec (if b then e₁ else e₂) h ς fns)
  | LetS {x v e fns h ς} :
    head_step (Rec (LetE x (Val v) e) h ς fns) none (· = Rec (subst x v e) h ς fns)
  | VarES {fns h ς v} :
    head_step (Rec (Var v) h ς fns) none (fun _ => False)
  | AllocAS {h h' ς ς' fns ls ιs} {xs : List (Ident × Int)} {e} :
    heap_alloc_list (xs.map Prod.snd) ls h h' →
    label_state_alloc_list (xs.map Prod.snd) ls ιs ς ς' →
    head_step (Rec (AllocA xs e) h ς fns) none (fun σ =>
      (∀ x ∈ xs.map Prod.snd, 0 < x) ∧
      σ = Rec (FreeA (ls.zip (xs.map Prod.snd)) (subst_l (xs.map Prod.fst) (List.zipWith ValLoc ls ιs) e))
        h' ς' fns)
  | FreeAS {h ς fns ls v} :
    head_step (Rec (FreeA ls (Val v)) h ς fns) none (fun σ =>
      ∃ h' ς', heap_free_list ls h h' ∧ label_state_free_list ls ς ς' ∧ σ = Rec (Val v) h' ς' fns)
  | CallUbS {v fns} {vs : List RecVal} {h ς} :
    val_to_fn v = none →
    head_step (Rec (Call (Val v) (vs.map Val)) h ς fns) none (fun _ => False)
  | CallInternalS {f fn} {fns : GMap Ident FnDef} {vs : List RecVal} {h ς ς'} :
    fns !! f = some fn → label_state_call f ς ς' →
    head_step (Rec (Call (Val (ValFn f)) (vs.map Val)) h ς fns) none (fun σ =>
      vs.length = fn.fd_args.length ∧
      σ = Rec (AllocA fn.fd_vars (subst_static f fn.fd_static_vars
        (static_labels f (fn.fd_static_vars.map Prod.snd) ς') (subst_l fn.fd_args vs fn.fd_body))) h ς' fns)
  | CallExternalS {f} {fns : GMap Ident FnDef} {vs : List RecVal} {h ς} :
    fns !! f = none →
    head_step (Rec (Call (Val (ValFn f)) (vs.map Val)) h ς fns) (¡ERCall f vs h ς)
      (· = Rec (Waiting true) h ς fns)
  | ReturnS {fns v b h ς} :
    head_step (Rec (ReturnExt b (Val v)) h ς fns) (¡ERReturn v h ς) (· = Rec (Waiting b) h ς fns)
  | RecvCallS {fns : GMap Ident FnDef} {f fn vs b h h' ς ς'} :
    fns !! f = some fn →
    head_step (Rec (Waiting b) h ς fns) (¿ERCall f vs h' ς')
      (· = Rec (ReturnExt b (Call (Val (ValFn f)) (vs.map Val))) h' ς' fns)
  | RecvReturnS {fns v h h' ς ς'} :
    head_step (Rec (Waiting true) h ς fns) (¿ERReturn v h' ς') (· = Rec (Val v) h' ς' fns)

attribute [rocq_alias dimsum.examples.rec.BinOpS] head_step.BinOpS
attribute [rocq_alias dimsum.examples.rec.LoadS] head_step.LoadS
attribute [rocq_alias dimsum.examples.rec.StoreS] head_step.StoreS
attribute [rocq_alias dimsum.examples.rec.IfS] head_step.IfS
attribute [rocq_alias dimsum.examples.rec.LetS] head_step.LetS
attribute [rocq_alias dimsum.examples.rec.VarES] head_step.VarES
attribute [rocq_alias dimsum.examples.rec.AllocAS] head_step.AllocAS
attribute [rocq_alias dimsum.examples.rec.FreeAS] head_step.FreeAS
attribute [rocq_alias dimsum.examples.rec.CallUbS] head_step.CallUbS
attribute [rocq_alias dimsum.examples.rec.CallInternalS] head_step.CallInternalS
attribute [rocq_alias dimsum.examples.rec.CallExternalS] head_step.CallExternalS
attribute [rocq_alias dimsum.examples.rec.ReturnS] head_step.ReturnS
attribute [rocq_alias dimsum.examples.rec.RecvCallS] head_step.RecvCallS
attribute [rocq_alias dimsum.examples.rec.RecvReturnS] head_step.RecvReturnS
export head_step (BinOpS LoadS StoreS IfS LetS VarES AllocAS FreeAS CallUbS CallInternalS CallExternalS ReturnS RecvCallS RecvReturnS)

@[rocq_alias dimsum.examples.rec.sub_redexes_are_values]
def sub_redexes_are_values (e : RecExpr) : Prop :=
  ∀ K e', e = expr_fill K e' → to_val e' = none → K = []

@[rocq_alias dimsum.examples.rec.sub_redexes_are_values_item]
theorem sub_redexes_are_values_item (e : RecExpr)
    (hi : ∀ Ki e', e = expr_fill_item Ki e' → (to_val e').isSome) : sub_redexes_are_values e := by
  intro K e' he hn
  cases K using FromMathlib.List.reverseRec with
  | nil => rfl
  | append_singleton K Ki =>
    rw [expr_fill_app] at he
    have hv := fill_val K e' (hi Ki _ he)
    rw [hn] at hv
    contradiction

scoped macro "solve_sub_redexes_are_values" : tactic =>
  `(tactic| (apply sub_redexes_are_values_item
             intro Ki e' he
             cases Ki <;> simp [expr_fill_item] at he <;> grind [to_val]))

@[rocq_alias dimsum.examples.rec.expr_fill_inj]
instance expr_fill_inj (K : List ExprEctx) : Inj Eq Eq (expr_fill K) where
  inj x y h := by
    induction K generalizing x y with
    | nil => exact h
    | cons Ki K ih => exact (expr_fill_item_inj Ki).inj x y (ih _ _ h)

@[rocq_alias dimsum.examples.rec.val_head_stuck]
theorem val_head_stuck (e₁ : RecExpr) (h : HeapState) (ς : label_state) (σ₁ : GMap Ident FnDef)
    (κ : Option rec_event) (P : RecState.{s} → Prop) (hs : head_step (Rec e₁ h ς σ₁) κ P) :
    to_val e₁ = none := by cases hs <;> rfl

@[rocq_alias dimsum.examples.rec.head_ctx_step_val]
theorem head_ctx_step_val (Ki : ExprEctx) (e : RecExpr) (h : HeapState) (ς : label_state)
    (σ₁ : GMap Ident FnDef) (κ : Option rec_event) (P : RecState.{s} → Prop)
    (hs : head_step (Rec (expr_fill_item Ki e) h ς σ₁) κ P) : (to_val e).isSome := by
  cases Ki <;> dsimp only [expr_fill_item] at hs
  case CallCtx v vl el =>
    generalize he : vl.map Val ++ e :: el = es at hs
    cases hs <;> exact list_expr_val_inv _ _ _ _ he.symm
  all_goals cases hs <;> rfl

@[rocq_alias dimsum.examples.rec.head_fill_step_val]
theorem head_fill_step_val (K : List ExprEctx) (e : RecExpr) (h : HeapState) (ς : label_state)
    (σ₁ : GMap Ident FnDef) (κ : Option rec_event) (P : RecState.{s} → Prop) (hn : to_val e = none)
    (hs : head_step (Rec (expr_fill K e) h ς σ₁) κ P) : K = [] := by
  cases K using FromMathlib.List.reverseRec with
  | nil => rfl
  | append_singleton K Ki =>
    rw [expr_fill_app] at hs
    have hv := fill_val K e (head_ctx_step_val Ki _ _ _ _ _ _ hs)
    rw [hn] at hv
    contradiction

@[rocq_alias dimsum.examples.rec.step_by_val]
theorem step_by_val (K K' : List ExprEctx) (e₁' redex : RecExpr) (h : HeapState) (ς : label_state)
    (σ₁ : GMap Ident FnDef) (κ : Option rec_event) (P : RecState.{s} → Prop)
    (he : expr_fill K e₁' = expr_fill K' redex) (hn : to_val e₁' = none)
    (hs : head_step (Rec redex h ς σ₁) κ P) : ∃ K'', K' = K'' ++ K := by
  have fill_val (L : List ExprEctx) (x : RecExpr) (hx : (to_val (expr_fill L x)).isSome) :
      (to_val x).isSome := by
    induction L generalizing x with
    | nil => exact hx
    | cons Ki L ih => exact fill_item_val Ki x (ih _ hx)
  have fill_not_val (L : List ExprEctx) (x : RecExpr) (hx : to_val x = none) :
      to_val (expr_fill L x) = none := by
    apply Classical.byContradiction
    intro ne
    have hv := fill_val L x (Option.isSome_iff_ne_none.mpr ne)
    rw [hx] at hv
    contradiction
  induction K using FromMathlib.List.reverseRec generalizing K' with
  | nil => exact ⟨K',(List.append_nil K').symm⟩
  | append_singleton K Ki ih =>
    cases K' using FromMathlib.List.reverseRec with
    | nil =>
      change _ = redex at he
      subst redex
      rw [expr_fill_app] at hs
      have hv := fill_val K e₁' (head_ctx_step_val Ki _ _ _ _ _ _ hs)
      rw [hn] at hv
      contradiction
    | append_singleton K' Ki' =>
      rw [expr_fill_app,expr_fill_app] at he
      have hi := expr_fill_item_no_val_inj Ki Ki' _ _ (fill_not_val K e₁' hn)
        (fill_not_val K' redex (val_head_stuck _ _ _ _ _ _ hs)) he
      subst Ki'
      obtain ⟨L,rfl⟩ := ih K' ((expr_fill_item_inj Ki).inj _ _ he)
      exact ⟨L,List.append_assoc _ _ _⟩

@[rocq_alias dimsum.examples.rec.prim_step]
inductive prim_step : RecState.{s} → Option rec_event → (RecState.{s} → Prop) → Prop where
  | Ectx_step {K e e' fns κ} {P : RecState.{s} → Prop} {h ς} :
    e = expr_fill K e' →
    head_step (Rec e' h ς fns) κ P →
    prim_step (Rec e h ς fns) κ (fun σ =>
      ∃ e₂ h₂ ς₂ fns₂, P (Rec e₂ h₂ ς₂ fns₂) ∧ σ = Rec (expr_fill K e₂) h₂ ς₂ fns₂)

attribute [rocq_alias dimsum.examples.rec.Ectx_step] prim_step.Ectx_step
export prim_step (Ectx_step)

@[rocq_alias dimsum.examples.rec.prim_step_inv]
theorem prim_step_inv (K : List ExprEctx) (e : RecExpr) (fns : GMap Ident FnDef) (κ : Option rec_event)
    (h : HeapState) (ς : label_state) (P : RecState.{s} → Prop)
    (hp : prim_step (Rec (expr_fill K e) h ς fns) κ P) (hn : to_val e = none) :
    ∃ K' e', ∃ P' : RecState.{s} → Prop, e = expr_fill K' e' ∧ head_step (Rec e' h ς fns) κ P' ∧
      P = (fun σ => ∃ e₂ h₂ ς₂ fns₂, P' (Rec e₂ h₂ ς₂ fns₂) ∧ σ = Rec (expr_fill (K' ++ K) e₂) h₂ ς₂ fns₂) := by
  cases hp with
  | Ectx_step he hs =>
    obtain ⟨L,rfl⟩ := step_by_val _ _ _ _ _ _ _ _ _ he hn hs
    rw [expr_fill_app] at he
    exact ⟨L,_,_,(expr_fill_inj K).inj _ _ he,hs,rfl⟩

@[rocq_alias dimsum.examples.rec.prim_step_inv_head]
theorem prim_step_inv_head (K : List ExprEctx) (e : RecExpr) (fns : GMap Ident FnDef) (h : HeapState)
    (ς : label_state) (κ : Option rec_event) (P : RecState.{s} → Prop)
    (hp : prim_step (Rec (expr_fill K e) h ς fns) κ P)
    (hsub : sub_redexes_are_values e) (hn : to_val e = none) :
    ∃ P' : RecState.{s} → Prop, head_step (Rec e h ς fns) κ P' ∧
      P = (fun σ => ∃ e₂ h₂ ς₂ fns₂, P' (Rec e₂ h₂ ς₂ fns₂) ∧ σ = Rec (expr_fill K e₂) h₂ ς₂ fns₂) := by
  obtain ⟨K',e',P',he,hs,rfl⟩ := prim_step_inv _ _ _ _ _ _ _ hp hn
  obtain rfl := hsub K' e' he (val_head_stuck _ _ _ _ _ _ hs)
  subst e
  exact ⟨P',hs,rfl⟩

@[rocq_alias dimsum.examples.rec.rec_trans, instance_reducible]
def rec_trans : ModTrans.{s,0} rec_event := ⟨prim_step⟩

@[rocq_alias dimsum.examples.rec.rec_mod]
abbrev rec_mod (fns : GMap Ident FnDef) : Module.{s,0} rec_event := ⟨rec_trans,rec_init fns⟩

@[rocq_alias dimsum.examples.rec.rec_vis_no_all]
instance rec_vis_no_all : VisNoAng rec_trans.{s} where
  vis_no_all σ ev P hp := by
    cases hp with
    | @Ectx_step K _ _ _ _ _ _ _ he hs =>
      have unique (e : RecExpr) (h : HeapState) (ς : label_state) (fns : GMap Ident FnDef) :
          ∃ y : RecState.{s}, ∀ x,
            (∃ e₂ h₂ ς₂ fns₂, Rec.{s} e₂ h₂ ς₂ fns₂ = Rec e h ς fns ∧
              x = Rec (expr_fill K e₂) h₂ ς₂ fns₂) ↔ x = y := by
        refine ⟨Rec (expr_fill K e) h ς fns,?_⟩
        intro x
        constructor
        · rintro ⟨_,_,_,_,he,rfl⟩
          cases he
          rfl
        rintro rfl
        exact ⟨_,_,_,_,rfl,rfl⟩
      cases hs <;> exact unique _ _ _ _

/-! ## Static expressions (1839–1962) -/

@[rocq_alias dimsum.examples.rec.static_val]
inductive StaticVal where
  | StaticValNum (z : Int)
  | StaticValBool (b : Bool)
  | StaticValFn (f : Ident)

attribute [rocq_alias dimsum.examples.rec.StaticValNum] StaticVal.StaticValNum
attribute [rocq_alias dimsum.examples.rec.StaticValBool] StaticVal.StaticValBool
attribute [rocq_alias dimsum.examples.rec.StaticValFn] StaticVal.StaticValFn
export StaticVal (StaticValNum StaticValBool StaticValFn)

@[instance, rocq_alias dimsum.examples.rec.static_val_eqdec]
opaque static_val_eqdec : DecidableEq StaticVal := by
  intro x y
  cases x <;> cases y <;>
    simp only [reduceCtorEq,StaticVal.StaticValNum.injEq,StaticVal.StaticValBool.injEq,StaticVal.StaticValFn.injEq] <;>
    infer_instance

@[rocq_alias dimsum.examples.rec.static_val_to_val]
def static_val_to_val : StaticVal → RecVal
  | StaticValNum z => ValNum z
  | StaticValBool b => ValBool b
  | StaticValFn f => ValFn f

@[rocq_alias dimsum.examples.rec.val_to_static_val]
def val_to_static_val : RecVal → StaticVal
  | ValNum z => StaticValNum z
  | ValBool b => StaticValBool b
  | ValFn f => StaticValFn f
  | ValLoc _ _ => StaticValNum 0

@[rocq_alias dimsum.examples.rec.static_expr]
inductive StaticExpr where
  | SVar (v : Ident)
  | SVal (v : StaticVal)
  | SBinOp (e₁ : StaticExpr) (op : RecBinOp) (e₂ : StaticExpr)
  | SLoad (e : StaticExpr)
  | SStore (e₁ e₂ : StaticExpr)
  | SIf (e e₁ e₂ : StaticExpr)
  | SLetE (v : Ident) (e₁ e₂ : StaticExpr)
  | SCall (e : StaticExpr) (args : List StaticExpr)

attribute [rocq_alias dimsum.examples.rec.SVar] StaticExpr.SVar
attribute [rocq_alias dimsum.examples.rec.SVal] StaticExpr.SVal
attribute [rocq_alias dimsum.examples.rec.SBinOp] StaticExpr.SBinOp
attribute [rocq_alias dimsum.examples.rec.SLoad] StaticExpr.SLoad
attribute [rocq_alias dimsum.examples.rec.SStore] StaticExpr.SStore
attribute [rocq_alias dimsum.examples.rec.SIf] StaticExpr.SIf
attribute [rocq_alias dimsum.examples.rec.SLetE] StaticExpr.SLetE
attribute [rocq_alias dimsum.examples.rec.SCall] StaticExpr.SCall
export StaticExpr (SVar SVal SBinOp SLoad SStore SIf SLetE SCall)

omit params in
@[rocq_alias dimsum.examples.rec.static_expr_ind]
theorem static_expr_ind (P : StaticExpr → Prop)
    (var : ∀ x, P (SVar x)) (val : ∀ v, P (SVal v))
    (bin : ∀ e₁ op e₂, P e₁ → P e₂ → P (SBinOp e₁ op e₂))
    (load : ∀ e, P e → P (SLoad e))
    (store : ∀ e₁ e₂, P e₁ → P e₂ → P (SStore e₁ e₂))
    (cond : ∀ e e₁ e₂, P e → P e₁ → P e₂ → P (SIf e e₁ e₂))
    (letE : ∀ x e₁ e₂, P e₁ → P e₂ → P (SLetE x e₁ e₂))
    (call : ∀ e args, P e → (∀ a ∈ args, P a) → P (SCall e args))
    : ∀ e, P e := by
  refine StaticExpr.rec (motive_1 := P) (motive_2 := fun xs => ∀ x ∈ xs, P x)
    var val bin load store cond letE call ?_ ?_
  · intro _ h
    cases h
  intro x xs hx hs y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact hx
  exact hs y hy

@[rocq_alias dimsum.examples.rec.static_expr_to_expr]
def static_expr_to_expr : StaticExpr → RecExpr
  | SVar x => Var x
  | SVal v => Val (static_val_to_val v)
  | SBinOp e₁ o e₂ => BinOp (static_expr_to_expr e₁) o (static_expr_to_expr e₂)
  | SLoad e => Load (static_expr_to_expr e)
  | SStore e₁ e₂ => Store (static_expr_to_expr e₁) (static_expr_to_expr e₂)
  | SIf e e₁ e₂ => If (static_expr_to_expr e) (static_expr_to_expr e₁) (static_expr_to_expr e₂)
  | SLetE v e₁ e₂ => LetE v (static_expr_to_expr e₁) (static_expr_to_expr e₂)
  | SCall e args => Call (static_expr_to_expr e) (mapArgs args)
where
  mapArgs : List StaticExpr → List RecExpr
    | [] => []
    | a :: es => static_expr_to_expr a :: mapArgs es

@[simp] theorem static_expr_to_expr_mapArgs (es : List StaticExpr) :
    static_expr_to_expr.mapArgs es = es.map static_expr_to_expr := by
  induction es with
  | nil => rfl
  | cons a es ih => rw [static_expr_to_expr.mapArgs,List.map_cons,ih]

@[rocq_alias dimsum.examples.rec.static_expr_is_static]
theorem static_expr_is_static (e : StaticExpr) : is_static_expr false (static_expr_to_expr e) := by
  induction e using static_expr_ind <;>
    simp only [static_expr_to_expr,static_expr_to_expr_mapArgs,is_static_expr,is_static_expr_allArgs,
      Bool.and_eq_true,List.all_eq_true,List.forall_mem_map]
  case val v => cases v <;> rfl
  all_goals grind

@[rocq_alias dimsum.examples.rec.expr_to_static_expr]
def expr_to_static_expr : RecExpr → StaticExpr
  | Var v => SVar v
  | Val v => SVal (val_to_static_val v)
  | BinOp e₁ o e₂ => SBinOp (expr_to_static_expr e₁) o (expr_to_static_expr e₂)
  | Load e => SLoad (expr_to_static_expr e)
  | Store e₁ e₂ => SStore (expr_to_static_expr e₁) (expr_to_static_expr e₂)
  | If e e₁ e₂ => SIf (expr_to_static_expr e) (expr_to_static_expr e₁) (expr_to_static_expr e₂)
  | LetE v e₁ e₂ => SLetE v (expr_to_static_expr e₁) (expr_to_static_expr e₂)
  | Call e args => SCall (expr_to_static_expr e) (mapArgs args)
  | _ => SVar []
where
  mapArgs : List RecExpr → List StaticExpr
    | [] => []
    | a :: es => expr_to_static_expr a :: mapArgs es

@[simp] theorem expr_to_static_expr_mapArgs (es : List RecExpr) :
    expr_to_static_expr.mapArgs es = es.map expr_to_static_expr := by
  induction es with
  | nil => rfl
  | cons a es ih => rw [expr_to_static_expr.mapArgs,List.map_cons,ih]

@[rocq_alias dimsum.examples.rec.static_expr_to_expr_to_static_expr]
theorem static_expr_to_expr_to_static_expr (e : RecExpr) (he : is_static_expr false e) :
    static_expr_to_expr (expr_to_static_expr e) = e := by
  induction e using expr_ind <;>
    simp only [is_static_expr,is_static_expr_allArgs,expr_to_static_expr,expr_to_static_expr_mapArgs,
      static_expr_to_expr,static_expr_to_expr_mapArgs,Bool.and_eq_true,List.all_eq_true] at he ⊢
  case val v => cases v <;> first | rfl | contradiction
  case call e args ih ihs =>
    rw [ih he.1,List.map_map,Function.comp_def,List.map_congr_left (g := id) (fun x hx => ihs x hx (he.2 x hx)),List.map_id]
  all_goals grind

@[rocq_alias dimsum.examples.rec.static_fndef]
structure StaticFnDef where
  sfd_args : List Ident
  sfd_static_vars : List (Ident × Int)
  sfd_vars : List (Ident × Int)
  sfd_body : StaticExpr

attribute [rocq_alias dimsum.examples.rec.Build_static_fndef] StaticFnDef.mk
attribute [rocq_alias dimsum.examples.rec.sfd_args] StaticFnDef.sfd_args
attribute [rocq_alias dimsum.examples.rec.sfd_static_vars] StaticFnDef.sfd_static_vars
attribute [rocq_alias dimsum.examples.rec.sfd_vars] StaticFnDef.sfd_vars
attribute [rocq_alias dimsum.examples.rec.sfd_body] StaticFnDef.sfd_body
export StaticFnDef (sfd_args sfd_static_vars sfd_vars sfd_body)

@[rocq_alias dimsum.examples.rec.static_fndef_to_fndef]
def static_fndef_to_fndef (fn : StaticFnDef) : FnDef :=
  ⟨fn.sfd_args,fn.sfd_static_vars,fn.sfd_vars,static_expr_to_expr fn.sfd_body,static_expr_is_static _⟩

@[rocq_alias dimsum.examples.rec.fndef_to_static_fndef]
def fndef_to_static_fndef (fn : FnDef) : StaticFnDef :=
  ⟨fn.fd_args,fn.fd_static_vars,fn.fd_vars,expr_to_static_expr fn.fd_body⟩

@[rocq_alias dimsum.examples.rec.rec_static_init]
def rec_static_init (fns : GMap Ident StaticFnDef) : RecState.{s} :=
  rec_init (PartialMap.map static_fndef_to_fndef fns)

@[rocq_alias dimsum.examples.rec.rec_static_mod]
abbrev rec_static_mod (fns : GMap Ident StaticFnDef) : Module.{s,0} rec_event :=
  ⟨rec_trans,rec_static_init fns⟩

@[rocq_alias dimsum.examples.rec.static_fndef_to_fndef_to_static_fndef]
theorem static_fndef_to_fndef_to_static_fndef (fn : FnDef) :
    static_fndef_to_fndef (fndef_to_static_fndef fn) = fn :=
  (fndef_eq _ _).mpr ⟨rfl,rfl,rfl,static_expr_to_expr_to_static_expr _ fn.fd_static⟩

/-! ## Discovering value prefixes and expression contexts (1964–2066) -/

@[rocq_alias dimsum.examples.rec.AsVals]
class AsVals (es : List RecExpr) (vs : semiOutParam (List RecVal))
    (es' : semiOutParam (Option (RecExpr × List RecExpr))) : Prop where
  as_vals : es = vs.map Val ++ es'.elim [] (fun p => p.1 :: p.2)

attribute [rocq_alias dimsum.examples.rec.Build_AsVals] AsVals.mk
attribute [rocq_alias dimsum.examples.rec.as_vals] AsVals.as_vals
export AsVals (as_vals)

@[rocq_alias dimsum.examples.rec.as_vals_nil]
instance as_vals_nil : AsVals [] [] none := ⟨rfl⟩

@[rocq_alias dimsum.examples.rec.as_vals_cons]
instance as_vals_cons (v : RecVal) (es : List RecExpr) (vs : List RecVal)
    (es' : Option (RecExpr × List RecExpr)) [a : AsVals es vs es'] : AsVals (Val v :: es) (v :: vs) es' :=
  ⟨congrArg (Val v :: ·) a.as_vals⟩

@[rocq_alias dimsum.examples.rec.as_vals_expr_cons]
instance (priority := 950) as_vals_expr_cons (e : RecExpr) (es : List RecExpr) :
    AsVals (e :: es) [] (some (e,es)) := ⟨rfl⟩

@[rocq_alias dimsum.examples.rec.as_vals_fmap]
instance as_vals_fmap (vs : List RecVal) : AsVals (vs.map Val) vs none :=
  ⟨(List.append_nil _).symm⟩

section PrefixSearch
variable {es : List RecExpr} {vs : List RecVal} {o : Option (RecExpr × List RecExpr)}

instance [h : AsVals es vs o] : RuleResult (fun xs => AsVals es xs o) vs := ⟨h⟩

@[default_instance] theorem AsVals.knownRest
    [h : RuleResult (fun xs => AsVals es xs o) vs] : AsVals es vs o := h.selected

-- Rocq's ! - ! mode requires both input heads, while the tail, the
-- expression inside Some and the value prefix may each contain holes.
-- Keep the constructor as an input so a default cannot invent it.
class AsVals.Head {α : Type} (f g : α) : Prop where
  eq : f = g

instance {α : Type} {f : α} : AsVals.Head f f := ⟨rfl⟩

variable {cons : RecExpr → List RecExpr → List RecExpr}
variable {some' : RecExpr × List RecExpr → Option (RecExpr × List RecExpr)}

-- Recurse on the tail of the matched cons. A free tail metavariable
-- here could itself be expanded by the default before cons is known.
@[default_instance] theorem AsVals.next {v : RecVal} [c : AsVals.Head cons List.cons]
    [h : AsVals (List.tail (cons (Val v) es)) vs o] : AsVals (cons (Val v) es) (v :: vs) o := by
  rw [c.eq] at h ⊢
  exact @as_vals_cons _ v es vs o h

@[default_instance low] theorem AsVals.here {e : RecExpr} [c : AsVals.Head cons List.cons]
    [s : AsVals.Head some' some] : AsVals (cons e es) [] (some' (e,es)) := by
  rw [c.eq,s.eq]
  exact as_vals_expr_cons _ _

end PrefixSearch

@[rocq_alias dimsum.examples.rec.RecExprFill]
class RecExprFill (e : RecExpr) (K : semiOutParam (List ExprEctx)) (e' : semiOutParam RecExpr) : Prop where
  rec_expr_fill_proof : e = expr_fill K e'

attribute [rocq_alias dimsum.examples.rec.Build_RecExprFill] RecExprFill.mk
attribute [rocq_alias dimsum.examples.rec.rec_expr_fill_proof] RecExprFill.rec_expr_fill_proof
export RecExprFill (rec_expr_fill_proof)

section FillSearch

variable {e r : RecExpr} {K : List ExprEctx}

instance {A : Type _} {key : List ExprEctx → RecExpr → A} [h : RecExprFill e K r] :
    RuleResults (RecExprFill e) key (key K r) K r := ⟨h⟩

@[default_instance] theorem RecExprFill.byContext
    [h : RuleResults (RecExprFill e) (fun L _ => L) K K r] : RecExprFill e K r := h.selected

@[default_instance] theorem RecExprFill.byRedex
    [h : RuleResults (RecExprFill e) (fun _ a => a) r K r] : RecExprFill e K r := h.selected

@[default_instance low] theorem RecExprFill.select
    [h : RuleResults (RecExprFill e) (fun _ _ => ()) () K r] : RecExprFill e K r := h.selected

-- The rules below accumulate contexts with append. Instance search cannot
-- unfold List.append to compare a caller's already flattened context.
class RecExprFill.Append (L R : List ExprEctx) (K : semiOutParam (List ExprEctx)) : Prop where
  eq : L ++ R = K

namespace RecExprFill

variable {i : ExprEctx} {L R M : List ExprEctx}

instance : Append [] K K := ⟨rfl⟩
instance (priority := low) : Append K [] K := ⟨List.append_nil _⟩
instance [h : Append L R K] : Append (i :: L) R (i :: K) :=
  ⟨congrArg (i :: ·) h.eq⟩
instance [h : Append M R K] {N} [h' : Append L K N] : Append (L ++ M) R N :=
  ⟨by rw [List.append_assoc,h.eq,h'.eq]⟩

instance (priority := 850) filled : RecExprFill (expr_fill K r) K r := ⟨rfl⟩

instance (priority := 840) filledAppend [a : Append (L ++ R) [] K] :
    RecExprFill (expr_fill (L ++ R) r) K r := ⟨by rw [show L ++ R = K by simpa using a.eq]⟩

-- Only the conclusion has a cons. Search for the unflattened context
-- must use a structural rule, even when the requested redex repeats.
instance (priority := 800) cons [h : RecExprFill e (L ++ R) r] [a : Append (L ++ R) [] (i :: K)] :
    RecExprFill e (i :: K) r := ⟨by
      rw [← show L ++ R = i :: K by simpa using a.eq]
      exact h.rec_expr_fill_proof⟩

end RecExprFill
end FillSearch

@[rocq_alias dimsum.examples.rec.rec_expr_fill_end]
instance (priority := 900) rec_expr_fill_end (e : RecExpr) : RecExprFill e [] e := ⟨rfl⟩

@[rocq_alias dimsum.examples.rec.rec_expr_fill_expr_fill]
instance rec_expr_fill_expr_fill (e : RecExpr) (K K' : List ExprEctx) (e' : RecExpr)
    [he : RecExprFill e K' e'] : RecExprFill (expr_fill K e) (K' ++ K) e' where
  rec_expr_fill_proof := by rw [expr_fill_app,he.rec_expr_fill_proof]

@[rocq_alias dimsum.examples.rec.rec_expr_fill_BinOpL]
instance rec_expr_fill_BinOpL (e₁ e₂ : RecExpr) (op : RecBinOp) (K : List ExprEctx) (e' : RecExpr)
    [he : RecExprFill e₁ K e'] : RecExprFill (BinOp e₁ op e₂) (K ++ [BinOpLCtx op e₂]) e' where
  rec_expr_fill_proof := by rw [expr_fill_app,he.rec_expr_fill_proof]; rfl

@[rocq_alias dimsum.examples.rec.rec_expr_fill_BinOpR]
instance rec_expr_fill_BinOpR (v₁ : RecVal) (e₂ : RecExpr) (op : RecBinOp) (K : List ExprEctx) (e' : RecExpr)
    [he : RecExprFill e₂ K e'] : RecExprFill (BinOp (Val v₁) op e₂) (K ++ [BinOpRCtx v₁ op]) e' where
  rec_expr_fill_proof := by rw [expr_fill_app,he.rec_expr_fill_proof]; rfl

@[rocq_alias dimsum.examples.rec.rec_expr_fill_Load]
instance rec_expr_fill_Load (e₁ : RecExpr) (K : List ExprEctx) (e' : RecExpr)
    [he : RecExprFill e₁ K e'] : RecExprFill (Load e₁) (K ++ [LoadCtx]) e' where
  rec_expr_fill_proof := by rw [expr_fill_app,he.rec_expr_fill_proof]; rfl

@[rocq_alias dimsum.examples.rec.rec_expr_fill_StoreL]
instance rec_expr_fill_StoreL (e₁ e₂ : RecExpr) (K : List ExprEctx) (e' : RecExpr)
    [he : RecExprFill e₁ K e'] : RecExprFill (Store e₁ e₂) (K ++ [StoreLCtx e₂]) e' where
  rec_expr_fill_proof := by rw [expr_fill_app,he.rec_expr_fill_proof]; rfl

@[rocq_alias dimsum.examples.rec.rec_expr_fill_StoreR]
instance rec_expr_fill_StoreR (v₁ : RecVal) (e₂ : RecExpr) (K : List ExprEctx) (e' : RecExpr)
    [he : RecExprFill e₂ K e'] : RecExprFill (Store (Val v₁) e₂) (K ++ [StoreRCtx v₁]) e' where
  rec_expr_fill_proof := by rw [expr_fill_app,he.rec_expr_fill_proof]; rfl

@[rocq_alias dimsum.examples.rec.rec_expr_fill_FreeA]
instance rec_expr_fill_FreeA (e₁ : RecExpr) (K : List ExprEctx) (e' : RecExpr) (ls : List (Loc × Int))
    [he : RecExprFill e₁ K e'] : RecExprFill (FreeA ls e₁) (K ++ [FreeACtx ls]) e' where
  rec_expr_fill_proof := by rw [expr_fill_app,he.rec_expr_fill_proof]; rfl

@[rocq_alias dimsum.examples.rec.rec_expr_fill_If]
instance rec_expr_fill_If (e e₂ e₃ : RecExpr) (K : List ExprEctx) (e' : RecExpr)
    [he : RecExprFill e K e'] : RecExprFill (If e e₂ e₃) (K ++ [IfCtx e₂ e₃]) e' where
  rec_expr_fill_proof := by rw [expr_fill_app,he.rec_expr_fill_proof]; rfl

@[rocq_alias dimsum.examples.rec.rec_expr_fill_LetE]
instance rec_expr_fill_LetE (v : Ident) (e₁ e₂ : RecExpr) (K : List ExprEctx) (e' : RecExpr)
    [he : RecExprFill e₁ K e'] : RecExprFill (LetE v e₁ e₂) (K ++ [LetECtx v e₂]) e' where
  rec_expr_fill_proof := by rw [expr_fill_app,he.rec_expr_fill_proof]; rfl

@[rocq_alias dimsum.examples.rec.rec_expr_fill_CallL]
instance rec_expr_fill_CallL (e : RecExpr) (K : List ExprEctx) (e' : RecExpr) (es : List RecExpr)
    [he : RecExprFill e K e'] : RecExprFill (Call e es) (K ++ [CallLCtx es]) e' where
  rec_expr_fill_proof := by rw [expr_fill_app,he.rec_expr_fill_proof]; rfl

@[rocq_alias dimsum.examples.rec.rec_expr_fill_Call]
instance rec_expr_fill_Call (e : RecExpr) (K : List ExprEctx) (e' : RecExpr) (v : RecVal)
    (es : List RecExpr) (vs : List RecVal) (es' : List RecExpr) [a : AsVals es vs (some (e,es'))]
    [he : RecExprFill e K e'] : RecExprFill (Call (Val v) es) (K ++ [CallCtx v vs es']) e' where
  rec_expr_fill_proof := by rw [expr_fill_app,a.as_vals,he.rec_expr_fill_proof]; rfl

@[rocq_alias dimsum.examples.rec.rec_expr_fill_ReturnExt]
instance rec_expr_fill_ReturnExt (b : Bool) (e : RecExpr) (K : List ExprEctx) (e' : RecExpr)
    [he : RecExprFill e K e'] : RecExprFill (ReturnExt b e) (K ++ [ReturnExtCtx b]) e' where
  rec_expr_fill_proof := by rw [expr_fill_app,he.rec_expr_fill_proof]; rfl

/-! ## Step instances (2069–2395) -/

@[rocq_alias dimsum.examples.rec.rec_step_Var_s]
instance rec_step_Var_s (fns : GMap Ident FnDef) (h : HeapState) (ς : label_state)
    (e : RecExpr) (K : List ExprEctx) (v : Ident)
    [he : RecExprFill e K (Var v)] :
    TStepS rec_trans.{s} (Rec e h ς fns) (fun G => G none (fun _ => True)) where
  tsteps_proof G hg := by
    refine ⟨_,_,hg,?_⟩
    intro G' h'
    rw [he.rec_expr_fill_proof]
    apply steps_spec_step_end rec_trans _ _ _ _ (Ectx_step (K := K) rfl VarES)
    rintro _ ⟨_,_,_,_,h,_⟩
    contradiction

@[rocq_alias dimsum.examples.rec.rec_step_Val_i]
instance rec_step_Val_i (fns : GMap Ident FnDef) (h : HeapState) (ς : label_state) (v : RecVal) :
    TStepI rec_trans.{s} (Rec (Val v) h ς fns) (fun G => G false none (fun _ => True)) where
  tstepi_proof _ _ := by
    apply steps_impl_step_end
    intro κ P hp
    cases hp with
    | @Ectx_step K _ _ _ _ _ _ _ he hs =>
      cases K using FromMathlib.List.reverseRec with
      | nil => cases he; cases hs
      | append_singleton K Ki =>
        rw [expr_fill_app] at he
        cases Ki <;> contradiction

@[rocq_alias dimsum.examples.rec.rec_step_Waiting_i]
instance rec_step_Waiting_i (fns : GMap Ident FnDef) (h : HeapState) (ς : label_state)
    (K : List ExprEctx) (e : RecExpr) (b : Bool)
    [he : RecExprFill e K (Waiting b)] :
    TStepI rec_trans.{s} (Rec e h ς fns) (fun G =>
      (∀ f fn vs h' ς', fns !! f = some fn →
        G true (¿ERCall f vs h' ς') (fun G' =>
          G' (Rec (expr_fill K (ReturnExt b (Call (Val (ValFn f)) (vs.map Val)))) h' ς' fns))) ∧
      ∀ v h' ς', b → G true (¿ERReturn v h' ς') (fun G' => G' (Rec (expr_fill K (Val v)) h' ς' fns))) where
  tstepi_proof G hg := by
    rw [he.rec_expr_fill_proof]
    apply steps_impl_step_end
    intro κ P hp
    obtain ⟨_,hs,rfl⟩ := prim_step_inv_head K _ _ _ _ _ _ hp (by solve_sub_redexes_are_values) rfl
    cases hs with
    | RecvCallS hf =>
      refine ⟨true,_,hg.1 _ _ _ _ _ hf,id,?_⟩
      exact fun _ hx => ⟨_,⟨_,_,_,_,rfl,rfl⟩,hx⟩
    | RecvReturnS =>
      refine ⟨true,_,hg.2 _ _ _ rfl,id,?_⟩
      exact fun _ hx => ⟨_,⟨_,_,_,_,rfl,rfl⟩,hx⟩

@[rocq_alias dimsum.examples.rec.rec_step_Waiting_s]
instance rec_step_Waiting_s (fns : GMap Ident FnDef) (h : HeapState) (ς : label_state)
    (e : RecExpr) (K : List ExprEctx) (b : Bool)
    [he : RecExprFill e K (Waiting b)] :
    TStepS rec_trans.{s} (Rec e h ς fns) (fun G =>
      (∃ f fn vs h' ς', fns !! f = some fn ∧
        G (¿ERCall f vs h' ς') (fun G' =>
          G' (Rec (expr_fill K (ReturnExt b (Call (Val (ValFn f)) (vs.map Val)))) h' ς' fns))) ∨
      ∃ v h' ς', b ∧ G (¿ERReturn v h' ς') (fun G' => G' (Rec (expr_fill K (Val v)) h' ς' fns))) where
  tsteps_proof G hg := by
    rw [he.rec_expr_fill_proof]
    rcases hg with ⟨f,fn,vs,h',ς',hf,hg⟩ | ⟨v,h',ς',hb,hg⟩
    · refine ⟨_,_,hg,?_⟩
      intro G' hx
      apply steps_spec_step_end rec_trans _ _ _ _ (Ectx_step (K := K) rfl (RecvCallS hf))
      rintro _ ⟨_,_,_,_,he,rfl⟩
      cases he
      exact hx
    subst b
    refine ⟨_,_,hg,?_⟩
    intro G' hx
    apply steps_spec_step_end rec_trans _ _ _ _ (Ectx_step (K := K) rfl RecvReturnS)
    rintro _ ⟨_,_,_,_,he,rfl⟩
    cases he
    exact hx

@[rocq_alias dimsum.examples.rec.rec_step_ReturnExt_i]
instance rec_step_ReturnExt_i (fns : GMap Ident FnDef) (h : HeapState) (ς : label_state)
    (e : RecExpr) (K : List ExprEctx) (b : Bool) (v : RecVal)
    [he : RecExprFill e K (ReturnExt b (Val v))] :
    TStepI rec_trans.{s} (Rec e h ς fns) (fun G =>
      G true (¡ERReturn v h ς) (fun G' => G' (Rec (expr_fill K (Waiting b)) h ς fns))) where
  tstepi_proof G hg := by
    rw [he.rec_expr_fill_proof]
    apply steps_impl_step_end
    intro κ P hp
    obtain ⟨_,hs,rfl⟩ := prim_step_inv_head K _ _ _ _ _ _ hp (by solve_sub_redexes_are_values) rfl
    cases hs
    refine ⟨true,_,hg,id,?_⟩
    exact fun _ hx => ⟨_,⟨_,_,_,_,rfl,rfl⟩,hx⟩

@[rocq_alias dimsum.examples.rec.rec_step_ReturnExt_s]
instance rec_step_ReturnExt_s (fns : GMap Ident FnDef) (h : HeapState) (ς : label_state)
    (e : RecExpr) (K : List ExprEctx) (b : Bool) (v : RecVal)
    [he : RecExprFill e K (ReturnExt b (Val v))] :
    TStepS rec_trans.{s} (Rec e h ς fns) (fun G =>
      G (¡ERReturn v h ς) (fun G' => G' (Rec (expr_fill K (Waiting b)) h ς fns))) where
  tsteps_proof G hg := by
    refine ⟨_,_,hg,?_⟩
    intro G' h'
    rw [he.rec_expr_fill_proof]
    apply steps_spec_step_end rec_trans _ _ _ _ (Ectx_step (K := K) rfl ReturnS)
    rintro _ ⟨_,_,_,_,he,rfl⟩
    cases he
    exact h'

theorem call_values (v : RecVal) (vs : List RecVal) :
    sub_redexes_are_values (Call (Val v) (vs.map Val)) := by
  apply sub_redexes_are_values_item
  intro Ki e he
  cases Ki <;> simp [expr_fill_item] at he
  · rw [← he.1]; rfl
  exact list_expr_val_inv _ _ _ _ he.2

@[rocq_alias dimsum.examples.rec.rec_step_Call_i]
instance rec_step_Call_i (fns : GMap Ident FnDef) (h : HeapState) (ς : label_state)
    (e : RecExpr) (K : List ExprEctx) (f : Ident) (vs : List RecVal) (es : List RecExpr)
    [he : RecExprFill e K (Call (Val (ValFn f)) es)] [av : AsVals es vs none] :
    TStepI rec_trans.{s} (Rec e h ς fns) (fun G =>
      (∀ fn ς', fns !! f = some fn → label_state_call f ς ς' →
        G true none (fun G' => vs.length = fn.fd_args.length ∧
          G' (Rec (expr_fill K (AllocA fn.fd_vars (subst_static f fn.fd_static_vars
            (static_labels f (fn.fd_static_vars.map Prod.snd) ς') (subst_l fn.fd_args vs fn.fd_body)))) h ς' fns))) ∧
      (fns !! f = none → G true (¡ERCall f vs h ς) (fun G' =>
        G' (Rec (expr_fill K (Waiting true)) h ς fns)))) where
  tstepi_proof G hg := by
    have hab := av.as_vals
    change es = vs.map Val ++ [] at hab
    rw [List.append_nil] at hab
    rw [he.rec_expr_fill_proof,hab]
    apply steps_impl_step_end
    intro κ P hp
    obtain ⟨_,hs,rfl⟩ := prim_step_inv_head K _ _ _ _ _ _ hp (call_values _ _) rfl
    generalize hv : vs.map Val = args at hs
    cases hs with
    | CallUbS hv' => contradiction
    | CallInternalS hf hc =>
      have he := (List.map_inj_right (f := Val) (fun _ _ => val_inj.inj _ _)).mp hv
      cases he
      refine ⟨true,_,hg.1 _ _ hf hc,id,?_⟩
      rintro G' ⟨hl,hx⟩
      exact ⟨_,⟨_,_,_,_,⟨hl,rfl⟩,rfl⟩,hx⟩
    | CallExternalS hf =>
      have he := (List.map_inj_right (f := Val) (fun _ _ => val_inj.inj _ _)).mp hv
      cases he
      refine ⟨true,_,hg.2 hf,id,?_⟩
      exact fun _ hx => ⟨_,⟨_,_,_,_,rfl,rfl⟩,hx⟩

@[rocq_alias dimsum.examples.rec.rec_step_Call_s]
instance (priority := 995) rec_step_Call_s (fns : GMap Ident FnDef) (h : HeapState) (ς : label_state)
    (e : RecExpr) (K : List ExprEctx) (f : Ident) (vs : List RecVal) {es : List RecExpr}
    [he : RecExprFill e K (Call (Val (ValFn f)) es)] [av : AsVals es vs none] :
    TStepS rec_trans.{s} (Rec e h ς fns) (fun G =>
      (∃ fn ς', fns !! f = some fn ∧ label_state_call f ς ς' ∧
        G none (fun G' => vs.length = fn.fd_args.length →
          G' (Rec (expr_fill K (AllocA fn.fd_vars (subst_static f fn.fd_static_vars
            (static_labels f (fn.fd_static_vars.map Prod.snd) ς') (subst_l fn.fd_args vs fn.fd_body)))) h ς' fns))) ∨
      (fns !! f = none ∧ G (¡ERCall f vs h ς) (fun G' =>
        G' (Rec (expr_fill K (Waiting true)) h ς fns)))) where
  tsteps_proof G hg := by
    have hab := av.as_vals
    change es = vs.map Val ++ [] at hab
    rw [List.append_nil] at hab
    rw [he.rec_expr_fill_proof,hab]
    rcases hg with ⟨fn,ς',hf,hc,hg⟩ | ⟨hf,hg⟩
    · refine ⟨_,_,hg,?_⟩
      intro G' hx
      apply steps_spec_step_end rec_trans _ _ _ _ (Ectx_step (K := K) rfl (CallInternalS hf hc))
      rintro _ ⟨_,_,_,_,⟨hl,he⟩,rfl⟩
      cases he
      exact hx hl
    refine ⟨_,_,hg,?_⟩
    intro G' hx
    apply steps_spec_step_end rec_trans _ _ _ _ (Ectx_step (K := K) rfl (CallExternalS hf))
    rintro _ ⟨_,_,_,_,he,rfl⟩
    cases he
    exact hx

@[rocq_alias dimsum.examples.rec.rec_step_Call_Ub_s]
instance (priority := 990) rec_step_Call_Ub_s (fns : GMap Ident FnDef) (h : HeapState) (ς : label_state)
    (e : RecExpr) (K : List ExprEctx) (v : RecVal) (vs : List RecVal) {es : List RecExpr}
    [he : RecExprFill e K (Call (Val v) es)] [av : AsVals es vs none] :
    TStepS rec_trans.{s} (Rec e h ς fns) (fun G =>
      G none (fun G' => ∀ f, v = ValFn f →
        G' (Rec (expr_fill K (Call (Val (ValFn f)) es)) h ς fns))) where
  tsteps_proof G hg := by
    have hab := av.as_vals
    change es = vs.map Val ++ [] at hab
    rw [List.append_nil] at hab
    rw [he.rec_expr_fill_proof,hab]
    rw [hab] at hg
    refine ⟨_,_,hg,?_⟩
    intro G' hx
    cases hv : val_to_fn v with
    | some f =>
      cases v <;> simp [val_to_fn] at hv
      exact steps_spec_end _ _ _ (hx _ rfl)
    | none =>
      apply steps_spec_step_end rec_trans _ _ _ _ (Ectx_step (K := K) rfl (CallUbS hv))
      rintro _ ⟨_,_,_,_,h,_⟩
      contradiction

@[rocq_alias dimsum.examples.rec.rec_step_Binop_i]
instance (priority := 990) rec_step_Binop_i (fns : GMap Ident FnDef) (h : HeapState) (ς : label_state)
    (e : RecExpr) (K : List ExprEctx) (v₁ v₂ : RecVal) (op : RecBinOp)
    [he : RecExprFill e K (BinOp (Val v₁) op (Val v₂))] :
    TStepI rec_trans.{s} (Rec e h ς fns) (fun G =>
      G true none (fun G' => ∃ v', eval_binop op v₁ v₂ = some v' ∧
        G' (Rec (expr_fill K (Val v')) h ς fns))) where
  tstepi_proof G hg := by
    rw [he.rec_expr_fill_proof]
    apply steps_impl_step_end
    intro κ P hp
    obtain ⟨_,hs,rfl⟩ := prim_step_inv_head K _ _ _ _ _ _ hp (by solve_sub_redexes_are_values) rfl
    cases hs
    refine ⟨true,_,hg,id,?_⟩
    rintro G' ⟨v,hv,hx⟩
    exact ⟨_,⟨_,_,_,_,⟨v,hv,rfl⟩,rfl⟩,hx⟩

@[rocq_alias dimsum.examples.rec.rec_step_Binop_s]
instance (priority := 990) rec_step_Binop_s (fns : GMap Ident FnDef) (h : HeapState) (ς : label_state)
    (e : RecExpr) (K : List ExprEctx) (v₁ v₂ : RecVal) (op : RecBinOp)
    [he : RecExprFill e K (BinOp (Val v₁) op (Val v₂))] :
    TStepS rec_trans.{s} (Rec e h ς fns) (fun G =>
      G none (fun G' => ∀ v', eval_binop op v₁ v₂ = some v' →
        G' (Rec (expr_fill K (Val v')) h ς fns))) where
  tsteps_proof G hg := by
    refine ⟨_,_,hg,?_⟩
    intro G' h'
    rw [he.rec_expr_fill_proof]
    apply steps_spec_step_end rec_trans _ _ _ _ (Ectx_step (K := K) rfl BinOpS)
    rintro _ ⟨_,_,_,_,⟨v,hv,he⟩,rfl⟩
    cases he
    exact h' v hv

@[rocq_alias dimsum.examples.rec.rec_step_BinopAdd_i]
instance (priority := 995) rec_step_BinopAdd_i (fns : GMap Ident FnDef) (h : HeapState) (ς : label_state)
    (e : RecExpr) (K : List ExprEctx) (n₁ n₂ : Int)
    [he : RecExprFill e K (BinOp (Val (ValNum n₁)) AddOp (Val (ValNum n₂)))] :
    TStepI rec_trans.{s} (Rec e h ς fns) (fun G =>
      G true none (fun G' => G' (Rec (expr_fill K (Val (ValNum (n₁ + n₂)))) h ς fns))) where
  tstepi_proof G hg := by
    rw [he.rec_expr_fill_proof]
    tstep_i
    intro b Q hb
    refine ⟨_,rfl,?_⟩
    intro hq
    exact ⟨true,_,hg,hb,fun _ hx => ⟨_,hq,hx⟩⟩

@[rocq_alias dimsum.examples.rec.rec_step_BinopAdd_s]
instance (priority := 995) rec_step_BinopAdd_s (fns : GMap Ident FnDef) (h : HeapState) (ς : label_state)
    (e : RecExpr) (K : List ExprEctx) (v₁ v₂ : RecVal)
    [he : RecExprFill e K (BinOp (Val v₁) AddOp (Val v₂))] :
    TStepS rec_trans.{s} (Rec e h ς fns) (fun G =>
      G none (fun G' => ∀ n₁ n₂, v₁ = ValNum n₁ → v₂ = ValNum n₂ →
        G' (Rec (expr_fill K (Val (ValNum (n₁ + n₂)))) h ς fns))) where
  tsteps_proof G hg := by
    refine ⟨_,_,hg,?_⟩
    intro G' h'
    rw [he.rec_expr_fill_proof]
    tstep_s
    refine ⟨rfl,?_⟩
    intro v hv
    cases v₁ <;> cases v₂ <;> try contradiction
    cases hv
    exact h' _ _ rfl rfl

@[rocq_alias dimsum.examples.rec.rec_step_BinopOffset_i]
instance (priority := 995) rec_step_BinopOffset_i (fns : GMap Ident FnDef) (h : HeapState) (ς : label_state)
    (e : RecExpr) (K : List ExprEctx) (l : Loc) (ι : label) (z : Int)
    [he : RecExprFill e K (BinOp (Val (ValLoc l ι)) OffsetOp (Val (ValNum z)))] :
    TStepI rec_trans.{s} (Rec e h ς fns) (fun G =>
      G true none (fun G' => G' (Rec (expr_fill K (Val (ValLoc (l +ₗ z) ι))) h ς fns))) where
  tstepi_proof G hg := by
    rw [he.rec_expr_fill_proof]
    tstep_i
    intro b Q hb
    refine ⟨_,rfl,?_⟩
    intro hq
    exact ⟨true,_,hg,hb,fun _ hx => ⟨_,hq,hx⟩⟩

@[rocq_alias dimsum.examples.rec.rec_step_BinopOffset_s]
instance (priority := 995) rec_step_BinopOffset_s (fns : GMap Ident FnDef) (h : HeapState) (ς : label_state)
    (e : RecExpr) (K : List ExprEctx) (v₁ v₂ : RecVal)
    [he : RecExprFill e K (BinOp (Val v₁) OffsetOp (Val v₂))] :
    TStepS rec_trans.{s} (Rec e h ς fns) (fun G =>
      G none (fun G' => ∀ l ι z, v₁ = ValLoc l ι → v₂ = ValNum z →
        G' (Rec (expr_fill K (Val (ValLoc (l +ₗ z) ι))) h ς fns))) where
  tsteps_proof G hg := by
    refine ⟨_,_,hg,?_⟩
    intro G' h'
    rw [he.rec_expr_fill_proof]
    tstep_s
    refine ⟨rfl,?_⟩
    intro v hv
    cases v₁ <;> cases v₂ <;> try contradiction
    cases hv
    exact h' _ _ _ rfl rfl

@[rocq_alias dimsum.examples.rec.rec_step_Load_i]
instance rec_step_Load_i (fns : GMap Ident FnDef) (h : HeapState) (ς : label_state)
    (e : RecExpr) (K : List ExprEctx) (l : Loc) (ι : label)
    [he : RecExprFill e K (Load (Val (ValLoc l ι)))] :
    TStepI rec_trans.{s} (Rec e h ς fns) (fun G =>
      G true none (fun G' => ∃ v', h.h_heap !! l = some v' ∧
        G' (Rec (expr_fill K (Val v')) h ς fns))) where
  tstepi_proof G hg := by
    rw [he.rec_expr_fill_proof]
    apply steps_impl_step_end
    intro κ P hp
    obtain ⟨_,hs,rfl⟩ := prim_step_inv_head K _ _ _ _ _ _ hp (by solve_sub_redexes_are_values) rfl
    cases hs
    refine ⟨true,_,hg,id,?_⟩
    rintro G' ⟨v,hv,hx⟩
    exact ⟨_,⟨_,_,_,_,⟨l,v,rfl,hv,rfl⟩,rfl⟩,hx⟩

@[rocq_alias dimsum.examples.rec.rec_step_Load_s]
instance rec_step_Load_s (fns : GMap Ident FnDef) (h : HeapState) (ς : label_state)
    (e : RecExpr) (K : List ExprEctx) (v : RecVal)
    [he : RecExprFill e K (Load (Val v))] :
    TStepS rec_trans.{s} (Rec e h ς fns) (fun G =>
      G none (fun G' => ∀ l ι v', v = ValLoc l ι → h.h_heap !! l = some v' →
        G' (Rec (expr_fill K (Val v')) h ς fns))) where
  tsteps_proof G hg := by
    refine ⟨_,_,hg,?_⟩
    intro G' h'
    rw [he.rec_expr_fill_proof]
    apply steps_spec_step_end rec_trans _ _ _ _ (Ectx_step (K := K) rfl LoadS)
    rintro _ ⟨_,_,_,_,⟨l,v',hl,hv,he⟩,rfl⟩
    cases he
    cases v <;> try contradiction
    cases hl
    exact h' _ _ _ rfl hv

@[rocq_alias dimsum.examples.rec.rec_step_Store_i]
instance rec_step_Store_i (fns : GMap Ident FnDef) (h : HeapState) (ς : label_state)
    (e : RecExpr) (K : List ExprEctx) (l : Loc) (ι : label) (v : RecVal)
    [he : RecExprFill e K (Store (Val (ValLoc l ι)) (Val v))] :
    TStepI rec_trans.{s} (Rec e h ς fns) (fun G =>
      G true none (fun G' => heap_alive h l ∧
        G' (Rec (expr_fill K (Val v)) (heap_update h l v) ς fns))) where
  tstepi_proof G hg := by
    rw [he.rec_expr_fill_proof]
    apply steps_impl_step_end
    intro κ P hp
    obtain ⟨_,hs,rfl⟩ := prim_step_inv_head K _ _ _ _ _ _ hp (by solve_sub_redexes_are_values) rfl
    cases hs
    refine ⟨true,_,hg,id,?_⟩
    rintro G' ⟨ha,hx⟩
    exact ⟨_,⟨_,_,_,_,⟨l,rfl,ha,rfl⟩,rfl⟩,hx⟩

@[rocq_alias dimsum.examples.rec.rec_step_Store_s]
instance rec_step_Store_s (fns : GMap Ident FnDef) (h : HeapState) (ς : label_state)
    (e : RecExpr) (K : List ExprEctx) (v₁ v : RecVal)
    [he : RecExprFill e K (Store (Val v₁) (Val v))] :
    TStepS rec_trans.{s} (Rec e h ς fns) (fun G =>
      G none (fun G' => ∀ l ι, v₁ = ValLoc l ι → heap_alive h l →
        G' (Rec (expr_fill K (Val v)) (heap_update h l v) ς fns))) where
  tsteps_proof G hg := by
    refine ⟨_,_,hg,?_⟩
    intro G' h'
    rw [he.rec_expr_fill_proof]
    apply steps_spec_step_end rec_trans _ _ _ _ (Ectx_step (K := K) rfl StoreS)
    rintro _ ⟨_,_,_,_,⟨l,hl,ha,he⟩,rfl⟩
    cases he
    cases v₁ <;> try contradiction
    cases hl
    exact h' _ _ rfl ha

@[rocq_alias dimsum.examples.rec.rec_step_AllocA_i]
instance rec_step_AllocA_i (fns : GMap Ident FnDef) (h : HeapState) (ς : label_state)
    (e : RecExpr) (K : List ExprEctx) (e' : RecExpr) (vs : List (Ident × Int))
    [he : RecExprFill e K (AllocA vs e')] :
    TStepI rec_trans.{s} (Rec e h ς fns) (fun G => ∀ ls ιs h' ς',
      heap_alloc_list (vs.map Prod.snd) ls h h' →
      label_state_alloc_list (vs.map Prod.snd) ls ιs ς ς' →
      G true none (fun G' => (∀ z ∈ vs.map Prod.snd, 0 < z) ∧
        G' (Rec (expr_fill K (FreeA (ls.zip (vs.map Prod.snd))
          (subst_l (vs.map Prod.fst) (List.zipWith ValLoc ls ιs) e'))) h' ς' fns))) where
  tstepi_proof G hg := by
    rw [he.rec_expr_fill_proof]
    apply steps_impl_step_end
    intro κ P hp
    obtain ⟨_,hs,rfl⟩ := prim_step_inv_head K _ _ _ _ _ _ hp (by solve_sub_redexes_are_values) rfl
    cases hs with
    | AllocAS ha hl =>
      refine ⟨true,_,hg _ _ _ _ ha hl,id,?_⟩
      rintro G' ⟨hp,hx⟩
      exact ⟨_,⟨_,_,_,_,⟨hp,rfl⟩,rfl⟩,hx⟩

@[rocq_alias dimsum.examples.rec.rec_step_Alloc_s]
instance rec_step_Alloc_s (fns : GMap Ident FnDef) (h : HeapState) (ς : label_state)
    (e e' : RecExpr) (K : List ExprEctx) (vs : List (Ident × Int))
    [he : RecExprFill e K (AllocA vs e')] :
    TStepS rec_trans.{s} (Rec e h ς fns) (fun G =>
      G none (fun G' => ∃ ls ιs h' ς', heap_alloc_list (vs.map Prod.snd) ls h h' ∧
        label_state_alloc_list (vs.map Prod.snd) ls ιs ς ς' ∧
        ((∀ z ∈ vs.map Prod.snd, 0 < z) →
        G' (Rec (expr_fill K (FreeA (ls.zip (vs.map Prod.snd))
          (subst_l (vs.map Prod.fst) (List.zipWith ValLoc ls ιs) e'))) h' ς' fns)))) where
  tsteps_proof G hg := by
    refine ⟨_,_,hg,?_⟩
    rintro G' ⟨ls,ιs,h',ς',ha,hl,hx⟩
    rw [he.rec_expr_fill_proof]
    apply steps_spec_step_end rec_trans _ _ _ _ (Ectx_step (K := K) rfl (AllocAS ha hl))
    rintro _ ⟨_,_,_,_,⟨hp,he⟩,rfl⟩
    cases he
    exact hx hp

@[rocq_alias dimsum.examples.rec.rec_step_FreeA_i]
instance rec_step_FreeA_i (fns : GMap Ident FnDef) (h : HeapState) (ς : label_state)
    (e : RecExpr) (K : List ExprEctx) (v : RecVal) (ls : List (Loc × Int))
    [he : RecExprFill e K (FreeA ls (Val v))] :
    TStepI rec_trans.{s} (Rec e h ς fns) (fun G =>
      G true none (fun G' => ∃ h' ς', heap_free_list ls h h' ∧ label_state_free_list ls ς ς' ∧
        G' (Rec (expr_fill K (Val v)) h' ς' fns))) where
  tstepi_proof G hg := by
    rw [he.rec_expr_fill_proof]
    apply steps_impl_step_end
    intro κ P hp
    obtain ⟨_,hs,rfl⟩ := prim_step_inv_head K _ _ _ _ _ _ hp (by solve_sub_redexes_are_values) rfl
    cases hs
    refine ⟨true,_,hg,id,?_⟩
    rintro G' ⟨h',ς',hh,hl,hx⟩
    exact ⟨_,⟨_,_,_,_,⟨h',ς',hh,hl,rfl⟩,rfl⟩,hx⟩

@[rocq_alias dimsum.examples.rec.rec_step_FreeA_s]
instance rec_step_FreeA_s (fns : GMap Ident FnDef) (h : HeapState) (ς : label_state)
    (e : RecExpr) (K : List ExprEctx) (ls : List (Loc × Int)) (v : RecVal)
    [he : RecExprFill e K (FreeA ls (Val v))] :
    TStepS rec_trans.{s} (Rec e h ς fns) (fun G =>
      G none (fun G' => ∀ h' ς', heap_free_list ls h h' → label_state_free_list ls ς ς' →
        G' (Rec (expr_fill K (Val v)) h' ς' fns))) where
  tsteps_proof G hg := by
    refine ⟨_,_,hg,?_⟩
    intro G' h'
    rw [he.rec_expr_fill_proof]
    apply steps_spec_step_end rec_trans _ _ _ _ (Ectx_step (K := K) rfl FreeAS)
    rintro _ ⟨_,_,_,_,⟨_,_,hh,hl,he⟩,rfl⟩
    cases he
    exact h' _ _ hh hl

@[rocq_alias dimsum.examples.rec.rec_step_LetE_i]
instance rec_step_LetE_i (fns : GMap Ident FnDef) (h : HeapState) (ς : label_state)
    (e : RecExpr) (K : List ExprEctx) (x : Ident) (v : RecVal) (e₁ : RecExpr)
    [he : RecExprFill e K (LetE x (Val v) e₁)] :
    TStepI rec_trans.{s} (Rec e h ς fns) (fun G =>
      G true none (fun G' => G' (Rec (expr_fill K (subst x v e₁)) h ς fns))) where
  tstepi_proof G hg := by
    rw [he.rec_expr_fill_proof]
    apply steps_impl_step_end
    intro κ P hp
    obtain ⟨_,hs,rfl⟩ := prim_step_inv_head K _ _ _ _ _ _ hp (by solve_sub_redexes_are_values) rfl
    cases hs
    refine ⟨true,_,hg,id,?_⟩
    exact fun _ hx => ⟨_,⟨_,_,_,_,rfl,rfl⟩,hx⟩

@[rocq_alias dimsum.examples.rec.rec_step_LetE_s]
instance rec_step_LetE_s (fns : GMap Ident FnDef) (h : HeapState) (ς : label_state)
    (e : RecExpr) (K : List ExprEctx) (x : Ident) (v : RecVal) (e₁ : RecExpr)
    [he : RecExprFill e K (LetE x (Val v) e₁)] :
    TStepS rec_trans.{s} (Rec e h ς fns) (fun G =>
      G none (fun G' => G' (Rec (expr_fill K (subst x v e₁)) h ς fns))) where
  tsteps_proof G hg := by
    refine ⟨_,_,hg,?_⟩
    intro G' h'
    rw [he.rec_expr_fill_proof]
    apply steps_spec_step_end rec_trans _ _ _ _ (Ectx_step (K := K) rfl LetS)
    rintro _ ⟨_,_,_,_,he,rfl⟩
    cases he
    exact h'

@[rocq_alias dimsum.examples.rec.rec_step_If_i]
instance (priority := 990) rec_step_If_i (fns : GMap Ident FnDef) (h : HeapState) (ς : label_state)
    (b : Bool) (K : List ExprEctx) (e₁ e₂ : RecExpr) {e : RecExpr}
    [he : RecExprFill e K (If (Val (ValBool b)) e₁ e₂)] :
    TStepI rec_trans.{s} (Rec e h ς fns) (fun G =>
      G true none (fun G' => G' (Rec (expr_fill K (if b then e₁ else e₂)) h ς fns))) where
  tstepi_proof G hg := by
    rw [he.rec_expr_fill_proof]
    apply steps_impl_step_end
    intro κ P hp
    obtain ⟨_,hs,rfl⟩ := prim_step_inv_head K _ _ _ _ _ _ hp (by solve_sub_redexes_are_values) rfl
    cases hs
    refine ⟨true,_,hg,id,?_⟩
    exact fun _ hx => ⟨_,⟨_,_,_,_,⟨b,rfl,rfl⟩,rfl⟩,hx⟩

@[rocq_alias dimsum.examples.rec.rec_step_If_s]
instance (priority := 990) rec_step_If_s (fns : GMap Ident FnDef) (h : HeapState) (ς : label_state)
    (v : RecVal) (K : List ExprEctx) (e₁ e₂ : RecExpr) {e : RecExpr}
    [he : RecExprFill e K (If (Val v) e₁ e₂)] :
    TStepS rec_trans.{s} (Rec e h ς fns) (fun G =>
      G none (fun G' => ∀ b, v = ValBool b →
        G' (Rec (expr_fill K (if b then e₁ else e₂)) h ς fns))) where
  tsteps_proof G hg := by
    refine ⟨_,_,hg,?_⟩
    intro G' h'
    rw [he.rec_expr_fill_proof]
    apply steps_spec_step_end rec_trans _ _ _ _ (Ectx_step (K := K) rfl IfS)
    rintro _ ⟨_,_,_,_,⟨b,hb,he⟩,rfl⟩
    cases he
    cases v <;> try contradiction
    cases hb
    exact h' _ rfl

/-! ## Call and return proof principles (2397–2626) -/

@[rocq_alias dimsum.examples.rec.rec_proof_call]
def rec_proof_call (n : Ordinal.{s}) (fns₁ fns₂ : GMap Ident FnDef) : Prop :=
  ∀ n' f es₁' es₂' K₁' K₂' es₁ es₂ vs₁' vs₂' h₁' h₂' ς₁' ς₂' b,
    RecExprFill es₁' K₁' (Call (Val (ValFn f)) es₁) →
    RecExprFill es₂' K₂' (Call (Val (ValFn f)) es₂) →
    n' ⊆ n →
    List.Forall₂ (fun e v => e = Val v) es₁ vs₁' →
    List.Forall₂ (fun e v => e = Val v) es₂ vs₂' →
    vs₁' = vs₂' → h₁' = h₂' → ς₁' = ς₂' →
    (∀ v'' h'' ς'',
      Rec (expr_fill K₁' (Val v'')) h'' ς'' fns₁ ⪯{rec_trans, rec_trans, n', false}
      Rec (expr_fill K₂' (Val v'')) h'' ς'' fns₂) →
    Rec es₁' h₁' ς₁' fns₁ ⪯{rec_trans, rec_trans, n', b} Rec es₂' h₂' ς₂' fns₂

private theorem vals_eq (es : List RecExpr) (vs : List RecVal)
    (hv : List.Forall₂ (fun e v => e = Val v) es vs) : es = vs.map Val := by
  induction hv with
  | nil => rfl
  | cons he _ ih => rw [List.map_cons,he,ih]

private def waitInv (fns₁ fns₂ : GMap Ident FnDef) (n : Ordinal.{s}) (x y : RecState.{s}) : Prop :=
  ∃ K₁ K₂, ∃ b : Bool,
    x.st_fns = fns₁ ∧ y.st_fns = fns₂ ∧ x.st_heap = y.st_heap ∧ x.st_label = y.st_label ∧
    x.st_expr = expr_fill K₁ (Waiting b) ∧ y.st_expr = expr_fill K₂ (Waiting b) ∧
    ∀ v' h' ς', b →
      Rec (expr_fill K₁ (Val v')) h' ς' fns₁ ⪯{rec_trans, rec_trans, n, false}
      Rec (expr_fill K₂ (Val v')) h' ς' fns₂

private def bodyInv (fns₁ fns₂ : GMap Ident FnDef) (n : Ordinal.{s}) (x y : RecState.{s}) : Prop :=
  ∃ K₁ K₂ f vs, ∃ fn₁ fn₂ : FnDef,
    x.st_fns = fns₁ ∧ y.st_fns = fns₂ ∧ x.st_heap = y.st_heap ∧ x.st_label = y.st_label ∧
    fns₁ !! f = some fn₁ ∧ fns₂ !! f = some fn₂ ∧
    x.st_expr = expr_fill K₁ (AllocA fn₁.fd_vars (subst_static f fn₁.fd_static_vars
      (static_labels f (fn₁.fd_static_vars.map Prod.snd) x.st_label) (subst_l fn₁.fd_args vs fn₁.fd_body))) ∧
    y.st_expr = expr_fill K₂ (AllocA fn₂.fd_vars (subst_static f fn₂.fd_static_vars
      (static_labels f (fn₂.fd_static_vars.map Prod.snd) y.st_label) (subst_l fn₂.fd_args vs fn₂.fd_body))) ∧
    vs.length = fn₁.fd_args.length ∧
    ∀ v' h' ς',
      Rec (expr_fill K₁ (Val v')) h' ς' fns₁ ⪯{rec_trans, rec_trans, n, false}
      Rec (expr_fill K₂ (Val v')) h' ς' fns₂

@[rocq_alias dimsum.examples.rec.rec_proof]
theorem rec_proof (fns₁ fns₂ : GMap Ident FnDef)
    (hf : ∀ f, fns₁ !! f = none ↔ fns₂ !! f = none)
    (hc : ∀ (n : Ordinal.{s}) (K₁ K₂ : List ExprEctx) (f : Ident) (fn₁ : FnDef)
        (vs : List RecVal) (h : HeapState) (ς : label_state),
      fns₁ !! f = some fn₁ →
      ∃ fn₂ : FnDef, fns₂ !! f = some fn₂ ∧ fn₁.fd_args.length = fn₂.fd_args.length ∧ (
        vs.length = fn₁.fd_args.length →
        rec_proof_call n fns₁ fns₂ →
        (∀ n' v₁' v₂' h₁' h₂' ς₁' ς₂' b,
          n' ⊆ n → v₁' = v₂' → h₁' = h₂' → ς₁' = ς₂' →
          Rec (expr_fill K₁ (Val v₁')) h₁' ς₁' fns₁ ⪯{rec_trans, rec_trans, n', b}
          Rec (expr_fill K₂ (Val v₂')) h₂' ς₂' fns₂) →
        Rec (expr_fill K₁ (AllocA fn₁.fd_vars (subst_static f fn₁.fd_static_vars
          (static_labels f (fn₁.fd_static_vars.map Prod.snd) ς) (subst_l fn₁.fd_args vs fn₁.fd_body)))) h ς fns₁
          ⪯{rec_trans, rec_trans, n, false}
        Rec (expr_fill K₂ (AllocA fn₂.fd_vars (subst_static f fn₂.fd_static_vars
          (static_labels f (fn₂.fd_static_vars.map Prod.snd) ς) (subst_l fn₂.fd_args vs fn₂.fd_body)))) h ς fns₂)) :
    trefines (rec_mod.{s} fns₁) (rec_mod fns₂) := by
  apply tsim_implies_trefines
  intro n₀
  refine tsim_remember (waitInv fns₁ fns₂) _ _ _ _ ?_ ?_ ?_
  · exact ⟨[],[],false,rfl,rfl,rfl,rfl,rfl,rfl,fun _ _ _ h => by contradiction⟩
  · rintro n n' x y hn ⟨K₁,K₂,b,h₁,h₂,hh,hl,e₁,e₂,hk⟩
    exact ⟨K₁,K₂,b,h₁,h₂,hh,hl,e₁,e₂,fun v h ς hb =>
      tsim_mono _ _ _ _ _ _ (hk v h ς hb) hn⟩
  rintro n₁ _ waitLoop ⟨ei,hi,si,fi⟩ ⟨es,hs,ss,fs⟩ hw
  dsimp only [waitInv] at hw
  obtain ⟨K₁,K₂,b,rfl,rfl,rfl,rfl,rfl,rfl,hk⟩ := hw
  tstep_both
  constructor
  case right =>
    intro v h ς hb
    tstep_s
    refine .inr ⟨v,h,ς,hb,tnil,.cons .nil,?_⟩
    tend
    exact tsim_mono_b _ _ _ _ _ (hk v h ς hb)
  intro f fn₁ vs h ς h₁
  obtain ⟨fn₂,h₂,hargs,_⟩ := hc n₀ [] [] f fn₁ [] h ς h₁
  tstep_s
  refine .inl ⟨f,fn₂,vs,h,ς,h₂,tnil,.cons .nil,?_⟩
  tend
  tstep_both
  constructor
  case right => intro hn; rw [hn] at h₁; contradiction
  intro fn ς' he hl
  cases Option.some.inj (h₁.symm.trans he)
  tstep_s
  refine .inl ⟨fn₂,ς',h₂,hl,?_⟩
  intro ha
  tend
  have hlen := ha.trans hargs.symm
  refine ⟨hlen,?_⟩
  refine tsim_remember (bodyInv fi fs) _ _ _ _ ?_ ?_ ?_
  · refine ⟨ReturnExtCtx b :: K₁,ReturnExtCtx b :: K₂,f,vs,fn₁,fn₂,
      rfl,rfl,rfl,rfl,h₁,h₂,rfl,rfl,hlen,?_⟩
    intro v h' ς''
    change Rec (expr_fill K₁ (ReturnExt b (Val v))) h' ς'' _ ⪯{rec_trans, rec_trans, n₁, false}
      Rec (expr_fill K₂ (ReturnExt b (Val v))) h' ς'' _
    tstep_both
    tstep_s
    refine ⟨tnil,.cons .nil,?_⟩
    tend
    exact waitLoop n₁ _ _ (o_le.refl _) ⟨K₁,K₂,b,rfl,rfl,rfl,rfl,rfl,rfl,hk⟩
  · rintro n n' x y hn ⟨L₁,L₂,g,ws,f₁,f₂,hx,hy,hh,hs,hf₁,hf₂,ex,ey,ha,hk'⟩
    exact ⟨L₁,L₂,g,ws,f₁,f₂,hx,hy,hh,hs,hf₁,hf₂,ex,ey,ha,fun v h ς =>
      tsim_mono _ _ _ _ _ _ (hk' v h ς) (o_lt_impl_le _ _ hn)⟩
  rintro n₂ hn₂ bodyLoop ⟨ei',hi',si',fi'⟩ ⟨es',hs',ss',fs'⟩ hb
  dsimp only [bodyInv] at hb
  obtain ⟨L₁,L₂,g,ws,f₁,f₂,rfl,rfl,rfl,rfl,hf₁,hf₂,rfl,rfl,hw,hk'⟩ := hb
  obtain ⟨f₂',he₂,_,hbody⟩ := hc n₂ L₁ L₂ g f₁ ws _ _ hf₁
  cases Option.some.inj (hf₂.symm.trans he₂)
  apply hbody hw
  · rintro n' f' x y U V es₁ es₂ vs₁ vs₂ h₁' h₂' ς₁' ς₂' b' ⟨rfl⟩ ⟨rfl⟩ hn he₁ he₂ rfl rfl rfl hret
    rw [vals_eq _ _ he₁,vals_eq _ _ he₂]
    tstep_both
    constructor
    · intro fn₁' s' hi hlabel
      obtain ⟨fn₂',hs,harg,_⟩ := hc n₀ [] [] f' fn₁' [] h ς hi
      tstep_s
      refine .inl ⟨fn₂',s',hs,hlabel,?_⟩
      intro ha'
      tend
      refine ⟨ha'.trans harg.symm,?_⟩
      exact bodyLoop n' _ _ hn ⟨U,V,f',_,fn₁',fn₂',rfl,rfl,rfl,rfl,hi,hs,rfl,rfl,
        ha'.trans harg.symm,hret⟩
    intro hi
    tstep_s
    refine .inr ⟨(hf _).mp hi,tnil,.cons .nil,?_⟩
    tend
    exact waitLoop n' _ _ (o_le.trans hn (o_le.trans (o_le_S _) hn₂))
      ⟨U,V,true,rfl,rfl,rfl,rfl,rfl,rfl,fun v h ς _ => hret v h ς⟩
  rintro n' v _ h _ ς _ b' hn rfl rfl rfl
  exact tsim_mono _ _ _ _ _ _ (tsim_mono_b_false _ _ _ _ _ (hk' v h ς)) hn

section RecPrepost

open Iris Iris.BI Iris.ORA
local stepindex Nat
universe q t w

variable {S : Type t} {M : Type u} [UCMRA M] [Shrink.{u,w} M]

private abbrev RecWrapped (S : Type t) (M : Type u) [UCMRA M] [Shrink.{u,w} M] :=
  (SeqMapCase.{s,0} rec_event × RecState.{s}) ×
    (@PPCase.{0,0,s} RecEvent RecEvent × S) × uPred_small M

private def recSuspended (R : Bool → S × UPred M → S × UPred M → Prop)
    (fns₁ fns₂ : GMap Ident FnDef) (d : Nat) (b : Bool)
    (x y : RecState.{s} × RecWrapped.{s,u,t,w} S M) : Prop :=
  ∃ Ki Ks rr₁ rr₂,
    x.2.2.2 = uPred_shrink rr₁ ∧ y.2.2.2 = uPred_shrink rr₂ ∧
    y.1.st_fns = fns₁ ∧ y.2.1.2.st_fns = fns₂ ∧
    y.1.st_expr = expr_fill Ki (Waiting (decide (d ≠ 0))) ∧
    y.2.1.2.st_expr = expr_fill Ks (Waiting (decide (d ≠ 0))) ∧
    y.2.2.1.1 = PPOutside ∧ y.2.1.1 = SMFilter ∧
    R b (x.2.2.1.2,rr₁) (y.2.2.1.2,rr₂) ∧
    (if b then y.1.st_expr = x.1.st_expr ∧ y.2.1.2.st_expr = x.2.1.2.st_expr else True)

private def recResumed (x : RecState.{s}) (x' : RecWrapped.{s,u,t,w} S M)
    (y : RecState.{s}) (y' : RecWrapped.{s,u,t,w} S M) : Prop :=
  ∃ Ki b v rr,
    x'.2.2 = uPred_shrink rr ∧ y'.2.2 = uPred_shrink rr ∧
    y.st_fns = x.st_fns ∧ y'.1.2.st_fns = x'.1.2.st_fns ∧
    x.st_expr = expr_fill Ki (Waiting b) ∧ y'.1.2.st_expr = x'.1.2.st_expr ∧
    y.st_expr = expr_fill Ki (Val v) ∧ y'.1.1 = SMFilter ∧
    y'.1.2.st_heap = x'.1.2.st_heap ∧
    y'.2.1.1 = PPRecv1 (ERReturn v y.st_heap y.st_label) ∧ y'.2.1.2 = x'.2.1.2

@[instance_reducible] private def recSuspended_trans (R : Bool → S × UPred M → S × UPred M → Prop)
    [∀ b, Trans (R b) (R b) (R b)] (fns₁ fns₂ : GMap Ident FnDef) (d : Nat) (b : Bool) :
    let L := recSuspended.{s} R fns₁ fns₂ d b
    Trans L L L := by
  constructor
  rintro x y z ⟨_,_,r₁,r₂,hx,hy,_,_,_,_,_,_,hr,he⟩ ⟨Ki,Ks,r₂',r₃,hy',hz,hi,hs,ei,es,hp,hm,hr',he'⟩
  have hr₂ := (uPred_shrink_inj M).inj _ _ (hy.symm.trans hy')
  subst r₂'
  refine ⟨Ki,Ks,r₁,r₃,hx,hz,hi,hs,ei,es,hp,hm,Trans.trans hr hr',?_⟩
  cases b
  · trivial
  exact ⟨he'.1.trans he.1,he'.2.trans he.2⟩

@[rocq_alias dimsum.examples.rec.rec_prepost_proof]
theorem rec_prepost_proof (R : Bool → S × UPred M → S × UPred M → Prop)
    [∀ b, Trans (R b) (R b) (R b)]
    (i o : RecEvent → S → Prepost.{q,_,u} (RecEvent × S) M)
    (fns₁ fns₂ : GMap Ident FnDef) (s₀ : S) (r₀ : UPred M)
    (hinit : R false (s₀,r₀) (s₀,r₀))
    (hrefl : ∀ s₂ rr₂, R false (s₀,r₀) (s₂,rr₂) → R true (s₂,rr₂) (s₂,rr₂))
    (hpriv : ∀ s r s' r', R true (s,r) (s',r') → R false (s,r) (s',r'))
    (hc : ∀ (n : Ordinal.{max s t w}) (K₁ K₂ : List ExprEctx) (f : Ident) (fn₁ : FnDef)
        (vs₁ : List RecVal) (h₁ : HeapState) (ς₁ : label_state) (s₁ : S) (r₁ : UPred M),
      R false (s₀,r₀) (s₁,r₁) →
      fns₁ !! f = some fn₁ →
      pp_to_all (i (ERCall f vs₁ h₁ ς₁) s₁) (fun (e',s₂) r₂ => ∀ r₂',
        satisfiable iprop(r₁ ∗ r₂ ∗ r₂') →
        ∃ vs₂ h₂ ς₂ ς₂_call, ∃ fn₂ : FnDef, e' = ERCall f vs₂ h₂ ς₂ ∧
        fns₂ !! f = some fn₂ ∧ label_state_call f ς₂ ς₂_call ∧
        (vs₂.length = fn₂.fd_args.length →
          vs₁.length = fn₁.fd_args.length ∧
          ∀ ς₁_call, label_state_call f ς₁ ς₁_call →
          (∀ n' f K₁' K₂' es₁ es₂ vs₁' vs₂' h₁' h₂' ς₁' ς₂' b s₃ r₃,
            n' ⊆ n → fns₁ !! f = none → fns₂ !! f = none →
            List.Forall₂ (fun e v => e = Val v) es₁ vs₁' →
            List.Forall₂ (fun e v => e = Val v) es₂ vs₂' →
            pp_to_ex (o (ERCall f vs₂' h₂' ς₂') s₃) (fun (eo,s₄) r₄ => ∃ r₄',
              eo = ERCall f vs₁' h₁' ς₁' ∧ R false (s₁,r₁) (s₄,r₄') ∧
              satisfiable iprop(r₄' ∗ r₄ ∗ r₃) ∧
              ∀ v₁'' h₁'' ς₁'' s₅ r₅, R true (s₄,r₄') (s₅,r₅) →
                pp_to_all (i (ERReturn v₁'' h₁'' ς₁'') s₅) (fun (e₅,s₆) r₆ => ∀ r₆',
                  satisfiable iprop(r₅ ∗ r₆ ∗ r₆') →
                  ∃ v₂'' h₂'' ς₂'', e₅ = ERReturn v₂'' h₂'' ς₂'' ∧
                  Rec (expr_fill K₁' (Val v₁'')) h₁'' ς₁'' fns₁
                    ⪯{rec_trans, prepost_trans i o rec_trans.{max s t w}, n', true}
                  ((SMProg,Rec (expr_fill K₂' (Val v₂'')) h₂'' ς₂'' fns₂),((PPInside,s₆),uPred_shrink r₆')))) →
            Rec (expr_fill K₁' (Call (Val (ValFn f)) es₁)) h₁' ς₁' fns₁
              ⪯{rec_trans, prepost_trans i o rec_trans.{max s t w}, n', b}
            ((SMProg,Rec (expr_fill K₂' (Call (Val (ValFn f)) es₂)) h₂' ς₂' fns₂),((PPInside,s₃),uPred_shrink r₃))) →
          (∀ n' v₁ v₂ h₁' h₂' ς₁' ς₂' b s₃ r₃,
            n' ⊆ n →
            pp_to_ex (o (ERReturn v₂ h₂' ς₂') s₃) (fun (eo,s₄) r₄ => ∃ r₄',
              eo = ERReturn v₁ h₁' ς₁' ∧ R true (s₁,r₁) (s₄,r₄') ∧ satisfiable iprop(r₄' ∗ r₄ ∗ r₃)) →
            Rec (expr_fill K₁ (Val v₁)) h₁' ς₁' fns₁
              ⪯{rec_trans, prepost_trans i o rec_trans.{max s t w}, n', b}
            ((SMProg,Rec (expr_fill K₂ (Val v₂)) h₂' ς₂' fns₂),((PPInside,s₃),uPred_shrink r₃))) →
          Rec (expr_fill K₁ (AllocA fn₁.fd_vars (subst_static f fn₁.fd_static_vars
            (static_labels f (fn₁.fd_static_vars.map Prod.snd) ς₁_call) (subst_l fn₁.fd_args vs₁ fn₁.fd_body)))) h₁ ς₁_call fns₁
            ⪯{rec_trans, prepost_trans i o rec_trans.{max s t w}, n, false}
          ((SMProg,Rec (expr_fill K₂ (AllocA fn₂.fd_vars (subst_static f fn₂.fd_static_vars
            (static_labels f (fn₂.fd_static_vars.map Prod.snd) ς₂_call) (subst_l fn₂.fd_args vs₂ fn₂.fd_body)))) h₂ ς₂_call fns₂),
            ((PPInside,s₂),uPred_shrink r₂'))))) :
    trefines (rec_mod.{max s t w} fns₁) (prepost_mod i o (rec_mod.{max s t w} fns₂) s₀ r₀) := by
  apply tsim_implies_trefines
  intro n₀
  letI := recSuspended_trans.{max s t w} R fns₁ fns₂
  refine tsim_remember_call _ _ (recSuspended R fns₁ fns₂) _ _ recResumed _ _ ?_ ?_ ?_
  · rintro d x y x' y' ⟨Ki,Ks,r₁,r₂,h₁,h₂,fi,fs,ei,es,hp,hm,hr,_⟩
    exact ⟨Ki,Ks,r₁,r₂,h₁,h₂,fi,fs,ei,es,hp,hm,hpriv _ _ _ _ hr,trivial⟩
  · exact ⟨[],[],r₀,r₀,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hinit,trivial⟩
  rintro n ⟨ei,hi,si,fi⟩ ⟨⟨c,⟨es,hs,ss,fs⟩⟩,⟨⟨pp,a⟩,x⟩⟩ d _ hw stay call ret
  dsimp only [recSuspended,rec_mod,prepost_mod,rec_init] at hw
  obtain ⟨Ki,Ks,_,r,h₀,rfl,hfi,hfs,rfl,rfl,rfl,rfl,hr,_⟩ := hw
  cases (uPred_shrink_inj M).inj _ _ h₀
  subst fi fs
  tstep_i
  constructor
  case right =>
    intro v h' ς' hb
    tstep_s
    refine ⟨ERReturn v h' ς',rfl,?_⟩
    apply ret _ _ _ (o_le.refl _) (of_decide_eq_true hb)
    · exact ⟨Ki,Ks,r,r,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hrefl a r hr,rfl,rfl⟩
    exact ⟨Ki,_,v,r,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  intro f fn₁ vs₁ h₁ ς₁ hf
  tstep_s
  refine ⟨ERCall f vs₁ h₁ ς₁,rfl,?_⟩
  tstep_s
  refine pp_to_all_mono _ _ _ (hc n (ReturnExtCtx (decide (d ≠ 0)) :: Ki)
    (ReturnExtCtx (decide (d ≠ 0)) :: Ks) f fn₁ vs₁ h₁ ς₁ a r hr hf) ?_
  rintro ⟨e₂,s₂⟩ r₂ hcall r₂' hsat
  obtain ⟨vs₂,h₂,ς₂,ς₂c,fn₂,rfl,hf₂,hl₂,hbody⟩ := hcall r₂' hsat
  tstep_s
  refine .inl ⟨f,fn₂,vs₂,h₂,ς₂,hf₂,rfl,?_⟩
  tstep_s
  refine .inl ⟨fn₂,ς₂c,hf₂,hl₂,?_⟩
  intro hlen
  obtain ⟨hlen₁,hbody⟩ := hbody hlen
  tstep_i
  constructor
  case right => intro hn; rw [hn] at hf; contradiction
  intro fn ς₁c he hl₁
  cases Option.some.inj (hf.symm.trans he)
  refine ⟨hlen₁,tsim_mono_b _ _ _ _ _ (hbody ς₁c hl₁ ?_ ?_)⟩
  · intro n' g U V es₁ es₂ ws₁ ws₂ hi' hs' si' ss' b s₃ r₃ hn hfi hfs he₁ he₂ ho
    rw [vals_eq _ _ he₁,vals_eq _ _ he₂]
    tstep_i
    constructor
    · intro fn ς hx; rw [hfi] at hx; contradiction
    intro _
    tstep_s
    refine .inr ⟨hfs,?_⟩
    tstep_s
    refine pp_to_ex_mono _ _ _ ho ?_
    rintro ⟨e₄,s₄⟩ r₄ ⟨r₄',he₄,hr₄,hsat₄,hresp⟩
    subst e₄
    refine ⟨r₄',hsat₄,rfl,rfl,?_⟩
    apply call _ _ _ hn
    · exact ⟨U,V,r₀,r₄',rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,Trans.trans hr hr₄,trivial⟩
    rintro ⟨ei₂,hi₂,si₂,fi₂⟩ ⟨⟨c₂,⟨es₂,hs₂,ss₂,fs₂⟩⟩,⟨⟨pp₂,a₂⟩,x₂⟩⟩
      ⟨ei₃,hi₃,si₃,fi₃⟩ ⟨⟨c₃,⟨es₃,hs₃,ss₃,fs₃⟩⟩,⟨⟨pp₃,a₃⟩,x₃⟩⟩ hsus hres
    dsimp only [recSuspended,ite_true,recResumed] at hsus hres
    obtain ⟨_,_,rr₁,rr₂,hr₁,hr₂,hfi₂,hfs₂,-,-,hp₂,hc₂,hr₅,hei₂,hes₂⟩ := hsus
    obtain ⟨L,b',v',rr,hx₂,hx₃,hfi₃,hfs₃,hwait,hes₃,hei₃,hc₃,hh₃,hp₃,ha₃⟩ := hres
    have er₁ := (uPred_shrink_inj M).inj _ _ hr₁
    have er₂ := (uPred_shrink_inj M).inj _ _ (hr₂.symm.trans hx₂)
    subst rr₁ rr fi₂ fs₂ ei₂ es₂ fi₃ fs₃ ei₃ es₃ c₂ c₃ pp₂ pp₃ a₃ x₂ x₃ hs₃
    obtain ⟨hL,rfl⟩ := expr_fill_Waiting_inj _ _ _ _ hwait
    subst L
    tstep_s
    refine pp_to_all_mono _ _ _ (hresp v' hi₃ si₃ a₂ rr₂ hr₅) ?_
    rintro ⟨e₅,s₆⟩ r₆ hsim r₆' hs₆
    obtain ⟨v₂',h₂',ς₂',rfl,hnext⟩ := hsim r₆' hs₆
    tstep_s
    exact .inr ⟨v₂',h₂',ς₂',rfl,rfl,hnext⟩
  intro n' v₁ v₂ hi' hs' si' ss' b s₃ r₃ hn ho
  simp only [expr_fill_cons,expr_fill_item]
  tstep_s
  tstep_i
  tstep_s
  refine pp_to_ex_mono _ _ _ ho ?_
  rintro ⟨e₄,s₄⟩ r₄ ⟨r₄',he₄,hr₄,hsat₄⟩
  subst e₄
  refine ⟨r₄',hsat₄,rfl,rfl,?_⟩
  apply tsim_mono _ _ _ _ _ _ _ hn
  exact stay n _ _ (o_le.refl _) ⟨Ki,Ks,r,r₄',rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hr₄,rfl,rfl⟩

end RecPrepost

/-! ## Closing (2628–2691) -/

@[rocq_alias dimsum.examples.rec.rec_closed_event]
inductive RecClosedEvent where
  | ERCStart (f : Ident) (args : List Int)
  | ERCCall (f : Ident) (args : List Int) (ret : Int)
  | ERCEnd (ret : RecVal)

attribute [rocq_alias dimsum.examples.rec.ERCStart] RecClosedEvent.ERCStart
attribute [rocq_alias dimsum.examples.rec.ERCCall] RecClosedEvent.ERCCall
attribute [rocq_alias dimsum.examples.rec.ERCEnd] RecClosedEvent.ERCEnd
export RecClosedEvent (ERCStart ERCCall ERCEnd)

@[rocq_alias dimsum.examples.rec.rec_closed_state]
inductive RecClosedState : Type s where
  | RCStart (h : HeapState)
  | RCRecvStart (h : HeapState) (f : Ident) (vs : List Int)
  | RCRunning
  | RCRecvCall1 (f : Ident) (args : List RecVal) (h : HeapState)
  | RCRecvCall2 (f : Ident) (args : List Int) (h : HeapState)
  | RCRecvRet (v : Int) (h : HeapState)
  | RCRecvEnd1 (v : RecVal)
  | RCRecvEnd2 (v : Int)
  | RCEnd

attribute [rocq_alias dimsum.examples.rec.RCStart] RecClosedState.RCStart
attribute [rocq_alias dimsum.examples.rec.RCRecvStart] RecClosedState.RCRecvStart
attribute [rocq_alias dimsum.examples.rec.RCRunning] RecClosedState.RCRunning
attribute [rocq_alias dimsum.examples.rec.RCRecvCall1] RecClosedState.RCRecvCall1
attribute [rocq_alias dimsum.examples.rec.RCRecvCall2] RecClosedState.RCRecvCall2
attribute [rocq_alias dimsum.examples.rec.RCRecvRet] RecClosedState.RCRecvRet
attribute [rocq_alias dimsum.examples.rec.RCRecvEnd1] RecClosedState.RCRecvEnd1
attribute [rocq_alias dimsum.examples.rec.RCRecvEnd2] RecClosedState.RCRecvEnd2
attribute [rocq_alias dimsum.examples.rec.RCEnd] RecClosedState.RCEnd
export RecClosedState (RCStart RCRecvStart RCRunning RCRecvCall1 RCRecvCall2 RCRecvRet RCRecvEnd1 RCRecvEnd2 RCEnd)

@[rocq_alias dimsum.examples.rec.rec_closed_step]
inductive RecClosedStep : RecClosedState.{s} → Option (SMEvent rec_event RecClosedEvent) →
    (RecClosedState.{s} → Prop) → Prop where
  | RCStartS {h f vs} :
    RecClosedStep (RCStart h) (some (SMEEmit (ERCStart f vs))) (· = RCRecvStart h f vs)
  | RCRecvStartS {h ς f vs} :
    RecClosedStep (RCRecvStart h f vs) (some (SMEReturn (¿ERCall f (vs.map ValNum) h ς))) (· = RCRunning)
  | RCRunningS {f vs h ς} :
    RecClosedStep RCRunning (some (SMERecv (Outgoing,ERCall f vs h ς))) (· = RCRecvCall1 f vs h)
  | RCRecvCall1S {f vs h} :
    RecClosedStep (RCRecvCall1 f vs h) none (fun σ => ∃ vs' : List Int, vs = vs'.map ValNum ∧ σ = RCRecvCall2 f vs' h)
  | RCRecvCall2S {f vs rv h} :
    RecClosedStep (RCRecvCall2 f vs h) (some (SMEEmit (ERCCall f vs rv))) (· = RCRecvRet rv h)
  | RCRecvRetS {v h ς} :
    RecClosedStep (RCRecvRet v h) (some (SMEReturn (¿ERReturn (ValNum v) h ς))) (· = RCRunning)
  | RCRunningEndS {v h ς} :
    RecClosedStep RCRunning (some (SMERecv (Outgoing,ERReturn v h ς))) (· = RCRecvEnd1 v)
  | RCRecvEnd1EndS {v} :
    RecClosedStep (RCRecvEnd1 v) none (fun σ => ∃ v', v = ValNum v' ∧ σ = RCRecvEnd2 v')
  | RCEndS {v} :
    RecClosedStep (RCRecvEnd2 v) (some (SMEEmit (ERCEnd (ValNum v)))) (· = RCEnd)

attribute [rocq_alias dimsum.examples.rec.RCStartS] RecClosedStep.RCStartS
attribute [rocq_alias dimsum.examples.rec.RCRecvStartS] RecClosedStep.RCRecvStartS
attribute [rocq_alias dimsum.examples.rec.RCRunningS] RecClosedStep.RCRunningS
attribute [rocq_alias dimsum.examples.rec.RCRecvCall1S] RecClosedStep.RCRecvCall1S
attribute [rocq_alias dimsum.examples.rec.RCRecvCall2S] RecClosedStep.RCRecvCall2S
attribute [rocq_alias dimsum.examples.rec.RCRecvRetS] RecClosedStep.RCRecvRetS
attribute [rocq_alias dimsum.examples.rec.RCRunningEndS] RecClosedStep.RCRunningEndS
attribute [rocq_alias dimsum.examples.rec.RCRecvEnd1EndS] RecClosedStep.RCRecvEnd1EndS
attribute [rocq_alias dimsum.examples.rec.RCEndS] RecClosedStep.RCEndS
export RecClosedStep (RCStartS RCRecvStartS RCRunningS RCRecvCall1S RCRecvCall2S RCRecvRetS RCRunningEndS RCRecvEnd1EndS RCEndS)

@[rocq_alias dimsum.examples.rec.rec_closed_filter_trans, instance_reducible]
def rec_closed_filter_trans : ModTrans.{s,0} (SMEvent rec_event RecClosedEvent) := ⟨RecClosedStep⟩

@[rocq_alias dimsum.examples.rec.rec_closed_filter]
abbrev rec_closed_filter (h : HeapState) : Module.{s,0} (SMEvent rec_event RecClosedEvent) :=
  ⟨rec_closed_filter_trans,RCStart h⟩

@[rocq_alias dimsum.examples.rec.rec_closed_filter_vis_no_all]
instance rec_closed_filter_vis_no_all : VisNoAng rec_closed_filter_trans.{s} where
  vis_no_all _ _ _ h := by cases h <;> exact ⟨_,fun _ => Iff.rfl⟩

@[rocq_alias dimsum.examples.rec.rec_closed]
abbrev rec_closed (h : HeapState) (m : Module.{s,0} rec_event) : Module.{s,0} RecClosedEvent :=
  seq_map_mod m (rec_closed_filter.{s} h) SMFilter

/-! ## Syntactic and semantic linking (2693–2753) -/

@[rocq_alias dimsum.examples.rec.rec_syn_link]
def rec_syn_link (fns₁ fns₂ : GMap Ident FnDef) : GMap Ident FnDef := fns₁ ∪ₘ fns₂

@[rocq_alias dimsum.examples.rec.rec_ctx_refines]
def rec_ctx_refines (fnsi fnss : GMap Ident FnDef) : Prop :=
  ∀ C : GMap Ident FnDef, PartialMap.all (fun _ fn => ∀ z ∈ fn.fd_static_vars.map Prod.snd, 0 < z) C →
    trefines
      (rec_closed (heap_from_blocks (fds_init_heap (PartialMap.map fd_static_vars (fnsi ∪ₘ C))))
        (rec_mod.{s} (rec_syn_link fnsi C)))
      (rec_closed (heap_from_blocks (fds_init_heap (PartialMap.map fd_static_vars (fnss ∪ₘ C))))
        (rec_mod.{s} (rec_syn_link fnss C)))

@[rocq_alias dimsum.examples.rec.rec_link_filter]
def rec_link_filter (fns₁ fns₂ : GSet Ident) : LinkRel RecEvent (List SeqProductCase) :=
  fun p cs e p' cs' e' ok => e' = e ∧ ok = true ∧
    match e with
    | ERCall f _ _ _ =>
      p' = (if f ∈ fns₁ then some SPLeft else if f ∈ fns₂ then some SPRight else none) ∧
      cs' = p :: cs ∧ p ≠ p'
    | ERReturn _ _ _ => cs = p' :: cs' ∧ p ≠ p'

-- The second label parameter is present but unused at the pin (Check @rec_link_filterF).
@[rocq_alias dimsum.examples.rec.rec_link_filterF]
def rec_link_filterF (fns₁ fns₂ : GSet Ident) [_aux : RecLabelParams] (p : SeqProductCase)
    (cs : List SeqProductCase) (e : @RecEvent params) :
    Option ((SeqProductCase × List SeqProductCase) × @RecEvent params) :=
  match e with
  | @ERCall .(params) f _ _ _ => do
    let p' := if f ∈ fns₁ then some SPLeft else if f ∈ fns₂ then some SPRight else none
    guard (p' ≠ p)
    return ((p',p::cs),e)
  | @ERReturn .(params) _ _ _ => do
    match cs with
    | p' :: cs' =>
      guard (p' ≠ p)
      return ((p',cs'),e)
    | [] => none

@[rocq_alias dimsum.examples.rec.rec_linking_det]
instance rec_linking_det [aux : RecLabelParams] (fs_l fs_r : GSet Ident) :
    LinkingFunctional (@rec_link_filter params fs_l fs_r) where
  linkFunctionalF := @rec_link_filterF params fs_l fs_r aux
  linkFunctionalRel p cs e p' cs' e' ok := by
    cases e <;> simp only [rec_link_filter,rec_link_filterF,guard]
    all_goals (repeat' split) <;> simp_all [failure] <;> grind

@[rocq_alias dimsum.examples.rec.rec_link_trans]
abbrev rec_link_trans (fns₁ fns₂ : GSet Ident) (m₁ m₂ : ModTrans rec_event) : ModTrans rec_event :=
  link_trans (rec_link_filter fns₁ fns₂) m₁ m₂

@[rocq_alias dimsum.examples.rec.rec_link]
abbrev rec_link (fns₁ fns₂ : GSet Ident) (m₁ m₂ : Module rec_event) : Module rec_event :=
  ⟨rec_link_trans fns₁ fns₂ m₁.m_trans m₂.m_trans,(((MLFRun none,[]),m₁.m_init),m₂.m_init)⟩

@[rocq_alias dimsum.examples.rec.rec_link_trefines]
theorem rec_link_trefines (m₁ m₁' m₂ m₂' : Module.{s,0} rec_event) (fns₁ fns₂ : GSet Ident)
    [VisNoAng m₁.m_trans] [VisNoAng m₂.m_trans] :
    trefines m₁ m₁' → trefines m₂ m₂' →
    trefines (rec_link fns₁ fns₂ m₁ m₂) (rec_link fns₁ fns₂ m₁' m₂') :=
  link_mod_trefines (rec_link_filter fns₁ fns₂) m₁ m₂ m₁' m₂' []

/-! ## Relating the linked stacks to the combined context (2755–2808) -/

@[rocq_alias dimsum.examples.rec.rec_link_combine_ectx]
inductive rec_link_combine_ectx : Nat → Bool → Bool → LinkCase.{s,0} RecEvent →
    List SeqProductCase → List ExprEctx → List ExprEctx → List ExprEctx → Prop where
  | RPCENil : rec_link_combine_ectx 0 false false (MLFRun none) [] [] [] []
  | RPCENoneToLeft {n cs K Kl Kr bl br} :
    rec_link_combine_ectx n bl br (MLFRun none) cs K Kl Kr →
    rec_link_combine_ectx (n+1) bl br (MLFRun (some SPLeft)) (none :: cs)
      (ReturnExtCtx (bl || br) :: K) (ReturnExtCtx bl :: Kl) Kr
  | RPCENoneToRight {n cs K Kl Kr bl br} :
    rec_link_combine_ectx n bl br (MLFRun none) cs K Kl Kr →
    rec_link_combine_ectx (n+1) bl br (MLFRun (some SPRight)) (none :: cs)
      (ReturnExtCtx (bl || br) :: K) Kl (ReturnExtCtx br :: Kr)
  | RPCELeftToRight {n cs K Kl Kl' Kr bl br} :
    rec_link_combine_ectx n bl br (MLFRun (some SPLeft)) cs K Kl Kr →
    is_static_expr true (expr_fill Kl' (Var [])) →
    rec_link_combine_ectx (n+1) true br (MLFRun (some SPRight)) (some SPLeft :: cs)
      (Kl' ++ K) (Kl' ++ Kl) (ReturnExtCtx br :: Kr)
  | RPCELeftToNone {n cs K Kl Kl' Kr bl br} :
    rec_link_combine_ectx n bl br (MLFRun (some SPLeft)) cs K Kl Kr →
    is_static_expr true (expr_fill Kl' (Var [])) →
    rec_link_combine_ectx (n+1) true br (MLFRun none) (some SPLeft :: cs)
      (Kl' ++ K) (Kl' ++ Kl) Kr
  | RPCERightToLeft {n cs K Kl Kr' Kr bl br} :
    rec_link_combine_ectx n bl br (MLFRun (some SPRight)) cs K Kl Kr →
    is_static_expr true (expr_fill Kr' (Var [])) →
    rec_link_combine_ectx (n+1) bl true (MLFRun (some SPLeft)) (some SPRight :: cs)
      (Kr' ++ K) (ReturnExtCtx bl :: Kl) (Kr' ++ Kr)
  | RPCERightToNone {n cs K Kl Kr' Kr bl br} :
    rec_link_combine_ectx n bl br (MLFRun (some SPRight)) cs K Kl Kr →
    is_static_expr true (expr_fill Kr' (Var [])) →
    rec_link_combine_ectx (n+1) bl true (MLFRun none) (some SPRight :: cs)
      (Kr' ++ K) Kl (Kr' ++ Kr)

attribute [rocq_alias dimsum.examples.rec.RPCENil] rec_link_combine_ectx.RPCENil
attribute [rocq_alias dimsum.examples.rec.RPCENoneToLeft] rec_link_combine_ectx.RPCENoneToLeft
attribute [rocq_alias dimsum.examples.rec.RPCENoneToRight] rec_link_combine_ectx.RPCENoneToRight
attribute [rocq_alias dimsum.examples.rec.RPCELeftToRight] rec_link_combine_ectx.RPCELeftToRight
attribute [rocq_alias dimsum.examples.rec.RPCELeftToNone] rec_link_combine_ectx.RPCELeftToNone
attribute [rocq_alias dimsum.examples.rec.RPCERightToLeft] rec_link_combine_ectx.RPCERightToLeft
attribute [rocq_alias dimsum.examples.rec.RPCERightToNone] rec_link_combine_ectx.RPCERightToNone
export rec_link_combine_ectx (RPCENil RPCENoneToLeft RPCENoneToRight RPCELeftToRight RPCELeftToNone RPCERightToLeft RPCERightToNone)

@[rocq_alias dimsum.examples.rec.rec_link_inv]
def rec_link_inv (bv : Bool) (l r : GMap Ident FnDef) (σ₁ : RecState.{s})
    (σ₂ : ((LinkCase.{s,0} RecEvent × List SeqProductCase) × RecState.{s}) × RecState.{s}) : Prop :=
  let ⟨e₁,h₁,ς₁,fns₁'⟩ := σ₁
  let (((c,cs),⟨el,hl,ςl,fnsl⟩),⟨er,hr,ςr,fnsr⟩) := σ₂
  ∃ n K Kl Kr e₁' el' er' bl br,
    fns₁' = l ∪ₘ r ∧ fnsl = l ∧ fnsr = r ∧
    rec_link_combine_ectx n bl br c cs K Kl Kr ∧
    e₁ = expr_fill K e₁' ∧ el = expr_fill Kl el' ∧ er = expr_fill Kr er' ∧
    match c with
    | MLFRun (some SPLeft) => e₁' = el' ∧ is_static_expr true el' ∧ er' = Waiting br ∧ h₁ = hl ∧
      ς₁ = ςl ∧ (if bv then to_val el' = none else True)
    | MLFRun (some SPRight) => e₁' = er' ∧ is_static_expr true er' ∧ el' = Waiting bl ∧ h₁ = hr ∧
      ς₁ = ςr ∧ (if bv then to_val er' = none else True)
    | MLFRun none => e₁' = Waiting (bl || br) ∧ el' = Waiting bl ∧ er' = Waiting br
    | _ => False

private abbrev recPair (l r : GMap Ident FnDef) : ModTrans.{s,0} rec_event :=
  rec_link_trans (FiniteMap.dom_set l) (FiniteMap.dom_set r) rec_trans.{s} rec_trans.{s}

private abbrev recSynLoop (l r : GMap Ident FnDef) (n : Ordinal.{s}) (bv : Bool) :=
  ∀ x y, rec_link_inv bv l r x y → x ⪯{rec_trans,recPair l r,n,true} y

private abbrev recSemLoop (l r : GMap Ident FnDef) (n : Ordinal.{s}) :=
  ∀ y x, rec_link_inv false l r x y → y ⪯{recPair l r,rec_trans,n,true} x

private theorem rec_disjoint_r {l r : GMap Ident FnDef} (hd : l ##ₘ r)
    {f : Ident} {fn} (hl : l !! f = some fn) : r !! f = none := by
  specialize hd f
  cases hr : r !! f with
  | none => rfl
  | some _ => simp [hl,hr] at hd

private theorem static_call (f : Ident) (vs : List RecVal) :
    is_static_expr true (Call (Val (ValFn f)) (vs.map Val)) := by
  rw [is_static_expr,is_static_expr_allArgs,is_static_expr_forallb]
  rfl

private theorem static_body (fn : FnDef) (f : Ident) (vs : List RecVal) (ς : label_state) :
    is_static_expr true (AllocA fn.fd_vars (subst_static f fn.fd_static_vars
      (static_labels f (fn.fd_static_vars.map Prod.snd) ς) (subst_l fn.fd_args vs fn.fd_body))) := by
  rw [is_static_expr,Bool.true_and]
  exact is_static_expr_subst_l _ _ _ (is_static_expr_subst_l _ _ _ (is_static_expr_mono _ fn.fd_static))

/-! ## Syntactic linking refines semantic linking (2811–2936) -/

private abbrev recActive (l r : GMap Ident FnDef) (p : SeqProductSide)
    (cs : List SeqProductCase) (Kl Kr : List ExprEctx) (bl br : Bool)
    (e : RecExpr) (h h₀ : HeapState) (ς ς₀ : label_state) : (recPair.{s} l r).m_state :=
  match p with
  | SPLeft => (((MLFRun (some SPLeft),cs),Rec (expr_fill Kl e) h ς l),
      Rec (expr_fill Kr (Waiting br)) h₀ ς₀ r)
  | SPRight => (((MLFRun (some SPRight),cs),Rec (expr_fill Kl (Waiting bl)) h₀ ς₀ l),
      Rec (expr_fill Kr e) h ς r)

/-- The inner induction returns values across suspended components before reentering the loop. -/
private theorem recSynValues (l r : GMap Ident FnDef) (n : Ordinal.{s}) (loop : recSynLoop l r n true)
    (m : Nat) (p : SeqProductSide) (cs : List SeqProductCase) (K Kl Kr : List ExprEctx) (bl br : Bool)
    (e : RecExpr) (h h₀ : HeapState) (ς ς₀ : label_state)
    (hk : rec_link_combine_ectx.{s} m bl br (MLFRun (some p)) cs K Kl Kr)
    (hs : is_static_expr true e) :
    Rec (expr_fill K e) h ς (l ∪ₘ r) ⪯{rec_trans,recPair l r,n,true}
     recActive l r p cs Kl Kr bl br e h h₀ ς ς₀ := by
  induction m using Nat.strongRecOn generalizing p cs K Kl Kr bl br e h h₀ ς ς₀ with
  | ind m ih =>
    by_cases hv : to_val e = none
    · cases p
      · exact loop _ _ ⟨m,K,Kl,Kr,e,e,Waiting br,bl,br,rfl,rfl,rfl,hk,rfl,rfl,rfl,rfl,hs,rfl,rfl,rfl,hv⟩
      exact loop _ _ ⟨m,K,Kl,Kr,e,Waiting bl,e,bl,br,rfl,rfl,rfl,hk,rfl,rfl,rfl,rfl,hs,rfl,rfl,rfl,hv⟩
    cases e <;> try exact False.elim (hv rfl)
    rename_i v
    cases p with
    | SPLeft =>
      cases hk with
      | @RPCENoneToLeft m cs K Kl Kr bl br hk =>
        simp only [recActive,expr_fill_cons,expr_fill_item]
        tstep_i
        tstep_s
        refine ⟨none,cs,ERReturn v h ς,true,⟨rfl,rfl,rfl,by decide⟩,rfl,?_⟩
        exact loop _ _ ⟨m,K,Kl,Kr,_,_,_,bl,br,rfl,rfl,rfl,hk,rfl,rfl,rfl,rfl,rfl,rfl⟩
      | @RPCERightToLeft m cs K Kl L Kr bl br hk hL =>
        simp only [recActive,expr_fill_cons,expr_fill_item]
        tstep_s
        refine ⟨some SPRight,cs,ERReturn v h ς,true,⟨rfl,rfl,rfl,by decide⟩,?_⟩
        simp only [link_to_case,ite_true]
        tstep_s
        refine .inr ⟨v,h,ς,rfl,rfl,?_⟩
        simp only [List.nil_append,expr_fill_app]
        exact ih m (Nat.lt_succ_self _) SPRight cs K Kl Kr bl br (expr_fill L (Val v)) h h ς ς hk
          ((is_static_expr_expr_fill _ _ _).mpr ⟨hL,rfl⟩)
    | SPRight =>
      cases hk with
      | @RPCENoneToRight m cs K Kl Kr bl br hk =>
        simp only [recActive,expr_fill_cons,expr_fill_item]
        tstep_i
        tstep_s
        refine ⟨none,cs,ERReturn v h ς,true,⟨rfl,rfl,rfl,by decide⟩,rfl,?_⟩
        exact loop _ _ ⟨m,K,Kl,Kr,_,_,_,bl,br,rfl,rfl,rfl,hk,rfl,rfl,rfl,rfl,rfl,rfl⟩
      | @RPCELeftToRight m cs K Kl L Kr bl br hk hL =>
        simp only [recActive,expr_fill_cons,expr_fill_item]
        tstep_s
        refine ⟨some SPLeft,cs,ERReturn v h ς,true,⟨rfl,rfl,rfl,by decide⟩,?_⟩
        simp only [link_to_case,ite_true]
        tstep_s
        refine .inr ⟨v,h,ς,rfl,rfl,?_⟩
        simp only [List.nil_append,expr_fill_app]
        exact ih m (Nat.lt_succ_self _) SPLeft cs K Kl Kr bl br (expr_fill L (Val v)) h h ς ς hk
          ((is_static_expr_expr_fill _ _ _).mpr ⟨hL,rfl⟩)

private theorem recSynRelax (l r : GMap Ident FnDef) (n : Ordinal.{s}) (loop : recSynLoop l r n true) :
    recSynLoop l r n false := by
  rintro ⟨e,h,ς,fs⟩ ⟨⟨⟨c,cs⟩,⟨el,hl,ςl,fl⟩⟩,⟨er,hr,ςr,fr⟩⟩ hi
  dsimp only [rec_link_inv] at hi
  obtain ⟨m,K,Kl,Kr,u,v,w,bl,br,hf,hfl,hfr,hk,rfl,rfl,rfl,hm⟩ := hi
  subst fs fl fr
  cases c with
  | MLFRecv | MLFUb => contradiction
  | MLFRun p =>
    rcases p with _ | (_ | _)
    · exact loop _ _ ⟨m,K,Kl,Kr,u,v,w,bl,br,rfl,rfl,rfl,hk,rfl,rfl,rfl,hm⟩
    · obtain ⟨rfl,hs,rfl,rfl,rfl,_⟩ := hm
      exact recSynValues l r n loop m SPLeft cs K Kl Kr bl br _ _ _ _ _ hk hs
    obtain ⟨rfl,hs,rfl,rfl,rfl,_⟩ := hm
    exact recSynValues l r n loop m SPRight cs K Kl Kr bl br _ _ _ _ _ hk hs

private theorem recSynWait (l r : GMap Ident FnDef) (n : Ordinal.{s}) (loop : recSynLoop l r n false)
    (m : Nat) (cs : List SeqProductCase) (K Kl Kr : List ExprEctx) (bl br : Bool)
    (h hl hr : HeapState) (ς ςl ςr : label_state)
    (hk : rec_link_combine_ectx.{s} m bl br (MLFRun none) cs K Kl Kr) :
    Rec (expr_fill K (Waiting (bl || br))) h ς (l ∪ₘ r) ⪯{rec_trans,recPair l r,n,false}
      (((MLFRun none,cs),Rec (expr_fill Kl (Waiting bl)) hl ςl l),Rec (expr_fill Kr (Waiting br)) hr ςr r) := by
  tstep_i
  constructor
  · intro f fn vs h' ς' hf
    rcases (lookup_union_Some_raw _ _ _ _).mp hf with hfl | ⟨hfl,hfr⟩
    · tstep_s
      refine ⟨ERCall f vs h' ς',SPLeft,none::cs,_,true,⟨rfl,rfl,?_,rfl,by decide⟩,rfl,?_⟩
      · simp [mem_dom_set,hfl]
      simp only [link_to_case,ite_true]
      tstep_s
      refine .inl ⟨f,fn,vs,h',ς',hfl,rfl,?_⟩
      exact loop _ _ ⟨m+1,_,_,_,_,_,Waiting br,bl,br,rfl,rfl,rfl,RPCENoneToLeft hk,rfl,rfl,rfl,
        rfl,static_call f vs,rfl,rfl,rfl,trivial⟩
    tstep_s
    refine ⟨ERCall f vs h' ς',SPRight,none::cs,_,true,⟨rfl,rfl,?_,rfl,by decide⟩,rfl,?_⟩
    · simp [mem_dom_set,hfl,hfr]
    simp only [link_to_case,ite_true]
    tstep_s
    refine .inl ⟨f,fn,vs,h',ς',hfr,rfl,?_⟩
    exact loop _ _ ⟨m+1,_,_,_,_,Waiting bl,_,bl,br,rfl,rfl,rfl,RPCENoneToRight hk,rfl,rfl,rfl,
      rfl,static_call f vs,rfl,rfl,rfl,trivial⟩
  intro v h' ς' hb
  cases hk with
  | RPCENil => contradiction
  | @RPCELeftToNone m cs K Kl L Kr bl br hk hL =>
    tstep_s
    refine ⟨ERReturn v h' ς',SPLeft,cs,_,true,⟨rfl,rfl,rfl,by decide⟩,rfl,?_⟩
    simp only [link_to_case,ite_true]
    tstep_s
    refine .inr ⟨v,h',ς',rfl,rfl,?_⟩
    simp only [List.nil_append,expr_fill_app]
    exact loop _ _ ⟨m,K,Kl,Kr,expr_fill L (Val v),_,Waiting br,bl,br,rfl,rfl,rfl,hk,rfl,rfl,rfl,rfl,
      (is_static_expr_expr_fill _ _ _).mpr ⟨hL,rfl⟩,rfl,rfl,rfl,trivial⟩
  | @RPCERightToNone m cs K Kl L Kr bl br hk hL =>
    tstep_s
    refine ⟨ERReturn v h' ς',SPRight,cs,_,true,⟨rfl,rfl,rfl,by decide⟩,rfl,?_⟩
    simp only [link_to_case,ite_true]
    tstep_s
    refine .inr ⟨v,h',ς',rfl,rfl,?_⟩
    simp only [List.nil_append,expr_fill_app]
    exact loop _ _ ⟨m,K,Kl,Kr,expr_fill L (Val v),Waiting bl,_,bl,br,rfl,rfl,rfl,hk,rfl,rfl,rfl,rfl,
      (is_static_expr_expr_fill _ _ _).mpr ⟨hL,rfl⟩,rfl,rfl,rfl,trivial⟩

private theorem recSynLeft (l r : GMap Ident FnDef) (n : Ordinal.{s})
    (loop : recSynLoop l r n false)
    (m : Nat) (cs : List SeqProductCase) (K Kl Kr : List ExprEctx) (bl br : Bool)
    (e : RecExpr) (h h₀ : HeapState) (ς ς₀ : label_state)
    (hk : rec_link_combine_ectx.{s} m bl br (MLFRun (some SPLeft)) cs K Kl Kr)
    (hs : is_static_expr true e) (hv : to_val e = none) :
    Rec (expr_fill K e) h ς (l ∪ₘ r) ⪯{rec_trans,recPair l r,n,false}
      recActive l r SPLeft cs Kl Kr bl br e h h₀ ς ς₀ := by
  simp only [recActive]
  tstep_both
  apply steps_impl_step_end
  intro κ P hp
  obtain ⟨L,red,_,he,hs',rfl⟩ := prim_step_inv K _ _ _ _ _ _ hp hv
  subst e
  obtain ⟨hL,hred⟩ := (is_static_expr_expr_fill _ _ _).mp hs
  rw [← expr_fill_app Kl L red]
  cases hs' with
  | BinOpS =>
    tstep_s
    intro v he
    tend
    refine ⟨_,⟨_,_,_,_,⟨v,he,rfl⟩,rfl⟩,?_⟩
    simp only [List.nil_append,expr_fill_app]
    refine loop _ _ ⟨m,K,Kl,Kr,_,_,Waiting br,bl,br,rfl,rfl,rfl,hk,rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,trivial⟩
    exact (is_static_expr_expr_fill _ _ _).mpr ⟨hL,rfl⟩
  | LoadS =>
    tstep_s
    rintro a ι v rfl ha
    tend
    refine ⟨_,⟨_,_,_,_,⟨a,v,rfl,ha,rfl⟩,rfl⟩,?_⟩
    simp only [List.nil_append,expr_fill_app]
    refine loop _ _ ⟨m,K,Kl,Kr,_,_,Waiting br,bl,br,rfl,rfl,rfl,hk,rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,trivial⟩
    exact (is_static_expr_expr_fill _ _ _).mpr ⟨hL,rfl⟩
  | StoreS =>
    tstep_s
    rintro a ι rfl ha
    tend
    refine ⟨_,⟨_,_,_,_,⟨a,rfl,ha,rfl⟩,rfl⟩,?_⟩
    simp only [List.nil_append,expr_fill_app]
    refine loop _ _ ⟨m,K,Kl,Kr,_,_,Waiting br,bl,br,rfl,rfl,rfl,hk,rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,trivial⟩
    exact (is_static_expr_expr_fill _ _ _).mpr ⟨hL,rfl⟩
  | IfS =>
    tstep_s
    rintro b rfl
    tend
    refine ⟨_,⟨_,_,_,_,⟨b,rfl,rfl⟩,rfl⟩,?_⟩
    simp only [List.nil_append,expr_fill_app]
    refine loop _ _ ⟨m,K,Kl,Kr,_,_,Waiting br,bl,br,rfl,rfl,rfl,hk,rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,trivial⟩
    exact (is_static_expr_expr_fill _ _ _).mpr ⟨hL,by cases b <;> simp [is_static_expr] at hred ⊢ <;> grind⟩
  | LetS =>
    tstep_s
    tend
    refine ⟨_,⟨_,_,_,_,rfl,rfl⟩,?_⟩
    simp only [List.nil_append,expr_fill_app]
    refine loop _ _ ⟨m,K,Kl,Kr,_,_,Waiting br,bl,br,rfl,rfl,rfl,hk,rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,trivial⟩
    exact (is_static_expr_expr_fill _ _ _).mpr ⟨hL,is_static_expr_subst _ _ _ (by simpa [is_static_expr] using hred)⟩
  | VarES =>
    tstep_s
  | @AllocAS _ h' _ ς' _ ls ιs xs body ha hl =>
    tstep_s
    refine ⟨ls,ιs,h',ς',ha,hl,?_⟩
    intro hpos
    tend
    refine ⟨_,⟨_,_,_,_,⟨hpos,rfl⟩,rfl⟩,?_⟩
    simp only [List.nil_append,expr_fill_app]
    refine loop _ _ ⟨m,K,Kl,Kr,_,_,Waiting br,bl,br,rfl,rfl,rfl,hk,rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,trivial⟩
    exact (is_static_expr_expr_fill _ _ _).mpr ⟨hL,is_static_expr_subst_l _ _ _ (by simpa [is_static_expr] using hred)⟩
  | FreeAS =>
    tstep_s
    intro h' ς' ha hl
    tend
    refine ⟨_,⟨_,_,_,_,⟨h',ς',ha,hl,rfl⟩,rfl⟩,?_⟩
    simp only [List.nil_append,expr_fill_app]
    refine loop _ _ ⟨m,K,Kl,Kr,_,_,Waiting br,bl,br,rfl,rfl,rfl,hk,rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,trivial⟩
    exact (is_static_expr_expr_fill _ _ _).mpr ⟨hL,rfl⟩
  | CallUbS hn =>
    tstep_s
    rintro f' rfl
    contradiction
  | @CallInternalS f fn _ vs _ _ ς' hf hc =>
    rcases (lookup_union_Some_raw _ _ _ _).mp hf with hfl | ⟨hfl,hfr⟩
    · tstep_s
      refine .inl ⟨fn,ς',hfl,hc,?_⟩
      intro hlen
      tend
      refine ⟨_,⟨_,_,_,_,⟨hlen,rfl⟩,rfl⟩,?_⟩
      simp only [List.nil_append,expr_fill_app]
      refine loop _ _ ⟨m,K,Kl,Kr,_,_,Waiting br,bl,br,rfl,rfl,rfl,hk,rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,trivial⟩
      exact (is_static_expr_expr_fill _ _ _).mpr ⟨hL,static_body _ _ _ _⟩
    · tstep_s
      refine .inr ⟨hfl,some SPRight,some SPLeft :: cs,ERCall f vs h ς,true,?_,?_⟩
      · simp [rec_link_filter,mem_dom_set,hfl,hfr]
      simp only [link_to_case,ite_true]
      tstep_s
      refine .inl ⟨f,fn,vs,h,ς,hfr,rfl,?_⟩
      tstep_s
      refine .inl ⟨fn,ς',hfr,hc,?_⟩
      intro hlen
      tend
      refine ⟨_,⟨_,_,_,_,⟨hlen,rfl⟩,rfl⟩,?_⟩
      exact loop _ _ ⟨m+1,_,_,_,_,Waiting true,_,true,br,rfl,rfl,rfl,RPCELeftToRight hk hL,rfl,rfl,rfl,
        rfl,static_body _ _ _ _,rfl,rfl,rfl,trivial⟩
  | @CallExternalS f _ vs _ _ hf =>
    obtain ⟨hfl,hfr⟩ := (lookup_union_None _ _ _).mp hf
    tstep_s
    refine .inr ⟨hfl,none,some SPLeft :: cs,ERCall f vs h ς,true,?_,tnil,.cons .nil,?_⟩
    · simp [rec_link_filter,mem_dom_set,hfl,hfr]
    tend
    refine ⟨_,⟨_,_,_,_,rfl,rfl⟩,?_⟩
    refine loop _ _ ⟨m+1,_,_,_,_,_,_,true,br,rfl,rfl,rfl,RPCELeftToNone hk hL,rfl,rfl,rfl,?_,rfl,rfl⟩
    rfl
  | ReturnS | RecvCallS | RecvReturnS => contradiction

private theorem recSynRight (l r : GMap Ident FnDef) (hd : l ##ₘ r) (n : Ordinal.{s})
    (loop : recSynLoop l r n false)
    (m : Nat) (cs : List SeqProductCase) (K Kl Kr : List ExprEctx) (bl br : Bool)
    (e : RecExpr) (h h₀ : HeapState) (ς ς₀ : label_state)
    (hk : rec_link_combine_ectx.{s} m bl br (MLFRun (some SPRight)) cs K Kl Kr)
    (hs : is_static_expr true e) (hv : to_val e = none) :
    Rec (expr_fill K e) h ς (l ∪ₘ r) ⪯{rec_trans,recPair l r,n,false}
      recActive l r SPRight cs Kl Kr bl br e h h₀ ς ς₀ := by
  simp only [recActive]
  tstep_both
  apply steps_impl_step_end
  intro κ P hp
  obtain ⟨L,red,_,he,hs',rfl⟩ := prim_step_inv K _ _ _ _ _ _ hp hv
  subst e
  obtain ⟨hL,hred⟩ := (is_static_expr_expr_fill _ _ _).mp hs
  rw [← expr_fill_app Kr L red]
  cases hs' with
  | BinOpS =>
    tstep_s
    intro v he
    tend
    refine ⟨_,⟨_,_,_,_,⟨v,he,rfl⟩,rfl⟩,?_⟩
    simp only [List.nil_append,expr_fill_app]
    refine loop _ _ ⟨m,K,Kl,Kr,_,Waiting bl,_,bl,br,rfl,rfl,rfl,hk,rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,trivial⟩
    exact (is_static_expr_expr_fill _ _ _).mpr ⟨hL,rfl⟩
  | LoadS =>
    tstep_s
    rintro a ι v rfl ha
    tend
    refine ⟨_,⟨_,_,_,_,⟨a,v,rfl,ha,rfl⟩,rfl⟩,?_⟩
    simp only [List.nil_append,expr_fill_app]
    refine loop _ _ ⟨m,K,Kl,Kr,_,Waiting bl,_,bl,br,rfl,rfl,rfl,hk,rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,trivial⟩
    exact (is_static_expr_expr_fill _ _ _).mpr ⟨hL,rfl⟩
  | StoreS =>
    tstep_s
    rintro a ι rfl ha
    tend
    refine ⟨_,⟨_,_,_,_,⟨a,rfl,ha,rfl⟩,rfl⟩,?_⟩
    simp only [List.nil_append,expr_fill_app]
    refine loop _ _ ⟨m,K,Kl,Kr,_,Waiting bl,_,bl,br,rfl,rfl,rfl,hk,rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,trivial⟩
    exact (is_static_expr_expr_fill _ _ _).mpr ⟨hL,rfl⟩
  | IfS =>
    tstep_s
    rintro b rfl
    tend
    refine ⟨_,⟨_,_,_,_,⟨b,rfl,rfl⟩,rfl⟩,?_⟩
    simp only [List.nil_append,expr_fill_app]
    refine loop _ _ ⟨m,K,Kl,Kr,_,Waiting bl,_,bl,br,rfl,rfl,rfl,hk,rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,trivial⟩
    exact (is_static_expr_expr_fill _ _ _).mpr ⟨hL,by cases b <;> simp [is_static_expr] at hred ⊢ <;> grind⟩
  | LetS =>
    tstep_s
    tend
    refine ⟨_,⟨_,_,_,_,rfl,rfl⟩,?_⟩
    simp only [List.nil_append,expr_fill_app]
    refine loop _ _ ⟨m,K,Kl,Kr,_,Waiting bl,_,bl,br,rfl,rfl,rfl,hk,rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,trivial⟩
    exact (is_static_expr_expr_fill _ _ _).mpr ⟨hL,is_static_expr_subst _ _ _ (by simpa [is_static_expr] using hred)⟩
  | VarES =>
    tstep_s
  | @AllocAS _ h' _ ς' _ ls ιs xs body ha hl =>
    tstep_s
    refine ⟨ls,ιs,h',ς',ha,hl,?_⟩
    intro hpos
    tend
    refine ⟨_,⟨_,_,_,_,⟨hpos,rfl⟩,rfl⟩,?_⟩
    simp only [List.nil_append,expr_fill_app]
    refine loop _ _ ⟨m,K,Kl,Kr,_,Waiting bl,_,bl,br,rfl,rfl,rfl,hk,rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,trivial⟩
    exact (is_static_expr_expr_fill _ _ _).mpr ⟨hL,is_static_expr_subst_l _ _ _ (by simpa [is_static_expr] using hred)⟩
  | FreeAS =>
    tstep_s
    intro h' ς' ha hl
    tend
    refine ⟨_,⟨_,_,_,_,⟨h',ς',ha,hl,rfl⟩,rfl⟩,?_⟩
    simp only [List.nil_append,expr_fill_app]
    refine loop _ _ ⟨m,K,Kl,Kr,_,Waiting bl,_,bl,br,rfl,rfl,rfl,hk,rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,trivial⟩
    exact (is_static_expr_expr_fill _ _ _).mpr ⟨hL,rfl⟩
  | CallUbS hn =>
    tstep_s
    rintro f' rfl
    contradiction
  | @CallInternalS f fn _ vs _ _ ς' hf hc =>
    rcases (lookup_union_Some_raw _ _ _ _).mp hf with hfl | ⟨hfl,hfr⟩
    · have hfr := rec_disjoint_r hd hfl
      tstep_s
      refine .inr ⟨hfr,some SPLeft,some SPRight :: cs,ERCall f vs h ς,true,?_,?_⟩
      · simp [rec_link_filter,mem_dom_set,hfl]
      simp only [link_to_case,ite_true]
      tstep_s
      refine .inl ⟨f,fn,vs,h,ς,hfl,rfl,?_⟩
      tstep_s
      refine .inl ⟨fn,ς',hfl,hc,?_⟩
      intro hlen
      tend
      refine ⟨_,⟨_,_,_,_,⟨hlen,rfl⟩,rfl⟩,?_⟩
      exact loop _ _ ⟨m+1,_,_,_,_,_,Waiting true,bl,true,rfl,rfl,rfl,RPCERightToLeft hk hL,rfl,rfl,rfl,
        rfl,static_body _ _ _ _,rfl,rfl,rfl,trivial⟩
    · tstep_s
      refine .inl ⟨fn,ς',hfr,hc,?_⟩
      intro hlen
      tend
      refine ⟨_,⟨_,_,_,_,⟨hlen,rfl⟩,rfl⟩,?_⟩
      simp only [List.nil_append,expr_fill_app]
      refine loop _ _ ⟨m,K,Kl,Kr,_,Waiting bl,_,bl,br,rfl,rfl,rfl,hk,rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,trivial⟩
      exact (is_static_expr_expr_fill _ _ _).mpr ⟨hL,static_body _ _ _ _⟩
  | @CallExternalS f _ vs _ _ hf =>
    obtain ⟨hfl,hfr⟩ := (lookup_union_None _ _ _).mp hf
    tstep_s
    refine .inr ⟨hfr,none,some SPRight :: cs,ERCall f vs h ς,true,?_,tnil,.cons .nil,?_⟩
    · simp [rec_link_filter,mem_dom_set,hfl,hfr]
    tend
    refine ⟨_,⟨_,_,_,_,rfl,rfl⟩,?_⟩
    refine loop _ _ ⟨m+1,_,_,_,_,_,_,bl,true,rfl,rfl,rfl,RPCERightToNone hk hL,rfl,rfl,rfl,?_,rfl,rfl⟩
    rw [Bool.or_true]
  | ReturnS | RecvCallS | RecvReturnS => contradiction

@[rocq_alias dimsum.examples.rec.rec_syn_link_refines_link]
theorem rec_syn_link_refines_link (l r : GMap Ident FnDef) (hd : l ##ₘ r) :
    trefines (rec_mod.{s} (rec_syn_link l r))
      (rec_link (FiniteMap.dom_set l) (FiniteMap.dom_set r) (rec_mod.{s} l) (rec_mod.{s} r)) := by
  apply tsim_implies_trefines
  intro n
  refine tsim_remember (fun _ => rec_link_inv true l r) _ _ _ _
    ⟨0,[],[],[],_,_,_,false,false,rfl,rfl,rfl,RPCENil,rfl,rfl,rfl,rfl,rfl,rfl⟩
    (fun _ _ _ _ _ => id) ?_
  rintro j _ ih ⟨e,h,ς,fs⟩ ⟨⟨⟨c,cs⟩,⟨el,hl,ςl,fl⟩⟩,⟨er,hr,ςr,fr⟩⟩ hi
  have loop := recSynRelax l r j (fun x y => ih j x y (o_le.refl _))
  dsimp only [rec_link_inv] at hi
  obtain ⟨m,K,Kl,Kr,u,v,w,bl,br,hf,hfl,hfr,hk,rfl,rfl,rfl,hm⟩ := hi
  subst fs fl fr
  cases c with
  | MLFRecv | MLFUb => contradiction
  | MLFRun p =>
    rcases p with _ | (_ | _)
    · obtain ⟨rfl,rfl,rfl⟩ := hm
      exact recSynWait l r j loop m cs K Kl Kr bl br h hl hr ς ςl ςr hk
    · obtain ⟨rfl,hs,rfl,rfl,rfl,hv⟩ := hm
      exact recSynLeft l r j loop m cs K Kl Kr bl br _ _ _ _ _ hk hs hv
    obtain ⟨rfl,hs,rfl,rfl,rfl,hv⟩ := hm
    exact recSynRight l r hd j loop m cs K Kl Kr bl br _ _ _ _ _ hk hs hv

/-! ## Semantic linking refines syntactic linking (2938–3056) -/

private theorem recSemLeft (l r : GMap Ident FnDef) (hd : l ##ₘ r) (n : Ordinal.{s})
    (loop : recSemLoop l r n)
    (m : Nat) (cs : List SeqProductCase) (K Kl Kr : List ExprEctx) (bl br : Bool)
    (e : RecExpr) (h h₀ : HeapState) (ς ς₀ : label_state)
    (hk : rec_link_combine_ectx.{s} m bl br (MLFRun (some SPLeft)) cs K Kl Kr)
    (hs : is_static_expr true e) (hv : to_val e = none) :
    recActive l r SPLeft cs Kl Kr bl br e h h₀ ς ς₀ ⪯{recPair l r,rec_trans,n,false}
      Rec (expr_fill K e) h ς (l ∪ₘ r) := by
  simp only [recActive]
  tstep_both
  apply steps_impl_step_end
  intro κ P hp
  obtain ⟨L,red,_,he,hs',rfl⟩ := prim_step_inv Kl _ _ _ _ _ _ hp hv
  subst e
  obtain ⟨hL,hred⟩ := (is_static_expr_expr_fill _ _ _).mp hs
  rw [← expr_fill_app K L red]
  cases hs' with
  | BinOpS =>
    tstep_s
    intro v he
    tend
    refine ⟨_,⟨_,_,_,_,⟨v,he,rfl⟩,rfl⟩,?_⟩
    simp only [List.nil_append,expr_fill_app]
    refine loop _ _ ⟨m,K,Kl,Kr,_,_,Waiting br,bl,br,rfl,rfl,rfl,hk,rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,trivial⟩
    exact (is_static_expr_expr_fill _ _ _).mpr ⟨hL,rfl⟩
  | LoadS =>
    tstep_s
    rintro a ι v rfl ha
    tend
    refine ⟨_,⟨_,_,_,_,⟨a,v,rfl,ha,rfl⟩,rfl⟩,?_⟩
    simp only [List.nil_append,expr_fill_app]
    refine loop _ _ ⟨m,K,Kl,Kr,_,_,Waiting br,bl,br,rfl,rfl,rfl,hk,rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,trivial⟩
    exact (is_static_expr_expr_fill _ _ _).mpr ⟨hL,rfl⟩
  | StoreS =>
    tstep_s
    rintro a ι rfl ha
    tend
    refine ⟨_,⟨_,_,_,_,⟨a,rfl,ha,rfl⟩,rfl⟩,?_⟩
    simp only [List.nil_append,expr_fill_app]
    refine loop _ _ ⟨m,K,Kl,Kr,_,_,Waiting br,bl,br,rfl,rfl,rfl,hk,rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,trivial⟩
    exact (is_static_expr_expr_fill _ _ _).mpr ⟨hL,rfl⟩
  | IfS =>
    tstep_s
    rintro b rfl
    tend
    refine ⟨_,⟨_,_,_,_,⟨b,rfl,rfl⟩,rfl⟩,?_⟩
    simp only [List.nil_append,expr_fill_app]
    refine loop _ _ ⟨m,K,Kl,Kr,_,_,Waiting br,bl,br,rfl,rfl,rfl,hk,rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,trivial⟩
    exact (is_static_expr_expr_fill _ _ _).mpr ⟨hL,by cases b <;> simp [is_static_expr] at hred ⊢ <;> grind⟩
  | LetS =>
    tstep_s
    tend
    refine ⟨_,⟨_,_,_,_,rfl,rfl⟩,?_⟩
    simp only [List.nil_append,expr_fill_app]
    refine loop _ _ ⟨m,K,Kl,Kr,_,_,Waiting br,bl,br,rfl,rfl,rfl,hk,rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,trivial⟩
    exact (is_static_expr_expr_fill _ _ _).mpr ⟨hL,is_static_expr_subst _ _ _ (by simpa [is_static_expr] using hred)⟩
  | VarES =>
    tstep_s
  | @AllocAS _ h' _ ς' _ ls ιs xs body ha hl =>
    tstep_s
    refine ⟨ls,ιs,h',ς',ha,hl,?_⟩
    intro hpos
    tend
    refine ⟨_,⟨_,_,_,_,⟨hpos,rfl⟩,rfl⟩,?_⟩
    simp only [List.nil_append,expr_fill_app]
    refine loop _ _ ⟨m,K,Kl,Kr,_,_,Waiting br,bl,br,rfl,rfl,rfl,hk,rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,trivial⟩
    exact (is_static_expr_expr_fill _ _ _).mpr ⟨hL,is_static_expr_subst_l _ _ _ (by simpa [is_static_expr] using hred)⟩
  | FreeAS =>
    tstep_s
    intro h' ς' ha hl
    tend
    refine ⟨_,⟨_,_,_,_,⟨h',ς',ha,hl,rfl⟩,rfl⟩,?_⟩
    simp only [List.nil_append,expr_fill_app]
    refine loop _ _ ⟨m,K,Kl,Kr,_,_,Waiting br,bl,br,rfl,rfl,rfl,hk,rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,trivial⟩
    exact (is_static_expr_expr_fill _ _ _).mpr ⟨hL,rfl⟩
  | CallUbS hn =>
    tstep_s
    rintro f' rfl
    contradiction
  | @CallInternalS f fn _ vs _ _ ς' hf hc =>
    tstep_s
    refine .inl ⟨fn,ς',(lookup_union_Some _ _ _ _ hd).mpr (.inl hf),hc,?_⟩
    intro hlen
    tend
    refine ⟨_,⟨_,_,_,_,⟨hlen,rfl⟩,rfl⟩,?_⟩
    simp only [List.nil_append,expr_fill_app]
    refine loop _ _ ⟨m,K,Kl,Kr,_,_,Waiting br,bl,br,rfl,rfl,rfl,hk,rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,trivial⟩
    exact (is_static_expr_expr_fill _ _ _).mpr ⟨hL,static_body _ _ _ _⟩
  | @CallExternalS f _ vs _ _ hfl =>
    rintro p' cs' a' ok ⟨rfl,rfl,hp,rfl,_⟩ _
    cases hfr : r !! f with
    | some fn =>
      simp [mem_dom_set,hfl,hfr] at hp
      subst p'
      tend
      refine ⟨_,⟨_,_,_,_,rfl,rfl⟩,?_⟩
      simp only [link_to_case,ite_true]
      tstep_i
      constructor
      · rintro g fn' ws h' ς' hg heq
        cases heq
        exact loop _ _ ⟨m+1,_,_,_,_,Waiting true,_,true,br,rfl,rfl,rfl,RPCELeftToRight hk hL,rfl,rfl,rfl,rfl,
          static_call f vs,rfl,rfl,rfl,trivial⟩
      rintro _ _ _ _ heq
      cases heq
    | none =>
      simp [mem_dom_set,hfl,hfr] at hp
      subst p'
      tstep_s
      refine .inr ⟨(lookup_union_None _ _ _).mpr ⟨hfl,hfr⟩,tnil,.cons .nil,?_⟩
      tend
      refine ⟨_,⟨_,_,_,_,rfl,rfl⟩,?_⟩
      refine loop _ _ ⟨m+1,_,_,_,_,_,_,true,br,rfl,rfl,rfl,RPCELeftToNone hk hL,rfl,rfl,rfl,?_,rfl,rfl⟩
      rfl
  | ReturnS | RecvCallS | RecvReturnS => contradiction

private theorem recSemRight (l r : GMap Ident FnDef) (hd : l ##ₘ r) (n : Ordinal.{s})
    (loop : recSemLoop l r n)
    (m : Nat) (cs : List SeqProductCase) (K Kl Kr : List ExprEctx) (bl br : Bool)
    (e : RecExpr) (h h₀ : HeapState) (ς ς₀ : label_state)
    (hk : rec_link_combine_ectx.{s} m bl br (MLFRun (some SPRight)) cs K Kl Kr)
    (hs : is_static_expr true e) (hv : to_val e = none) :
    recActive l r SPRight cs Kl Kr bl br e h h₀ ς ς₀ ⪯{recPair l r,rec_trans,n,false}
      Rec (expr_fill K e) h ς (l ∪ₘ r) := by
  simp only [recActive]
  tstep_both
  apply steps_impl_step_end
  intro κ P hp
  obtain ⟨L,red,_,he,hs',rfl⟩ := prim_step_inv Kr _ _ _ _ _ _ hp hv
  subst e
  obtain ⟨hL,hred⟩ := (is_static_expr_expr_fill _ _ _).mp hs
  rw [← expr_fill_app K L red]
  cases hs' with
  | BinOpS =>
    tstep_s
    intro v he
    tend
    refine ⟨_,⟨_,_,_,_,⟨v,he,rfl⟩,rfl⟩,?_⟩
    simp only [List.nil_append,expr_fill_app]
    refine loop _ _ ⟨m,K,Kl,Kr,_,Waiting bl,_,bl,br,rfl,rfl,rfl,hk,rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,trivial⟩
    exact (is_static_expr_expr_fill _ _ _).mpr ⟨hL,rfl⟩
  | LoadS =>
    tstep_s
    rintro a ι v rfl ha
    tend
    refine ⟨_,⟨_,_,_,_,⟨a,v,rfl,ha,rfl⟩,rfl⟩,?_⟩
    simp only [List.nil_append,expr_fill_app]
    refine loop _ _ ⟨m,K,Kl,Kr,_,Waiting bl,_,bl,br,rfl,rfl,rfl,hk,rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,trivial⟩
    exact (is_static_expr_expr_fill _ _ _).mpr ⟨hL,rfl⟩
  | StoreS =>
    tstep_s
    rintro a ι rfl ha
    tend
    refine ⟨_,⟨_,_,_,_,⟨a,rfl,ha,rfl⟩,rfl⟩,?_⟩
    simp only [List.nil_append,expr_fill_app]
    refine loop _ _ ⟨m,K,Kl,Kr,_,Waiting bl,_,bl,br,rfl,rfl,rfl,hk,rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,trivial⟩
    exact (is_static_expr_expr_fill _ _ _).mpr ⟨hL,rfl⟩
  | IfS =>
    tstep_s
    rintro b rfl
    tend
    refine ⟨_,⟨_,_,_,_,⟨b,rfl,rfl⟩,rfl⟩,?_⟩
    simp only [List.nil_append,expr_fill_app]
    refine loop _ _ ⟨m,K,Kl,Kr,_,Waiting bl,_,bl,br,rfl,rfl,rfl,hk,rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,trivial⟩
    exact (is_static_expr_expr_fill _ _ _).mpr ⟨hL,by cases b <;> simp [is_static_expr] at hred ⊢ <;> grind⟩
  | LetS =>
    tstep_s
    tend
    refine ⟨_,⟨_,_,_,_,rfl,rfl⟩,?_⟩
    simp only [List.nil_append,expr_fill_app]
    refine loop _ _ ⟨m,K,Kl,Kr,_,Waiting bl,_,bl,br,rfl,rfl,rfl,hk,rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,trivial⟩
    exact (is_static_expr_expr_fill _ _ _).mpr ⟨hL,is_static_expr_subst _ _ _ (by simpa [is_static_expr] using hred)⟩
  | VarES =>
    tstep_s
  | @AllocAS _ h' _ ς' _ ls ιs xs body ha hl =>
    tstep_s
    refine ⟨ls,ιs,h',ς',ha,hl,?_⟩
    intro hpos
    tend
    refine ⟨_,⟨_,_,_,_,⟨hpos,rfl⟩,rfl⟩,?_⟩
    simp only [List.nil_append,expr_fill_app]
    refine loop _ _ ⟨m,K,Kl,Kr,_,Waiting bl,_,bl,br,rfl,rfl,rfl,hk,rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,trivial⟩
    exact (is_static_expr_expr_fill _ _ _).mpr ⟨hL,is_static_expr_subst_l _ _ _ (by simpa [is_static_expr] using hred)⟩
  | FreeAS =>
    tstep_s
    intro h' ς' ha hl
    tend
    refine ⟨_,⟨_,_,_,_,⟨h',ς',ha,hl,rfl⟩,rfl⟩,?_⟩
    simp only [List.nil_append,expr_fill_app]
    refine loop _ _ ⟨m,K,Kl,Kr,_,Waiting bl,_,bl,br,rfl,rfl,rfl,hk,rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,trivial⟩
    exact (is_static_expr_expr_fill _ _ _).mpr ⟨hL,rfl⟩
  | CallUbS hn =>
    tstep_s
    rintro f' rfl
    contradiction
  | @CallInternalS f fn _ vs _ _ ς' hf hc =>
    tstep_s
    refine .inl ⟨fn,ς',(lookup_union_Some _ _ _ _ hd).mpr (.inr hf),hc,?_⟩
    intro hlen
    tend
    refine ⟨_,⟨_,_,_,_,⟨hlen,rfl⟩,rfl⟩,?_⟩
    simp only [List.nil_append,expr_fill_app]
    refine loop _ _ ⟨m,K,Kl,Kr,_,Waiting bl,_,bl,br,rfl,rfl,rfl,hk,rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,trivial⟩
    exact (is_static_expr_expr_fill _ _ _).mpr ⟨hL,static_body _ _ _ _⟩
  | @CallExternalS f _ vs _ _ hfr =>
    rintro p' cs' a' ok ⟨rfl,rfl,hp,rfl,_⟩ _
    cases hfl : l !! f with
    | some fn =>
      simp [mem_dom_set,hfl] at hp
      subst p'
      tend
      refine ⟨_,⟨_,_,_,_,rfl,rfl⟩,?_⟩
      simp only [link_to_case,ite_true]
      tstep_i
      constructor
      · rintro g fn' ws h' ς' hg heq
        cases heq
        exact loop _ _ ⟨m+1,_,_,_,_,_,Waiting true,bl,true,rfl,rfl,rfl,RPCERightToLeft hk hL,rfl,rfl,rfl,rfl,
          static_call f vs,rfl,rfl,rfl,trivial⟩
      rintro _ _ _ _ heq
      cases heq
    | none =>
      simp [mem_dom_set,hfl,hfr] at hp
      subst p'
      tstep_s
      refine .inr ⟨(lookup_union_None _ _ _).mpr ⟨hfl,hfr⟩,tnil,.cons .nil,?_⟩
      tend
      refine ⟨_,⟨_,_,_,_,rfl,rfl⟩,?_⟩
      refine loop _ _ ⟨m+1,_,_,_,_,_,_,bl,true,rfl,rfl,rfl,RPCERightToNone hk hL,rfl,rfl,rfl,?_,rfl,rfl⟩
      rw [Bool.or_true]
  | ReturnS | RecvCallS | RecvReturnS => contradiction

private theorem recSemValues (l r : GMap Ident FnDef) (n : Ordinal.{s}) (loop : recSemLoop l r n)
    (m : Nat) (p : SeqProductSide) (cs : List SeqProductCase) (K Kl Kr : List ExprEctx) (bl br : Bool)
    (v : RecVal) (h h₀ : HeapState) (ς ς₀ : label_state)
    (hk : rec_link_combine_ectx.{s} m bl br (MLFRun (some p)) cs K Kl Kr) :
    recActive l r p cs Kl Kr bl br (Val v) h h₀ ς ς₀ ⪯{recPair l r,rec_trans,n,false}
      Rec (expr_fill K (Val v)) h ς (l ∪ₘ r) := by
  cases p with
  | SPLeft =>
    cases hk with
    | @RPCENoneToLeft m cs K Kl Kr bl br hk =>
      simp only [recActive,expr_fill_cons,expr_fill_item]
      tstep_i
      rintro p' cs' e' ok ⟨rfl,rfl,he,_⟩ _
      cases he
      tstep_s
      refine ⟨rfl,?_⟩
      exact loop _ _ ⟨m,K,Kl,Kr,_,_,_,bl,br,rfl,rfl,rfl,hk,rfl,rfl,rfl,rfl,rfl,rfl⟩
    | @RPCERightToLeft m cs K Kl L Kr bl br hk hL =>
      simp only [recActive,expr_fill_cons,expr_fill_item]
      tstep_i
      rintro p' cs' e' ok ⟨rfl,rfl,he,_⟩ _
      cases he
      simp only [link_to_case,ite_true]
      tstep_i
      constructor
      · intro _ _ _ _ _ _ he
        cases he
      intro _ _ _ _ he
      cases he
      simp only [List.nil_append,expr_fill_app]
      exact loop _ _ ⟨m,K,Kl,Kr,expr_fill L (Val v),Waiting bl,_,bl,br,rfl,rfl,rfl,hk,rfl,rfl,rfl,rfl,
        (is_static_expr_expr_fill _ _ _).mpr ⟨hL,rfl⟩,rfl,rfl,rfl,trivial⟩
  | SPRight =>
    cases hk with
    | @RPCENoneToRight m cs K Kl Kr bl br hk =>
      simp only [recActive,expr_fill_cons,expr_fill_item]
      tstep_i
      rintro p' cs' e' ok ⟨rfl,rfl,he,_⟩ _
      cases he
      tstep_s
      refine ⟨rfl,?_⟩
      exact loop _ _ ⟨m,K,Kl,Kr,_,_,_,bl,br,rfl,rfl,rfl,hk,rfl,rfl,rfl,rfl,rfl,rfl⟩
    | @RPCELeftToRight m cs K Kl L Kr bl br hk hL =>
      simp only [recActive,expr_fill_cons,expr_fill_item]
      tstep_i
      rintro p' cs' e' ok ⟨rfl,rfl,he,_⟩ _
      cases he
      simp only [link_to_case,ite_true]
      tstep_i
      constructor
      · intro _ _ _ _ _ _ he
        cases he
      intro _ _ _ _ he
      cases he
      simp only [List.nil_append,expr_fill_app]
      exact loop _ _ ⟨m,K,Kl,Kr,expr_fill L (Val v),_,Waiting br,bl,br,rfl,rfl,rfl,hk,rfl,rfl,rfl,rfl,
        (is_static_expr_expr_fill _ _ _).mpr ⟨hL,rfl⟩,rfl,rfl,rfl,trivial⟩

private theorem recSemWait (l r : GMap Ident FnDef) (hd : l ##ₘ r) (n : Ordinal.{s}) (loop : recSemLoop l r n)
    (m : Nat) (cs : List SeqProductCase) (K Kl Kr : List ExprEctx) (bl br : Bool)
    (h hl hr : HeapState) (ς ςl ςr : label_state)
    (hk : rec_link_combine_ectx.{s} m bl br (MLFRun none) cs K Kl Kr) :
    (((MLFRun none,cs),Rec (expr_fill Kl (Waiting bl)) hl ςl l),Rec (expr_fill Kr (Waiting br)) hr ςr r)
      ⪯{recPair l r,rec_trans,n,false} Rec (expr_fill K (Waiting (bl || br))) h ς (l ∪ₘ r) := by
  tstep_i
  rintro a p' cs' a' ok ⟨hea,rfl,ha⟩
  subst a'
  cases a with
  | ERCall f vs h' ς' =>
    obtain ⟨hp,rfl,_⟩ := ha
    simp only [mem_dom_set] at hp
    split at hp
    · rename_i hl'
      cases hp
      obtain ⟨fn,hf⟩ := Option.isSome_iff_exists.mp hl'
      tstep_s
      refine .inl ⟨f,fn,vs,h',ς',(lookup_union_Some _ _ _ _ hd).mpr (.inl hf),rfl,?_⟩
      simp only [link_to_case,ite_true]
      tstep_i
      constructor
      · intro _ _ _ _ _ _ he
        cases he
        exact loop _ _ ⟨m+1,_,_,_,_,_,Waiting br,bl,br,rfl,rfl,rfl,RPCENoneToLeft hk,rfl,rfl,rfl,rfl,
          static_call f vs,rfl,rfl,rfl,trivial⟩
      intro _ _ _ _ he
      cases he
    split at hp
    · rename_i hr'
      cases hp
      obtain ⟨fn,hf⟩ := Option.isSome_iff_exists.mp hr'
      tstep_s
      refine .inl ⟨f,fn,vs,h',ς',(lookup_union_Some _ _ _ _ hd).mpr (.inr hf),rfl,?_⟩
      simp only [link_to_case,ite_true]
      tstep_i
      constructor
      · intro _ _ _ _ _ _ he
        cases he
        exact loop _ _ ⟨m+1,_,_,_,_,Waiting bl,_,bl,br,rfl,rfl,rfl,RPCENoneToRight hk,rfl,rfl,rfl,rfl,
          static_call f vs,rfl,rfl,rfl,trivial⟩
      intro _ _ _ _ he
      cases he
    contradiction
  | ERReturn v h' ς' =>
    obtain ⟨he,_⟩ := ha
    cases hk with
    | RPCENil => contradiction
    | @RPCELeftToNone m cs K Kl L Kr bl br hk hL =>
      cases he
      tstep_s
      refine .inr ⟨v,h',ς',rfl,rfl,?_⟩
      simp only [link_to_case,ite_true]
      tstep_i
      constructor
      · intro _ _ _ _ _ _ he
        cases he
      intro _ _ _ _ he
      cases he
      simp only [List.nil_append,expr_fill_app]
      exact loop _ _ ⟨m,K,Kl,Kr,expr_fill L (Val v),_,Waiting br,bl,br,rfl,rfl,rfl,hk,rfl,rfl,rfl,rfl,
        (is_static_expr_expr_fill _ _ _).mpr ⟨hL,rfl⟩,rfl,rfl,rfl,trivial⟩
    | @RPCERightToNone m cs K Kl L Kr bl br hk hL =>
      cases he
      tstep_s
      refine .inr ⟨v,h',ς',by simp,rfl,?_⟩
      simp only [link_to_case,ite_true]
      tstep_i
      constructor
      · intro _ _ _ _ _ _ he
        cases he
      intro _ _ _ _ he
      cases he
      simp only [List.nil_append,expr_fill_app]
      exact loop _ _ ⟨m,K,Kl,Kr,expr_fill L (Val v),Waiting bl,_,bl,br,rfl,rfl,rfl,hk,rfl,rfl,rfl,rfl,
        (is_static_expr_expr_fill _ _ _).mpr ⟨hL,rfl⟩,rfl,rfl,rfl,trivial⟩

@[rocq_alias dimsum.examples.rec.rec_link_refines_syn_link]
theorem rec_link_refines_syn_link (l r : GMap Ident FnDef) (hd : l ##ₘ r) :
    trefines (rec_link (FiniteMap.dom_set l) (FiniteMap.dom_set r) (rec_mod.{s} l) (rec_mod.{s} r))
      (rec_mod.{s} (rec_syn_link l r)) := by
  apply tsim_implies_trefines
  intro n
  refine tsim_remember (mi := recPair.{s} l r) (ms := rec_trans.{s})
    (fun _ y x => rec_link_inv false l r x y) _ _ _ _
    ⟨0,[],[],[],_,_,_,false,false,rfl,rfl,rfl,RPCENil,rfl,rfl,rfl,rfl,rfl,rfl⟩
    (fun _ _ _ _ _ => id) ?_
  rintro j _ ih ⟨⟨⟨c,cs⟩,⟨el,hl,ςl,fl⟩⟩,⟨er,hr,ςr,fr⟩⟩ ⟨e,h,ς,fs⟩ hi
  have loop : recSemLoop l r j := fun y x => ih j y x (o_le.refl _)
  dsimp only [rec_link_inv] at hi
  obtain ⟨m,K,Kl,Kr,u,v,w,bl,br,hf,hfl,hfr,hk,rfl,rfl,rfl,hm⟩ := hi
  subst fs fl fr
  cases c with
  | MLFRecv | MLFUb => contradiction
  | MLFRun p =>
    rcases p with _ | (_ | _)
    · obtain ⟨rfl,rfl,rfl⟩ := hm
      exact recSemWait l r hd j loop m cs K Kl Kr bl br h hl hr ς ςl ςr hk
    · obtain ⟨hu,hs,rfl,rfl,rfl,_⟩ := hm
      subst u
      cases hv : to_val v with
      | none => exact recSemLeft l r hd j loop m cs K Kl Kr bl br _ _ _ _ _ hk hs hv
      | some =>
        cases v <;> try contradiction
        exact recSemValues l r j loop m SPLeft cs K Kl Kr bl br _ _ _ _ _ hk
    obtain ⟨hu,hs,rfl,rfl,rfl,_⟩ := hm
    subst u
    cases hv : to_val w with
    | none => exact recSemRight l r hd j loop m cs K Kl Kr bl br _ _ _ _ _ hk hs hv
    | some =>
      cases w <;> try contradiction
      exact recSemValues l r j loop m SPRight cs K Kl Kr bl br _ _ _ _ _ hk

@[rocq_alias dimsum.examples.rec.rec_trefines_implies_ctx_refines]
theorem rec_trefines_implies_ctx_refines (fnsi fnss : GMap Ident FnDef)
    (hdom : (FiniteMap.dom_set fnsi : GSet Ident) = FiniteMap.dom_set fnss)
    (hst : PartialMap.map fd_static_vars fnsi = PartialMap.map fd_static_vars fnss)
    (href : trefines (rec_mod.{s} fnsi) (rec_mod.{s} fnss)) : rec_ctx_refines.{s} fnsi fnss := by
  intro c _
  have trim (m : GMap Ident FnDef) : m ∪ₘ c = m ∪ₘ (PartialMap.difference c m) := map_difference_union_r m c
  have maps (m d : GMap Ident FnDef) :
      PartialMap.map fd_static_vars (m ∪ₘ d) =
        PartialMap.map fd_static_vars m ∪ₘ PartialMap.map fd_static_vars d := LawfulPartialMap.map_union
  have he : PartialMap.difference c fnsi = PartialMap.difference c fnss := map_difference_eq_dom_L c fnsi fnss hdom
  unfold rec_syn_link
  rw [trim fnsi,trim fnss,maps,maps,hst]
  have hc := congrArg (PartialMap.map fd_static_vars) he
  rw [hc]
  apply seq_map_mod_trefines
  refine trefines.trans (rec_syn_link_refines_link _ _ (map_disjoint_difference_r' fnsi c)) ?_
  refine trefines.trans ?_ (rec_link_refines_syn_link _ _ (map_disjoint_difference_r' fnss c))
  rw [hdom,he]
  exact rec_link_trefines _ _ _ _ _ _ href (trefines.refl _)

@[rocq_alias dimsum.examples.rec.rec_link_comm]
theorem rec_link_comm (l r : GSet Ident) (m₁ m₂ : Module.{s,0} rec_event) (hd : l ## r) :
    trefines (rec_link l r m₁ m₂) (rec_link r l m₂ m₁) := by
  refine link_comm.{0,0,s,0} (fun _ a b => b = a.map (Option.map sp_opp))
    (rec_link_filter l r) (rec_link_filter r l) m₁ m₂ [] [] rfl ?_
  rintro p cs e p' cs' e' ok t ⟨rfl,rfl,h⟩ rfl
  refine ⟨_,⟨rfl,rfl,?_⟩,rfl⟩
  have different (hne : p ≠ p') : p.map sp_opp ≠ p'.map sp_opp := by
    intro he
    apply hne
    have rev (x : SeqProductCase) : (x.map sp_opp).map sp_opp = x := by
      rcases x with _ | (_ | _) <;> rfl
    exact (rev _).symm.trans ((congrArg (Option.map sp_opp) he).trans (rev _))
  cases e' with
  | ERCall f vs h' ς =>
    obtain ⟨hp,rfl,hne⟩ := h
    refine ⟨?_,rfl,different hne⟩
    subst p'
    by_cases hl : f ∈ l
    · have hr := not_elem_of_disjoint _ _ _ hl hd
      rw [ite_eq_left hl,ite_eq_right hr,ite_eq_left hl]
      rfl
    rw [ite_eq_right hl,ite_eq_right hl]
    split <;> rfl
  | ERReturn =>
    obtain ⟨rfl,hne⟩ := h
    exact ⟨rfl,different hne⟩

/-! ## Respecting the I/O protocol (3090–3190) -/

@[rocq_alias dimsum.examples.rec.no_waiting_subexpr]
def no_waiting_subexpr : RecExpr → Bool
  | Var _ | Val _ => true
  | BinOp e₁ _ e₂ | Store e₁ e₂ | LetE _ e₁ e₂ => no_waiting_subexpr e₁ && no_waiting_subexpr e₂
  | Load e | AllocA _ e | FreeA _ e | ReturnExt _ e => no_waiting_subexpr e
  | If e e₁ e₂ => no_waiting_subexpr e && no_waiting_subexpr e₁ && no_waiting_subexpr e₂
  | Call e args => no_waiting_subexpr e && allArgs args
  | Waiting _ => false
where
  allArgs : List RecExpr → Bool
    | [] => true
    | a :: rest => no_waiting_subexpr a && allArgs rest

@[simp] theorem no_waiting_subexpr_allArgs (es : List RecExpr) :
    no_waiting_subexpr.allArgs es = es.all no_waiting_subexpr := by
  induction es with
  | nil => rfl
  | cons a es ih => rw [no_waiting_subexpr.allArgs,List.all_cons,ih]

@[rocq_alias dimsum.examples.rec.no_waiting_subexpr_expr_fill]
theorem no_waiting_subexpr_expr_fill (K : List ExprEctx) (e : RecExpr) :
    no_waiting_subexpr (expr_fill K e) ↔
      no_waiting_subexpr (expr_fill K (Var [])) ∧ no_waiting_subexpr e := by
  induction K using FromMathlib.List.reverseRec with
  | nil => exact ⟨fun h => ⟨rfl,h⟩,And.right⟩
  | append_singleton K Ki ih =>
    rw [expr_fill_app,expr_fill_app]
    change no_waiting_subexpr (expr_fill_item Ki _) ↔ no_waiting_subexpr (expr_fill_item Ki _) ∧ _
    cases Ki <;> simp only [expr_fill_item,no_waiting_subexpr,no_waiting_subexpr_allArgs,
      List.all_append,List.all_cons,Bool.and_eq_true,ih] <;> grind

@[rocq_alias dimsum.examples.rec.no_waiting_subexpr_forallb]
theorem no_waiting_subexpr_forallb (vs : List RecVal) : (vs.map Val).all no_waiting_subexpr := by
  simp [List.all_eq_true,no_waiting_subexpr]

@[rocq_alias dimsum.examples.rec.no_waiting_subexpr_subst]
theorem no_waiting_subexpr_subst (x : Ident) (v : RecVal) (e : RecExpr) :
    no_waiting_subexpr e → no_waiting_subexpr (subst x v e) := by
  induction e using expr_ind <;>
    simp only [subst,subst_mapArgs,no_waiting_subexpr,no_waiting_subexpr_allArgs,
      Bool.and_eq_true,List.all_eq_true]
  case var y => split <;> simp [no_waiting_subexpr]
  case letE y => split <;> grind
  case call e args ih ihs =>
    rintro ⟨he,ha⟩
    refine ⟨ih he,?_⟩
    intro y hy
    obtain ⟨a,h,rfl⟩ := List.mem_map.mp hy
    exact ihs a h (ha a h)
  all_goals grind

@[rocq_alias dimsum.examples.rec.no_waiting_subexpr_subst_l]
theorem no_waiting_subexpr_subst_l (xs : List Ident) (vs : List RecVal) (e : RecExpr) :
    no_waiting_subexpr e → no_waiting_subexpr (subst_l xs vs e) := by
  induction xs generalizing vs e with
  | nil => exact id
  | cons x xs ih =>
    cases vs with
    | nil => exact id
    | cons v vs => exact fun h => ih vs _ (no_waiting_subexpr_subst x v e h)

@[rocq_alias dimsum.examples.rec.is_static_expr_no_waiting_subexpr]
theorem is_static_expr_no_waiting_subexpr (e : RecExpr) :
    is_static_expr true e → no_waiting_subexpr e := by
  induction e using expr_ind <;>
    simp only [is_static_expr,is_static_expr_allArgs,no_waiting_subexpr,no_waiting_subexpr_allArgs,
      Bool.and_eq_true,List.all_eq_true]
  case call e args ih ihs => exact fun ⟨h,g⟩ => ⟨ih h,fun x hx => ihs x hx (g x hx)⟩
  all_goals grind

@[rocq_alias dimsum.examples.rec.asm_mod_respectfulIO]
instance rec_mod_respectfulIO (fns : GMap Ident FnDef) : RespectfulIO (rec_mod.{s} fns) where
  respectfulIO := by
    apply tsim_implies_trefines
    intro n
    refine io_proof.{s,0} rec_trans (rec_init fns)
      (fun σ => ∃ K b, σ.st_expr = expr_fill K (Waiting b) ∧ no_waiting_subexpr (expr_fill K (Var [])))
      (fun σ => no_waiting_subexpr σ.st_expr) n ⟨[],false,rfl,rfl⟩ ?_ ?_
    · rintro ⟨e,h,ς,fs⟩ κ P ⟨K,b,he,hn⟩ hp
      change e = _ at he
      subst e
      obtain ⟨_,hs,rfl⟩ := prim_step_inv_head K _ _ _ _ _ _ hp (by solve_sub_redexes_are_values) rfl
      cases hs <;> refine ⟨_,rfl,?_⟩ <;> rintro _ ⟨_,_,_,_,hs,rfl⟩ <;> cases hs
      · apply (no_waiting_subexpr_expr_fill _ _).mpr
        refine ⟨hn,?_⟩
        rw [no_waiting_subexpr,no_waiting_subexpr,no_waiting_subexpr_allArgs,no_waiting_subexpr_forallb]
        rfl
      exact (no_waiting_subexpr_expr_fill _ _).mpr ⟨hn,rfl⟩
    rintro ⟨e,h,ς,fs⟩ κ P hn hp
    change no_waiting_subexpr e = true at hn
    cases hp with
    | @Ectx_step K _ red _ _ _ _ _ he hs =>
      subst e
      obtain ⟨hK,hr⟩ := (no_waiting_subexpr_expr_fill _ _).mp hn
      cases hs with
      | RecvCallS | RecvReturnS => contradiction
      | ReturnS | CallExternalS =>
        refine .inr ⟨_,rfl,?_⟩
        rintro _ ⟨_,_,_,_,he,rfl⟩
        cases he
        exact ⟨K,_,rfl,hK⟩
      | VarES | CallUbS =>
        refine .inl ⟨rfl,?_⟩
        rintro _ ⟨_,_,_,_,h,_⟩
        contradiction
      | BinOpS | LoadS | StoreS | IfS | LetS | AllocAS | FreeAS | CallInternalS =>
        refine .inl ⟨rfl,?_⟩
        rintro _ ⟨_,_,_,_,hpost,rfl⟩
        apply (no_waiting_subexpr_expr_fill _ _).mpr
        refine ⟨hK,?_⟩
        repeat' obtain ⟨_,hpost⟩ := hpost
        all_goals first
          | rfl
          | exact no_waiting_subexpr_subst _ _ _ (by simpa [no_waiting_subexpr] using hr)
          | exact no_waiting_subexpr_subst_l _ _ _ hr
          | exact no_waiting_subexpr_subst_l _ _ _ (no_waiting_subexpr_subst_l _ _ _
              (is_static_expr_no_waiting_subexpr _ (is_static_expr_mono _ (fd_static _))))
          | split <;> simp [no_waiting_subexpr] at hr <;> grind

end Rec

/-! ## Default labels (3192–3234) -/

section DefaultRec

@[rocq_alias dimsum.examples.rec.default_rec_label_params, instance_reducible]
def default_rec_label_params : RecLabelParams where
  label := Unit
  label_eq_dec := inferInstance
  label_countable := inferInstance
  label_state := Unit
  initial_label_state := ()
  label_state_alloc_list xs ls ιs _ _ := xs.length = ls.length → xs.length = ιs.length
  label_state_alloc_list_length _ _ _ _ _ := id
  label_state_alloc_list_inhabited xs _ _ _ := ⟨xs.map (fun _ => ()),(),fun _ => (List.length_map _).symm⟩
  label_state_free_list _ _ _ := True
  label_state_free_list_inhabited _ _ := ⟨(),trivial⟩
  label_state_call _ _ := (() = ·)
  label_state_call_inhabited _ _ := ⟨(),rfl⟩
  static_labels _ l _ := l.map fun _ => ()
  static_labels_length _ _ _ := List.length_map _

attribute [local instance] default_rec_label_params

@[rocq_alias dimsum.examples.rec.label_state_alloc_list_default]
theorem label_state_alloc_list_default (xs : List Int) (ls : List Loc) :
    label_state_alloc_list xs ls (xs.map (fun _ => ())) () () :=
  fun _ => (List.length_map _).symm

@[rocq_alias dimsum.examples.rec.label_state_alloc_list_default_inv]
theorem label_state_alloc_list_default_inv (xs : List Int) (ls : List Loc) (ιs : List label) (ς ς' : label_state)
    (ha : label_state_alloc_list xs ls ιs ς ς') (hl : xs.length = ls.length) :
    ιs = ls.map (fun _ => ()) := by
  have he := hl.symm.trans (ha hl)
  clear ha hl
  induction ls generalizing ιs with
  | nil => cases ιs <;> first | rfl | contradiction
  | cons l ls ih =>
    cases ιs with
    | nil => contradiction
    | cons ι ιs => cases ι; rw [List.map_cons,ih ιs (Nat.succ.inj he)]

@[rocq_alias dimsum.examples.rec.label_state_alloc_zip_with_fmap]
theorem label_state_alloc_zip_with_fmap (xs : List Int) (ls : List Loc) (ιs : List label)
    (h h' : HeapState) (ς ς' : label_state)
    (ha : heap_alloc_list xs ls h h') (hl : label_state_alloc_list xs ls ιs ς ς') :
    List.zipWith ValLoc ls ιs = ls.map (fun l => ValLoc l ()) := by
  rw [label_state_alloc_list_default_inv _ _ _ _ _ hl (heap_alloc_list_length _ _ _ _ ha)]
  clear ha hl
  induction ls with
  | nil => rfl
  | cons l ls ih => rw [List.map_cons,List.map_cons,List.zipWith_cons_cons,ih]

end DefaultRec

meta section
open DimSum.StepInput Lean Meta Elab Tactic

/-- Follow the same evaluation contexts as RecExprFill, stopping at
the first non-value argument of a call. -/
def exposeRecStep (input : Expr) : MetaM Expr := do
  let mut e := input
  let mut rebuild : Expr → Expr := id
  repeat
    if e.isAppOf ``expr_fill then
      rebuild := rebuild ∘ mkApp e.appFn!
      e := e.appArg!
      continue
    let t ← constructorHead e
    if t.isAppOf ``Val then return rebuild (← changeArg t 1 constructorHead)
    let some c := t.getAppFn.constName? | return rebuild t
    let args := t.getAppArgs
    let i ← match c with
      | ``RecExpr.BinOp | ``RecExpr.Store | ``RecExpr.Load | ``RecExpr.If | ``RecExpr.Call => pure 1
      | ``RecExpr.LetE | ``RecExpr.FreeA | ``RecExpr.ReturnExt => pure 2
      | _ => return rebuild t
    let lhs ← if args[i]!.isAppOf ``expr_fill then pure args[i]! else constructorHead args[i]!
    let rebuildArg := fun a j x => mkAppN t.getAppFn (Array.set! a j x)
    if !lhs.isAppOf ``Val then
      rebuild := rebuild ∘ rebuildArg args i
      e := lhs
      continue
    let args := args.set! i (← changeArg lhs 1 constructorHead)
    if c == ``RecExpr.Call then
      rebuild := rebuild ∘ rebuildArg args 2
      let mut xs := args[2]!
      repeat
        if xs.isAppOf ``List.map then return rebuild xs
        let a ← constructorHead xs
        if !a.isAppOf ``List.cons then return rebuild a
        let head ← constructorHead a.appFn!.appArg!
        if !head.isAppOf ``Val then
          rebuild := rebuild ∘ fun x => mkApp2 a.appFn!.appFn! x a.appArg!
          e := head
          break
        rebuild := rebuild ∘ mkApp (mkApp a.appFn!.appFn! head)
        xs := a.appArg!
      continue
    if c == ``RecExpr.BinOp || c == ``RecExpr.Store then
      let args ← if c == ``RecExpr.BinOp then
          pure (args.set! 2 (← constructorHead args[2]!))
        else pure args
      rebuild := rebuild ∘ rebuildArg args (args.size - 1)
      e := args.back!
      continue
    return rebuild (mkAppN t.getAppFn args)

elab_rules : tactic
  | `(tactic| prepare_step $side:ident) => do
    let f := fun s => do
      let st ← constructorHead s
      if st.isAppOf ``Rec then changeArg st 1 exposeRecStep else pure s
    prepare side.getId.eraseMacroScopes ``rec_trans f fun t => do
      if t.isAppOf ``RecExprFill then changeArg t 1 exposeRecStep else pure t

end
end DimSum.Examples
