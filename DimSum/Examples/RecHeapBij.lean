/-
DimSum, dimsum_examples/rec_heap_bij.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import Iris.Algebra.HeapView
public import DimSum.ProofTechniques
public import DimSum.Prepost
public import DimSum.Stdpp.Difference
public import DimSum.Stdpp.Submap
public import DimSum.Stdpp.AssocList
import DimSum.Link
import DimSum.Axioms
import DimSum.Iris.Adapter.BigOp
public import DimSum.Examples.Rec

/-! The original Rec heap bijection. Upstream marks this file obsolete and uses RecHeapBij2 in the compiler. -/

@[expose] public section

noncomputable section
namespace DimSum.Examples
namespace RecHeapBij
open Iris Iris.Std Iris.ORA Iris.BI Iris.BI.BIBase Iris.Std.PartialMap
  Iris.Std.LawfulPartialMap Iris.Std.LawfulFiniteMap Iris.Std.LawfulFiniteSet
  BigSepL BigSepL2 BigSepM BigSepM2 BigSepS
local stepindex Nat
attribute [local instance] default_rec_label_params
universe s
local prefix:max "ι" => Ident.ofString
local notation "Block" => GMap Int RecVal
local notation "Blocks" => GMap Prov Block
local notation "Rel" => GMap Prov Prov
local notation "PS" => GSet Prov

/-! ## Bijections, private blocks and statics (19–117) -/

@[rocq_alias dimsum.examples.rec_heap_bij.heap_bij_elem]
inductive HeapBijElem where
  | HBShared (p : Prov)
  | HBConstant (h : Block)

attribute [rocq_alias dimsum.examples.rec_heap_bij.HBShared] HeapBijElem.HBShared
attribute [rocq_alias dimsum.examples.rec_heap_bij.HBConstant] HeapBijElem.HBConstant
export HeapBijElem (HBShared HBConstant)

@[rocq_alias dimsum.examples.rec_heap_bij.heap_bij_elemO]
instance heap_bij_elemO : OFE HeapBijElem := OFE.ofDiscrete _
instance : OFE.Discrete HeapBijElem := ⟨fun h => h⟩

@[rocq_alias dimsum.examples.rec_heap_bij.heap_bij_priv_elem]
inductive HeapBijPrivElem where
  | HBIConstant (h : Block)

attribute [rocq_alias dimsum.examples.rec_heap_bij.HBIConstant] HeapBijPrivElem.HBIConstant
export HeapBijPrivElem (HBIConstant)

@[rocq_alias dimsum.examples.rec_heap_bij.heap_bij_priv_elemO]
instance heap_bij_priv_elemO : OFE HeapBijPrivElem := OFE.ofDiscrete _
instance : OFE.Discrete HeapBijPrivElem := ⟨fun h => h⟩
instance : OFE PS := OFE.ofDiscrete _
instance : OFE.Discrete PS := ⟨fun h => h⟩

local notation "SharedView" => HeapView Prov (Agree HeapBijElem) (GMap Prov)
local notation "PrivView" => HeapView Prov (Agree HeapBijPrivElem) (GMap Prov)

@[rocq_alias dimsum.examples.rec_heap_bij.heap_bijUR]
abbrev heap_bijUR := Option (Agree PS) × SharedView × PrivView

instance heap_bijUR_camera : UCMRA heap_bijUR := UCMRA.ofIsInc

instance : ORA.Discrete heap_bijUR :=
  inferInstanceAs (ORA.Discrete (Option (Agree PS) × SharedView × PrivView))

@[instance, rocq_alias dimsum.examples.rec_heap_bij.heap_bijUR_shrink]
opaque heap_bijUR_shrink : Shrink.{0,0} heap_bijUR := by solve_shrink

@[rocq_alias dimsum.examples.rec_heap_bij.heap_bijUR_s_inj]
def heap_bijUR_s_inj (r : SharedView) : heap_bijUR := (none,r,unit)
@[rocq_alias dimsum.examples.rec_heap_bij.heap_bijUR_i_inj]
def heap_bijUR_i_inj (r : PrivView) : heap_bijUR := (none,unit,r)
@[rocq_alias dimsum.examples.rec_heap_bij.heap_bijUR_statics_inj]
def heap_bijUR_statics_inj (r : Agree PS) : heap_bijUR := (some r,unit,unit)

@[rocq_alias dimsum.examples.rec_heap_bij.same_prov_kind]
def same_prov_kind (p₁ p₂ : Prov) : Prop :=
  match p₁,p₂ with
  | ProvBlock _, ProvBlock _ => True
  | ProvStatic _ _, ProvStatic _ _ => p₁ = p₂
  | _, _ => False

@[rocq_alias dimsum.examples.rec_heap_bij.same_prov_kind_equiv]
theorem same_prov_kind_equiv : Equivalence same_prov_kind where
  refl p := by cases p <;> simp [same_prov_kind]
  symm := by
    intro p q
    cases p <;> cases q <;> simp [same_prov_kind]
    grind
  trans := by
    intro p q r
    cases p <;> cases q <;> cases r <;> simp [same_prov_kind]
    grind

instance : Std.Refl same_prov_kind := ⟨same_prov_kind_equiv.refl⟩
instance : Std.Symm same_prov_kind := ⟨fun _ _ => same_prov_kind_equiv.symm⟩
instance : Trans same_prov_kind same_prov_kind same_prov_kind := ⟨same_prov_kind_equiv.trans⟩

@[rocq_alias dimsum.examples.rec_heap_bij.same_prov_kind_static_l]
theorem same_prov_kind_static_l (p₁ p₂ : Prov) :
    same_prov_kind p₁ p₂ → is_ProvStatic p₁ → p₁ = p₂ := by
  cases p₁ <;> cases p₂ <;> simp [same_prov_kind,is_ProvStatic]

@[rocq_alias dimsum.examples.rec_heap_bij.same_prov_kind_static_r]
theorem same_prov_kind_static_r (p₁ p₂ : Prov) :
    same_prov_kind p₁ p₂ → is_ProvStatic p₂ → p₁ = p₂ := by
  cases p₁ <;> cases p₂ <;> simp [same_prov_kind,is_ProvStatic]

@[rocq_alias dimsum.examples.rec_heap_bij.same_prov_kind_is_ProvBlock_iff]
theorem same_prov_kind_is_ProvBlock_iff (p₁ p₂ : Prov) :
    same_prov_kind p₁ p₂ → (is_ProvBlock p₁ ↔ is_ProvBlock p₂) := by
  cases p₁ <;> cases p₂ <;> simp [same_prov_kind,is_ProvBlock]

@[rocq_alias dimsum.examples.rec_heap_bij.heap_bij]
structure HeapBij where
  hb_bij : GMap Prov HeapBijElem
  hb_priv_i : Blocks
  hb_disj : ∀ ps pi, hb_bij !! ps = some (HBShared pi) → hb_priv_i !! pi = none
  hb_iff : ∀ pi ps ps', hb_bij !! ps = some (HBShared pi) → hb_bij !! ps' = some (HBShared pi) → ps = ps'
  hb_shared_prov : ∀ ps pi, hb_bij !! ps = some (HBShared pi) → same_prov_kind pi ps

attribute [rocq_alias dimsum.examples.rec_heap_bij.HeapBij] HeapBij.mk
attribute [rocq_alias dimsum.examples.rec_heap_bij.hb_bij] HeapBij.hb_bij
attribute [rocq_alias dimsum.examples.rec_heap_bij.hb_priv_i] HeapBij.hb_priv_i
attribute [rocq_alias dimsum.examples.rec_heap_bij.hb_disj] HeapBij.hb_disj
attribute [rocq_alias dimsum.examples.rec_heap_bij.hb_iff] HeapBij.hb_iff
attribute [rocq_alias dimsum.examples.rec_heap_bij.hb_shared_prov] HeapBij.hb_shared_prov
export HeapBij (hb_bij hb_priv_i hb_disj hb_iff hb_shared_prov)

meta section
open Lean Meta Elab Tactic

def sharedLookup? (ty : Expr) : Option (Expr × Expr × Expr) := do
  let some (_,lhs,rhs) := ty.eq? | none
  let_expr Iris.Std.PartialMap.get? _ _ _ _ m ps := lhs | none
  let_expr HeapBij.hb_bij bij := m | none
  let_expr Option.some _ v := rhs | none
  let_expr HeapBijElem.HBShared pi := v | none
  return (bij,pi,ps)

/-- Use uniqueness in each shared fiber, retaining its first lookup. -/
scoped elab "simplify_bij" : tactic => focus do
  evalTactic (← `(tactic| subst_vars))
  while !(← getGoals).isEmpty do
    let some (h,id) ← withMainContext do
      let mut seen := #[]
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        let some (bij,pi,ps) := sharedLookup? (← instantiateMVars d.type) | continue
        for (b,i,s,h) in seen do
          if b == bij && i == pi then
            return some (← mkAppM ``HeapBij.hb_iff #[bij,pi,s,ps,h,d.toExpr],d.fvarId)
        seen := seen.push (bij,pi,ps,d.toExpr)
      return none
      | break
    liftMetaTactic fun g => do
      let g ← g.assert (← mkFreshUserName `heq) (← inferType h) h
      let (_,g) ← g.intro1P
      return [← g.clear id]
    evalTactic (← `(tactic| subst_vars))

end

@[rocq_alias dimsum.examples.rec_heap_bij.heap_bij_eq]
theorem heap_bij_eq (bij₁ bij₂ : HeapBij) :
    bij₁ = bij₂ ↔ hb_bij bij₁ = hb_bij bij₂ ∧ hb_priv_i bij₁ = hb_priv_i bij₂ := by
  cases bij₁
  cases bij₂
  simp

@[rocq_alias dimsum.examples.rec_heap_bij.heap_bij_empty]
instance heap_bij_empty : EmptyCollection HeapBij :=
  ⟨⟨∅,∅,by simp [get?_empty],by simp [get?_empty],by simp [get?_empty]⟩⟩

@[rocq_alias dimsum.examples.rec_heap_bij.hb_shared_static_eq_s]
theorem hb_shared_static_eq_s (bij : HeapBij) (ps pi : Prov) :
    hb_bij bij !! ps = some (HBShared pi) → is_ProvStatic ps → pi = ps :=
  fun h => same_prov_kind_static_r _ _ (hb_shared_prov _ _ _ h)

@[rocq_alias dimsum.examples.rec_heap_bij.hb_shared_static_eq_i]
theorem hb_shared_static_eq_i (bij : HeapBij) (ps pi : Prov) :
    hb_bij bij !! ps = some (HBShared pi) → is_ProvStatic pi → pi = ps :=
  fun h => same_prov_kind_static_l _ _ (hb_shared_prov _ _ _ h)

/-! ## Projections and their lookup laws (119–221) -/

@[rocq_alias dimsum.examples.rec_heap_bij.hb_shared]
def hb_shared (bij : HeapBij) : Rel :=
  bindAlter (fun _ v => match v with | HBShared p => some p | _ => none) (hb_bij bij)

@[rocq_alias dimsum.examples.rec_heap_bij.hb_shared_lookup]
theorem hb_shared_lookup (bij : HeapBij) (ps : Prov) :
    hb_shared bij !! ps = (hb_bij bij !! ps).bind
      (fun v => match v with | HBShared p => some p | _ => none) :=
  get?_bindAlter

@[rocq_alias dimsum.examples.rec_heap_bij.hb_shared_lookup_Some]
theorem hb_shared_lookup_Some (bij : HeapBij) (ps pi : Prov) :
    hb_shared bij !! ps = some pi ↔ hb_bij bij !! ps = some (HBShared pi) := by
  rw [hb_shared_lookup]
  cases hb_bij bij !! ps with
  | none => simp
  | some v => cases v <;> simp

@[rocq_alias dimsum.examples.rec_heap_bij.hb_shared_lookup_None]
theorem hb_shared_lookup_None (bij : HeapBij) (ps : Prov) :
    hb_shared bij !! ps = none ↔ ∀ pi, hb_bij bij !! ps = some (HBShared pi) → False := by
  rw [hb_shared_lookup]
  cases hb_bij bij !! ps with
  | none => simp
  | some v => cases v <;> simp

@[rocq_alias dimsum.examples.rec_heap_bij.hb_shared_rev]
def hb_shared_rev (bij : HeapBij) : Rel :=
  PartialMap.ofList ((Stdpp.map_to_list (hb_shared bij)).map fun x => (x.2,x.1))

@[rocq_alias dimsum.examples.rec_heap_bij.hb_shared_rev_lookup_Some]
theorem hb_shared_rev_lookup_Some (bij : HeapBij) (ps pi : Prov) :
    hb_shared_rev bij !! pi = some ps ↔ hb_bij bij !! ps = some (HBShared pi) := by
  rw [hb_shared_rev,← LawfulFiniteMap.mem_ofList, List.mem_map,← hb_shared_lookup_Some]
  · constructor
    · rintro ⟨⟨s,i⟩,he,h⟩
      cases h
      exact Stdpp.map_to_list_mem.mp he
    · exact fun h => ⟨(ps,pi),Stdpp.map_to_list_mem.mpr h,rfl⟩
  · rw [List.map_map]
    refine FromMathlib.Nodup.map_on ?_ ((Stdpp.map_to_list_perm _).symm.nodup nodup_toList)
    rintro ⟨s,i⟩ hs ⟨s',i'⟩ hs' he
    change i = i' at he
    subst i'
    have h := (hb_shared_lookup_Some ..).mp (Stdpp.map_to_list_mem.mp hs)
    have h' := (hb_shared_lookup_Some ..).mp (Stdpp.map_to_list_mem.mp hs')
    simplify_bij
    rfl

@[rocq_alias dimsum.examples.rec_heap_bij.hb_shared_s]
def hb_shared_s (bij : HeapBij) : PS := FiniteMap.dom_set (hb_shared bij)

@[rocq_alias dimsum.examples.rec_heap_bij.elem_of_hb_shared_s]
theorem elem_of_hb_shared_s (bij : HeapBij) (ps : Prov) :
    ps ∈ hb_shared_s bij ↔ ∃ pi, hb_bij bij !! ps = some (HBShared pi) := by
  simp only [hb_shared_s,mem_dom_set,Option.isSome_iff_exists,hb_shared_lookup_Some]

@[rocq_alias dimsum.examples.rec_heap_bij.hb_shared_s_empty]
theorem hb_shared_s_empty : hb_shared_s ∅ = ∅ := by
  apply LawfulSet.ext
  intro p
  simp [elem_of_hb_shared_s,show hb_bij ∅ = ∅ from rfl,get?_empty,mem_empty]

@[rocq_alias dimsum.examples.rec_heap_bij.hb_shared_i]
def hb_shared_i (bij : HeapBij) : PS :=
  LawfulSet.ofList ((Stdpp.map_to_list (hb_bij bij)).filterMap fun x =>
    match x.2 with | HBShared p => some p | _ => none)

@[rocq_alias dimsum.examples.rec_heap_bij.elem_of_hb_shared_i]
theorem elem_of_hb_shared_i (bij : HeapBij) (p₁ : Prov) :
    p₁ ∈ hb_shared_i bij ↔ ∃ p₂, hb_bij bij !! p₂ = some (HBShared p₁) := by
  rw [hb_shared_i,← LawfulSet.mem_ofList,List.mem_filterMap]
  constructor
  · rintro ⟨⟨s,v⟩,he,h⟩
    cases v with
    | HBShared i => cases h; exact ⟨s,Stdpp.map_to_list_mem.mp he⟩
    | HBConstant => cases h
  · rintro ⟨s,h⟩
    exact ⟨(s,HBShared p₁),Stdpp.map_to_list_mem.mpr h,rfl⟩

@[rocq_alias dimsum.examples.rec_heap_bij.hb_shared_i_static]
theorem hb_shared_i_static (p : Prov) (bij : HeapBij) (hp : is_ProvStatic p) :
    p ∈ hb_shared_i bij ↔ p ∈ hb_shared_s bij := by
  rw [elem_of_hb_shared_i,elem_of_hb_shared_s]
  constructor
  · rintro ⟨q,h⟩
    have := same_prov_kind_static_l _ _ (hb_shared_prov _ _ _ h) hp
    subst q
    exact ⟨_,h⟩
  · rintro ⟨q,h⟩
    have := same_prov_kind_static_r _ _ (hb_shared_prov _ _ _ h) hp
    subst q
    exact ⟨_,h⟩

@[rocq_alias dimsum.examples.rec_heap_bij.hb_shared_i_empty]
theorem hb_shared_i_empty : hb_shared_i ∅ = ∅ := by
  apply LawfulSet.ext
  intro p
  simp [elem_of_hb_shared_i,show hb_bij ∅ = ∅ from rfl,get?_empty,mem_empty]

@[rocq_alias dimsum.examples.rec_heap_bij.hb_priv_s]
def hb_priv_s (bij : HeapBij) : Blocks :=
  bindAlter (fun _ v => match v with | HBConstant h => some h | _ => none) (hb_bij bij)

@[rocq_alias dimsum.examples.rec_heap_bij.hb_priv_s_lookup_None]
theorem hb_priv_s_lookup_None (bij : HeapBij) (ps : Prov) :
    hb_priv_s bij !! ps = none ↔ ∀ h, hb_bij bij !! ps = some (HBConstant h) → False := by
  rw [hb_priv_s,get?_bindAlter]
  cases hb_bij bij !! ps with
  | none => simp
  | some v => cases v <;> simp

@[rocq_alias dimsum.examples.rec_heap_bij.hb_priv_s_lookup_Some]
theorem hb_priv_s_lookup_Some (bij : HeapBij) (ps : Prov) (h : Block) :
    hb_priv_s bij !! ps = some h ↔ hb_bij bij !! ps = some (HBConstant h) := by
  rw [hb_priv_s,get?_bindAlter]
  cases hb_bij bij !! ps with
  | none => simp
  | some v => cases v <;> simp

@[rocq_alias dimsum.examples.rec_heap_bij.hb_provs_i]
def hb_provs_i (bij : HeapBij) : PS := FiniteMap.dom_set (hb_priv_i bij) ∪ hb_shared_i bij

@[rocq_alias dimsum.examples.rec_heap_bij.elem_of_hb_provs_i]
theorem elem_of_hb_provs_i (bij : HeapBij) (pi : Prov) :
    pi ∈ hb_provs_i bij ↔ (∃ h, hb_priv_i bij !! pi = some h) ∨
      ∃ ps, hb_bij bij !! ps = some (HBShared pi) := by
  rw [hb_provs_i,mem_union,mem_dom_set,Option.isSome_iff_exists,elem_of_hb_shared_i]

@[rocq_alias dimsum.examples.rec_heap_bij.hb_provs_i_empty]
theorem hb_provs_i_empty : hb_provs_i ∅ = ∅ := by
  apply LawfulSet.ext
  intro p
  simp [elem_of_hb_provs_i,show hb_priv_i ∅ = ∅ from rfl,show hb_bij ∅ = ∅ from rfl,get?_empty,mem_empty]

/-! ## Sharing and updating constants (223–430) -/

private theorem fresh_priv {p : Prov} {bij : HeapBij} (h : p ∉ hb_provs_i bij) :
    hb_priv_i bij !! p = none := by
  cases e : hb_priv_i bij !! p with
  | none => rfl
  | some v => exact (h ((elem_of_hb_provs_i ..).mpr (.inl ⟨v,e⟩))).elim

private theorem fresh_shared {p q : Prov} {bij : HeapBij} (h : p ∉ hb_provs_i bij)
    (he : hb_bij bij !! q = some (HBShared p)) : False :=
  h ((elem_of_hb_provs_i ..).mpr (.inr ⟨q,he⟩))

@[rocq_alias dimsum.examples.rec_heap_bij.hb_share]
def hb_share (p₁ p₂ : Prov) (bij : HeapBij)
    (h : p₁ ∉ hb_provs_i bij) (hk : same_prov_kind p₁ p₂) : HeapBij where
  hb_bij := <[p₂ := HBShared p₁]>(hb_bij bij)
  hb_priv_i := hb_priv_i bij
  hb_disj := by
    intro ps pi hs
    rcases get?_insert_some_iff.mp hs with ⟨rfl,he⟩ | ⟨_,he⟩
    · cases he; exact fresh_priv h
    · exact hb_disj bij ps pi he
  hb_iff := by
    intro pi ps ps' hs hs'
    rcases get?_insert_some_iff.mp hs with ⟨rfl,he⟩ | ⟨_,he⟩ <;>
      rcases get?_insert_some_iff.mp hs' with ⟨rfl,he'⟩ | ⟨_,he'⟩
    · rfl
    · cases he; exact (fresh_shared h he').elim
    · cases he'; exact (fresh_shared h he).elim
    · exact hb_iff bij pi ps ps' he he'
  hb_shared_prov := by
    intro ps pi hs
    rcases get?_insert_some_iff.mp hs with ⟨rfl,he⟩ | ⟨_,he⟩
    · cases he; exact hk
    · exact hb_shared_prov bij ps pi he

private theorem share_cases {s : Rel} {bij : HeapBij} {ps pi : Prov}
    (he : (PartialMap.map HBShared s ∪ₘ hb_bij bij) !! ps = some (HBShared pi)) :
    s !! ps = some pi ∨ hb_bij bij !! ps = some (HBShared pi) := by
  rw [lookup_union_Some_raw,get?_map] at he
  rcases he with h | ⟨_,h⟩
  · left
    simpa using h
  · exact .inr h

@[rocq_alias dimsum.examples.rec_heap_bij.hb_share_big]
def hb_share_big (s : Rel) (bij : HeapBij)
    (hf : ∀ p₁ p₂, s !! p₂ = some p₁ → p₁ ∉ hb_provs_i bij)
    (ha : ∀ p₁ p₂ p₂', s !! p₂ = some p₁ → s !! p₂' = some p₁ → p₂ = p₂')
    (hk : ∀ p₁ p₂, s !! p₂ = some p₁ → same_prov_kind p₁ p₂) : HeapBij where
  hb_bij := PartialMap.map HBShared s ∪ₘ hb_bij bij
  hb_priv_i := hb_priv_i bij
  hb_disj := by
    intro ps pi hs
    exact (share_cases hs).elim (fun h => fresh_priv (hf _ _ h)) (hb_disj bij ps pi)
  hb_iff := by
    intro pi ps ps' hs hs'
    rcases share_cases hs with h | h <;> rcases share_cases hs' with h' | h'
    · exact ha _ _ _ h h'
    · exact (fresh_shared (hf _ _ h) h').elim
    · exact (fresh_shared (hf _ _ h') h).elim
    · exact hb_iff bij pi ps ps' h h'
  hb_shared_prov := by
    intro ps pi hs
    exact (share_cases hs).elim (hk pi ps) (hb_shared_prov bij ps pi)

@[rocq_alias dimsum.examples.rec_heap_bij.hb_share_big_empty]
theorem hb_share_big_empty (bij : HeapBij) hf ha hk : hb_share_big ∅ bij hf ha hk = bij := by
  apply (heap_bij_eq ..).mpr
  simp only [hb_share_big,map_empty,map_empty_union,and_self]

def restrict_shared (bij : HeapBij) (m : GMap Prov HeapBijElem)
    (hm : ∀ ps pi, m !! ps = some (HBShared pi) → hb_bij bij !! ps = some (HBShared pi)) :
    HeapBij where
  hb_bij := m
  hb_priv_i := hb_priv_i bij
  hb_disj ps pi hs := hb_disj bij ps pi (hm ps pi hs)
  hb_iff pi ps ps' hs hs' := hb_iff bij pi ps ps' (hm ps pi hs) (hm ps' pi hs')
  hb_shared_prov ps pi hs := hb_shared_prov bij ps pi (hm ps pi hs)

@[rocq_alias dimsum.examples.rec_heap_bij.hb_update_const_s]
def hb_update_const_s (p : Prov) (h : Block) (bij : HeapBij) : HeapBij :=
  restrict_shared bij (<[p := HBConstant h]>(hb_bij bij)) fun _ _ he => by
    rcases get?_insert_some_iff.mp he with ⟨_,he⟩ | ⟨_,he⟩
    · cases he
    · exact he

theorem const_lookup (s : Blocks) (bij : HeapBij) (ps pi : Prov) :
    (PartialMap.map HBConstant s ∪ₘ hb_bij bij) !! ps = some (HBShared pi) ↔
      s !! ps = none ∧ hb_bij bij !! ps = some (HBShared pi) := by
  rw [lookup_union_Some_raw,get?_map]
  cases s !! ps <;> simp

@[rocq_alias dimsum.examples.rec_heap_bij.hb_update_const_s_big]
def hb_update_const_s_big (s : Blocks) (bij : HeapBij) : HeapBij :=
  restrict_shared bij (PartialMap.map HBConstant s ∪ₘ hb_bij bij)
    fun _ _ he => ((const_lookup ..).mp he).2

@[rocq_alias dimsum.examples.rec_heap_bij.hb_update_const_s_big_empty]
theorem hb_update_const_s_big_empty (bij : HeapBij) : hb_update_const_s_big ∅ bij = bij := by
  apply (heap_bij_eq ..).mpr
  simp only [hb_update_const_s_big,restrict_shared,map_empty,map_empty_union,and_self]

@[rocq_alias dimsum.examples.rec_heap_bij.hb_update_const_s_big_insert]
theorem hb_update_const_s_big_insert (bij : HeapBij) (p₂ : Prov) (h : Block) (s : Blocks) :
    hb_update_const_s_big (<[p₂ := h]>s) bij = hb_update_const_s p₂ h (hb_update_const_s_big s bij) := by
  apply (heap_bij_eq ..).mpr
  simp only [hb_update_const_s_big,hb_update_const_s,restrict_shared,map_insert,insert_union_l,and_self]

private theorem const_shared_disjoint (s : Blocks) (bij : HeapBij)
    (hd : (FiniteMap.dom_set s : PS) ## hb_shared_s bij) (ps pi : Prov) :
    hb_bij (hb_update_const_s_big s bij) !! ps = some (HBShared pi) ↔
      hb_bij bij !! ps = some (HBShared pi) := by
  refine (const_lookup s bij ps pi).trans ⟨And.right,fun h => ⟨?_,h⟩⟩
  have hn : ps ∉ (FiniteMap.dom_set s : PS) :=
    not_elem_of_disjoint _ _ _ ((elem_of_hb_shared_s ..).mpr ⟨pi,h⟩) (LawfulSet.disjoint_symm hd)
  simpa [mem_dom_set] using hn

@[rocq_alias dimsum.examples.rec_heap_bij.hb_shared_i_hb_update_const_s_big]
theorem hb_shared_i_hb_update_const_s_big (s : Blocks) (bij : HeapBij)
    (hd : (FiniteMap.dom_set s : PS) ## hb_shared_s bij) :
    hb_shared_i (hb_update_const_s_big s bij) = hb_shared_i bij := by
  apply LawfulSet.ext
  intro p
  simp only [elem_of_hb_shared_i,const_shared_disjoint s bij hd]

@[rocq_alias dimsum.examples.rec_heap_bij.hb_shared_s_hb_update_const_s_big]
theorem hb_shared_s_hb_update_const_s_big (s : Blocks) (bij : HeapBij)
    (hd : (FiniteMap.dom_set s : PS) ## hb_shared_s bij) :
    hb_shared_s (hb_update_const_s_big s bij) = hb_shared_s bij := by
  apply LawfulSet.ext
  intro p
  simp only [elem_of_hb_shared_s,const_shared_disjoint s bij hd]

@[rocq_alias dimsum.examples.rec_heap_bij.hb_provs_i_hb_update_const_s_big]
theorem hb_provs_i_hb_update_const_s_big (s : Blocks) (bij : HeapBij)
    (hd : (FiniteMap.dom_set s : PS) ## hb_shared_s bij) :
    hb_provs_i (hb_update_const_s_big s bij) = hb_provs_i bij := by
  rw [hb_provs_i,hb_shared_i_hb_update_const_s_big s bij hd]
  rfl

@[rocq_alias dimsum.examples.rec_heap_bij.hb_update_const_i]
def hb_update_const_i (p : Prov) (h : Block) (bij : HeapBij) (hn : p ∉ hb_shared_i bij) :
    HeapBij where
  hb_bij := hb_bij bij
  hb_priv_i := <[p := h]>(hb_priv_i bij)
  hb_disj := by
    intro ps pi he
    have hne : p ≠ pi := by
      rintro rfl
      exact hn ((elem_of_hb_shared_i ..).mpr ⟨_,he⟩)
    rw [get?_insert_ne hne,hb_disj _ _ _ he]
  hb_iff := hb_iff bij
  hb_shared_prov := hb_shared_prov bij

@[rocq_alias dimsum.examples.rec_heap_bij.hb_update_const_i_big]
def hb_update_const_i_big (s : Blocks) (bij : HeapBij)
    (hd : (FiniteMap.dom_set s : PS) ## hb_shared_i bij) : HeapBij where
  hb_bij := hb_bij bij
  hb_priv_i := s ∪ₘ hb_priv_i bij
  hb_disj := by
    intro ps pi he
    have hn : pi ∉ (FiniteMap.dom_set s : PS) :=
      not_elem_of_disjoint _ _ _ ((elem_of_hb_shared_i ..).mpr ⟨ps,he⟩) (LawfulSet.disjoint_symm hd)
    exact (lookup_union_None ..).mpr ⟨by simpa [mem_dom_set] using hn,hb_disj _ _ _ he⟩
  hb_iff := hb_iff bij
  hb_shared_prov := hb_shared_prov bij

@[rocq_alias dimsum.examples.rec_heap_bij.hb_shared_i_hb_update_const_i_big]
theorem hb_shared_i_hb_update_const_i_big (s : Blocks) (bij : HeapBij) hd :
    hb_shared_i (hb_update_const_i_big s bij hd) = hb_shared_i bij := by
  apply LawfulSet.ext
  intro p
  rw [elem_of_hb_shared_i,elem_of_hb_shared_i]
  rfl

@[rocq_alias dimsum.examples.rec_heap_bij.hb_shared_s_hb_update_const_i_big]
theorem hb_shared_s_hb_update_const_i_big (s : Blocks) (bij : HeapBij) hd :
    hb_shared_s (hb_update_const_i_big s bij hd) = hb_shared_s bij := by
  apply LawfulSet.ext
  intro p
  rw [elem_of_hb_shared_s,elem_of_hb_shared_s]
  rfl

@[rocq_alias dimsum.examples.rec_heap_bij.hb_provs_i_hb_update_const_i_big]
theorem hb_provs_i_hb_update_const_i_big (s : Blocks) (bij : HeapBij) hd :
    hb_provs_i (hb_update_const_i_big s bij hd) = FiniteMap.dom_set s ∪ hb_provs_i bij := by
  rw [hb_provs_i,hb_shared_i_hb_update_const_i_big]
  change (FiniteMap.dom_set (s ∪ₘ hb_priv_i bij) : PS) ∪ hb_shared_i bij = _
  rw [dom_union_L,hb_provs_i]
  apply LawfulSet.ext
  simp only [mem_union,or_assoc,implies_true]

@[rocq_alias dimsum.examples.rec_heap_bij.hb_update_const_i_big_alt]
def hb_update_const_i_big_alt (s : Blocks) (bij : HeapBij) : HeapBij := by
  classical
  exact if hd : (FiniteMap.dom_set s : PS) ## hb_shared_i bij then hb_update_const_i_big s bij hd else ∅

@[rocq_alias dimsum.examples.rec_heap_bij.hb_update_const_i_big_alt_eq]
theorem hb_update_const_i_big_alt_eq (s : Blocks) (bij : HeapBij) hd :
    hb_update_const_i_big s bij hd = hb_update_const_i_big_alt s bij := by
  rw [hb_update_const_i_big_alt,heap_bij_eq,dite_eq_left hd]
  exact ⟨rfl,rfl⟩

@[rocq_alias dimsum.examples.rec_heap_bij.hb_update_const_i_big_alt_empty]
theorem hb_update_const_i_big_alt_empty (bij : HeapBij) : hb_update_const_i_big_alt ∅ bij = bij := by
  have hd : (FiniteMap.dom_set (∅ : Blocks) : PS) ## hb_shared_i bij := by
    rw [dom_empty_L]
    exact LawfulSet.disjoint_empty_left
  rw [← hb_update_const_i_big_alt_eq _ _ hd,heap_bij_eq]
  exact ⟨rfl,map_empty_union _⟩

@[rocq_alias dimsum.examples.rec_heap_bij.hb_update_const_i_big_alt_insert]
theorem hb_update_const_i_big_alt_insert (bij : HeapBij) (p₂ : Prov) (h : Block) (s : Blocks) hn
    (hd : (FiniteMap.dom_set s : PS) ## hb_shared_i bij) :
    hb_update_const_i_big_alt (<[p₂ := h]>s) bij =
      hb_update_const_i p₂ h (hb_update_const_i_big_alt s bij) hn := by
  have hd' : (FiniteMap.dom_set (<[p₂ := h]>s) : PS) ## hb_shared_i bij := by
    rw [dom_insert_L]
    rw [← hb_update_const_i_big_alt_eq _ _ hd,hb_shared_i_hb_update_const_i_big] at hn
    rintro i ⟨hi,he⟩
    rcases mem_union.mp hi with hi | hi
    · exact hn ((mem_singleton.mp hi) ▸ he)
    · exact hd i ⟨hi,he⟩
  rw [← hb_update_const_i_big_alt_eq _ _ hd',heap_bij_eq]
  simp only [hb_update_const_i_big,hb_update_const_i,← hb_update_const_i_big_alt_eq _ _ hd,
    insert_union_l,and_self]

/-! ## Deletion and the resulting provenance sets (432–592) -/

@[rocq_alias dimsum.examples.rec_heap_bij.hb_delete_s]
def hb_delete_s (p : Prov) (bij : HeapBij) : HeapBij :=
  restrict_shared bij (delete (hb_bij bij) p) fun _ _ he => (get?_delete_some_iff.mp he).2

@[rocq_alias dimsum.examples.rec_heap_bij.hb_provs_i_delete_s]
theorem hb_provs_i_delete_s (p : Prov) (bij : HeapBij) (hn : p ∉ hb_shared_s bij) :
    hb_provs_i (hb_delete_s p bij) = hb_provs_i bij := by
  apply LawfulSet.ext
  intro pi
  rw [elem_of_hb_provs_i,elem_of_hb_provs_i]
  refine or_congr Iff.rfl (exists_congr fun ps => ?_)
  refine get?_delete_some_iff.trans ⟨And.right,fun he => ⟨?_,he⟩⟩
  rintro rfl
  exact hn ((elem_of_hb_shared_s ..).mpr ⟨_,he⟩)

@[rocq_alias dimsum.examples.rec_heap_bij.hb_shared_delete_s]
theorem hb_shared_delete_s (p : Prov) (bij : HeapBij) :
    hb_shared (hb_delete_s p bij) = delete (hb_shared bij) p := by
  apply equiv_iff_eq.mp
  intro k
  apply Option.ext
  intro v
  simp only [get?_delete_some_iff,hb_shared_lookup_Some,hb_delete_s,restrict_shared]

@[rocq_alias dimsum.examples.rec_heap_bij.hb_priv_s_delete_s]
theorem hb_priv_s_delete_s (p : Prov) (bij : HeapBij) :
    hb_priv_s (hb_delete_s p bij) = delete (hb_priv_s bij) p := by
  apply equiv_iff_eq.mp
  intro k
  apply Option.ext
  intro v
  simp only [get?_delete_some_iff,hb_priv_s_lookup_Some,hb_delete_s,restrict_shared]

@[rocq_alias dimsum.examples.rec_heap_bij.hb_delete_s_big]
def hb_delete_s_big (s : Blocks) (bij : HeapBij) : HeapBij :=
  restrict_shared bij (PartialMap.difference (hb_bij bij) (PartialMap.map HBConstant s))
    fun _ _ he => ((lookup_difference_Some ..).mp he).1

@[rocq_alias dimsum.examples.rec_heap_bij.hb_delete_s_big_empty]
theorem hb_delete_s_big_empty (bij : HeapBij) : hb_delete_s_big ∅ bij = bij := by
  apply (heap_bij_eq ..).mpr
  constructor
  · change PartialMap.difference _ (PartialMap.map HBConstant (∅ : Blocks)) = _
    rw [map_empty]
    exact map_difference_empty _
  · rfl

@[rocq_alias dimsum.examples.rec_heap_bij.hb_delete_s_big_insert]
theorem hb_delete_s_big_insert (bij : HeapBij) (p₂ : Prov) (h : Block) (s : Blocks) :
    hb_delete_s_big (<[p₂ := h]>s) bij = hb_delete_s p₂ (hb_delete_s_big s bij) := by
  apply (heap_bij_eq ..).mpr
  constructor
  · change PartialMap.difference _ (PartialMap.map HBConstant (<[p₂ := h]>s)) = _
    rw [map_insert]
    exact (delete_difference (hb_bij bij) (PartialMap.map HBConstant s) p₂ (HBConstant h)).symm
  · rfl

@[rocq_alias dimsum.examples.rec_heap_bij.hb_delete_i]
def hb_delete_i (p : Prov) (bij : HeapBij) : HeapBij where
  hb_bij := hb_bij bij
  hb_priv_i := delete (hb_priv_i bij) p
  hb_disj ps pi he := get?_delete_none_iff.mpr (.inr (hb_disj bij ps pi he))
  hb_iff := hb_iff bij
  hb_shared_prov := hb_shared_prov bij

@[rocq_alias dimsum.examples.rec_heap_bij.hb_provs_i_delete_i]
theorem hb_provs_i_delete_i (p : Prov) (bij : HeapBij) (hn : p ∉ hb_shared_i bij) :
    hb_provs_i (hb_delete_i p bij) = hb_provs_i bij \ {p} := by
  apply LawfulSet.ext
  intro i
  rw [elem_of_hb_shared_i] at hn
  simp only [mem_diff,mem_singleton,elem_of_hb_provs_i,hb_delete_i,get?_delete_some_iff]
  grind

@[rocq_alias dimsum.examples.rec_heap_bij.hb_shared_delete_i]
theorem hb_shared_delete_i (p : Prov) (bij : HeapBij) :
    hb_shared (hb_delete_i p bij) = hb_shared bij := by
  apply equiv_iff_eq.mp
  intro q
  apply Option.ext
  intro h
  rw [hb_shared_lookup_Some,hb_shared_lookup_Some]
  rfl

@[rocq_alias dimsum.examples.rec_heap_bij.hb_shared_s_delete_i]
theorem hb_shared_s_delete_i (p : Prov) (bij : HeapBij) :
    hb_shared_s (hb_delete_i p bij) = hb_shared_s bij := by
  apply LawfulSet.ext
  intro q
  rw [elem_of_hb_shared_s,elem_of_hb_shared_s]
  rfl

@[rocq_alias dimsum.examples.rec_heap_bij.hb_priv_s_delete_i]
theorem hb_priv_s_delete_i (p : Prov) (bij : HeapBij) :
    hb_priv_s (hb_delete_i p bij) = hb_priv_s bij := by
  apply equiv_iff_eq.mp
  intro q
  apply Option.ext
  intro h
  rw [hb_priv_s_lookup_Some,hb_priv_s_lookup_Some]
  rfl

@[rocq_alias dimsum.examples.rec_heap_bij.hb_delete_i_big]
def hb_delete_i_big (s : Blocks) (bij : HeapBij) : HeapBij where
  hb_bij := hb_bij bij
  hb_priv_i := PartialMap.difference (hb_priv_i bij) s
  hb_disj ps pi he := (lookup_difference_None ..).mpr (.inl (hb_disj bij ps pi he))
  hb_iff := hb_iff bij
  hb_shared_prov := hb_shared_prov bij

@[rocq_alias dimsum.examples.rec_heap_bij.hb_delete_i_big_empty]
theorem hb_delete_i_big_empty (bij : HeapBij) : hb_delete_i_big ∅ bij = bij :=
  (heap_bij_eq ..).mpr ⟨rfl,map_difference_empty _⟩

@[rocq_alias dimsum.examples.rec_heap_bij.hb_delete_i_big_insert]
theorem hb_delete_i_big_insert (bij : HeapBij) (p₂ : Prov) (h : Block) (s : Blocks) :
    hb_delete_i_big (<[p₂ := h]>s) bij = hb_delete_i p₂ (hb_delete_i_big s bij) :=
  (heap_bij_eq ..).mpr ⟨rfl,(delete_difference (hb_priv_i bij) s p₂ h).symm⟩

@[rocq_alias dimsum.examples.rec_heap_bij.hb_priv_s_share]
theorem hb_priv_s_share (pi ps : Prov) (bij : HeapBij) h hk :
    hb_priv_s (hb_share pi ps bij h hk) = delete (hb_priv_s bij) ps := by
  apply equiv_iff_eq.mp
  intro k
  apply Option.ext
  intro v
  simp [hb_priv_s_lookup_Some,hb_share,get?_insert_some_iff,get?_delete_some_iff]

@[rocq_alias dimsum.examples.rec_heap_bij.hb_priv_s_update_const_s]
theorem hb_priv_s_update_const_s (bij : HeapBij) (ps : Prov) (h : Block) :
    hb_priv_s (hb_update_const_s ps h bij) = <[ps := h]>(hb_priv_s bij) := by
  apply equiv_iff_eq.mp
  intro k
  apply Option.ext
  intro v
  simp [hb_priv_s_lookup_Some,hb_update_const_s,restrict_shared,get?_insert_some_iff]

@[rocq_alias dimsum.examples.rec_heap_bij.hb_provs_i_share]
theorem hb_provs_i_share (p₁ p₂ : Prov) (bij : HeapBij) h hk :
    hb_provs_i (hb_share p₁ p₂ bij h hk) ⊆ {p₁} ∪ hb_provs_i bij := by
  intro i
  simp only [mem_union,mem_singleton,elem_of_hb_provs_i,hb_share,get?_insert_some_iff,
    HeapBijElem.HBShared.injEq]
  grind

@[rocq_alias dimsum.examples.rec_heap_bij.hb_provs_i_update_const_s]
theorem hb_provs_i_update_const_s (p : Prov) (h : Block) (bij : HeapBij) :
    hb_provs_i (hb_update_const_s p h bij) ⊆ hb_provs_i bij := by
  intro i
  simp only [elem_of_hb_provs_i,hb_update_const_s,restrict_shared,get?_insert_some_iff]
  grind

@[rocq_alias dimsum.examples.rec_heap_bij.hb_provs_i_update_const_i]
theorem hb_provs_i_update_const_i (p : Prov) (h : Block) (bij : HeapBij) hn :
    hb_provs_i (hb_update_const_i p h bij hn) ⊆ {p} ∪ hb_provs_i bij := by
  intro i
  simp only [mem_union,mem_singleton,elem_of_hb_provs_i,hb_update_const_i,get?_insert_some_iff]
  grind

@[rocq_alias dimsum.examples.rec_heap_bij.hb_shared_share]
theorem hb_shared_share (pi ps : Prov) (bij : HeapBij) h hk :
    hb_shared (hb_share pi ps bij h hk) = <[ps := pi]>(hb_shared bij) := by
  apply equiv_iff_eq.mp
  intro k
  apply Option.ext
  intro v
  simp [hb_shared_lookup_Some,hb_share,get?_insert_some_iff]

@[rocq_alias dimsum.examples.rec_heap_bij.hb_shared_update_const_s]
theorem hb_shared_update_const_s (p₂ : Prov) (h : Block) (bij : HeapBij)
    (hn : ∀ p₁, hb_bij bij !! p₂ ≠ some (HBShared p₁)) :
    hb_shared (hb_update_const_s p₂ h bij) = hb_shared bij := by
  apply equiv_iff_eq.mp
  intro k
  apply Option.ext
  intro v
  simp [hb_shared_lookup_Some,hb_update_const_s,restrict_shared,get?_insert_some_iff]
  grind

@[rocq_alias dimsum.examples.rec_heap_bij.hb_shared_update_const_i]
theorem hb_shared_update_const_i (p : Prov) (h : Block) (bij : HeapBij) hn :
    hb_shared (hb_update_const_i p h bij hn) = hb_shared bij := rfl

local bi (UPred heap_bijUR)

/-! ## Authorities, fragments and static agreement (594–627) -/

@[rocq_alias dimsum.examples.rec_heap_bij.heap_bij_auth_bij]
def heap_bij_auth_bij (m : GMap Prov HeapBijElem) : UPred heap_bijUR :=
  UPred.ownM (heap_bijUR_s_inj (HeapView.Auth (.own 1) (PartialMap.map toAgree m)))

@[rocq_alias dimsum.examples.rec_heap_bij.heap_bij_auth_priv_i]
def heap_bij_auth_priv_i (m : Blocks) : UPred heap_bijUR :=
  UPred.ownM (heap_bijUR_i_inj (HeapView.Auth (.own 1) (PartialMap.map (toAgree ∘ HBIConstant) m)))

@[rocq_alias dimsum.examples.rec_heap_bij.heap_bij_auth]
def heap_bij_auth (bij : HeapBij) : UPred heap_bijUR :=
  iprop(heap_bij_auth_bij (hb_bij bij) ∗ heap_bij_auth_priv_i (hb_priv_i bij))

@[rocq_alias dimsum.examples.rec_heap_bij.heap_bij_shared]
def heap_bij_shared (p₁ p₂ : Prov) : UPred heap_bijUR :=
  UPred.ownM (heap_bijUR_s_inj (HeapView.Frag p₂ .discard (toAgree (HBShared p₁))))

@[rocq_alias dimsum.examples.rec_heap_bij.heap_bij_const_s]
def heap_bij_const_s (p : Prov) (h : Block) : UPred heap_bijUR :=
  UPred.ownM (heap_bijUR_s_inj (HeapView.Frag p (.own 1) (toAgree (HBConstant h))))

@[rocq_alias dimsum.examples.rec_heap_bij.heap_bij_const_i]
def heap_bij_const_i (p : Prov) (h : Block) : UPred heap_bijUR :=
  UPred.ownM (heap_bijUR_i_inj (HeapView.Frag p (.own 1) (toAgree (HBIConstant h))))

@[rocq_alias dimsum.examples.rec_heap_bij.heap_bij_statics]
def heap_bij_statics (provs : PS) : UPred heap_bijUR :=
  UPred.ownM (heap_bijUR_statics_inj (toAgree provs))

instance (p₁ p₂ : Prov) : Persistent (heap_bij_shared p₁ p₂) := by
  unfold heap_bij_shared heap_bijUR_s_inj
  infer_instance

instance (s : PS) : Persistent (heap_bij_statics s) := by
  unfold heap_bij_statics heap_bijUR_statics_inj
  infer_instance

@[rocq_alias dimsum.examples.rec_heap_bij.heap_bij_statics_eq]
theorem heap_bij_statics_eq (h₁ h₂ : PS) :
    ⊢ heap_bij_statics h₁ -∗ heap_bij_statics h₂ -∗ ⌜h₁ = h₂⌝ := by
  unfold heap_bij_statics
  refine wand_intro (wand_intro ((sep_mono emp_sep.mp .rfl).trans
    ((UPred.ownM_op _ _).mpr.trans ((UPred.ownM_valid _).trans
      (internalCmraValid_discrete.mp.trans (pure_mono ?_))))))
  exact fun h => toAgree_op_valid_iff_eq.mp h.1

/-! ## Allocation and lookup (629–759) -/

@[rocq_alias dimsum.examples.rec_heap_bij.heap_bij_alloc_shared1]
theorem heap_bij_alloc_shared1 (m : GMap Prov HeapBijElem) (p₁ p₂ : Prov)
    (hp : p₂ ∉ (FiniteMap.dom_set m : PS)) :
    ⊢ heap_bij_auth_bij m ==∗ heap_bij_auth_bij (<[p₂ := HBShared p₁]>m) ∗ heap_bij_shared p₁ p₂ := by
  simp [mem_dom_set] at hp
  unfold heap_bij_auth_bij heap_bij_shared heap_bijUR_s_inj
  rw [map_insert]
  refine wand_intro (emp_sep.mp.trans (Entails.trans ?_ (bupd_mono (UPred.ownM_op _ _).mp)))
  refine UPred.bupd_ownM_update (Update.prod _ .id (Update.prod _ ?_ ?_))
  · exact HeapView.update_one_alloc (by rw [get?_map,hp]; rfl) DFrac.valid_discard Agree.toAgree_valid
  · change (unit : PrivView) ~~> unit • unit
    rw [unit_left_id]

@[rocq_alias dimsum.examples.rec_heap_bij.heap_bij_alloc_shared]
theorem heap_bij_alloc_shared (bij : HeapBij) (p₁ p₂ : Prov) hf hk
    (hp : p₂ ∉ (FiniteMap.dom_set (hb_bij bij) : PS)) :
    ⊢ heap_bij_auth bij ==∗ heap_bij_auth (hb_share p₁ p₂ bij hf hk) ∗ heap_bij_shared p₁ p₂ := by
  simp only [heap_bij_auth,hb_share]
  iintro ⟨ha,hb⟩
  imod heap_bij_alloc_shared1 _ p₁ p₂ hp $$ ha with ⟨ha,hs⟩
  imodintro
  iframe

private theorem dom_insert_disj {V} {m : GMap Prov V} {p : Prov} {v : V} {s : PS}
    (hd : (FiniteMap.dom_set (<[p := v]>m) : PS) ## s) :
    p ∉ s ∧ (FiniteMap.dom_set m : PS) ## s := by
  rw [dom_insert_L] at hd
  exact ⟨fun h => hd _ ⟨mem_union.mpr (.inl (mem_singleton.mpr rfl)),h⟩,
    fun _ h => hd _ ⟨mem_union.mpr (.inr h.1),h.2⟩⟩

private theorem dom_map_union_fresh {V} (f : V → HeapBijElem) {m : GMap Prov HeapBijElem}
    {p : Prov} {s : GMap Prov V} (hs : s !! p = none) (hm : p ∉ (FiniteMap.dom_set m : PS)) :
    p ∉ (FiniteMap.dom_set (PartialMap.map f s ∪ₘ m) : PS) := by
  simp [mem_dom_set] at hm
  rw [mem_dom_set,lookup_union,get?_map,hs,hm]
  exact Bool.false_ne_true

@[rocq_alias dimsum.examples.rec_heap_bij.heap_bij_alloc_shared_big]
theorem heap_bij_alloc_shared_big (s : Rel) (bij : HeapBij) hf ha hk
    (hd : (FiniteMap.dom_set s : PS) ## FiniteMap.dom_set (hb_bij bij)) :
    ⊢ heap_bij_auth bij ==∗ heap_bij_auth (hb_share_big s bij hf ha hk) ∗
      [∗map] p₂ ↦ p₁ ∈ s, heap_bij_shared p₁ p₂ := by
  simp only [heap_bij_auth,hb_share_big]
  iintro ⟨ha,$⟩
  generalize hb_bij bij = m at hd ⊢
  clear hf ha
  iinduction s using LawfulFiniteMap.induction_on generalizing %m %hd %hk ha with
  | hemp =>
    rw [map_empty,map_empty_union,bigSepM_empty.to_eq]
    imodintro
    iframe
  | hins p₂ p₁ s hp ih =>
    obtain ⟨hm,hd⟩ := dom_insert_disj hd
    have hk' : ∀ i j, s !! j = some i → same_prov_kind i j := by
      intro i j he
      apply hk
      rw [get?_insert_ne (show p₂ ≠ j from fun eq => by subst j; rw [hp] at he; contradiction)]
      exact he
    rw [(bigSepM_insert hp).to_eq]
    imod ih $$ %m %hd %hk' ha with ⟨ha,$⟩
    rw [map_insert,← insert_union_l]
    iapply heap_bij_alloc_shared1 _ p₁ p₂ (dom_map_union_fresh HBShared hp hm) $$ ha

private theorem shared_view_lookup (m : GMap Prov HeapBijElem) (p : Prov) (e : HeapBijElem)
    (dq : DFrac) :
    ⊢ heap_bij_auth_bij m -∗ UPred.ownM (heap_bijUR_s_inj (HeapView.Frag p dq (toAgree e))) -∗
      ⌜m !! p = some e⌝ := by
  unfold heap_bij_auth_bij
  refine wand_intro (wand_intro ((sep_mono emp_sep.mp .rfl).trans
    ((UPred.ownM_op _ _).mpr.trans ((UPred.ownM_valid _).trans
      (internalCmraValid_discrete.mp.trans (pure_mono ?_))))))
  intro hv
  obtain ⟨w,_,_,hw,_,hi⟩ := HeapView.auth_op_frag_valid_total_discrete_iff hv.2.1
  rw [get?_map,Option.map_eq_some_iff] at hw
  obtain ⟨v,hv,rfl⟩ := hw
  exact (Agree.toAgree_included.mp hi).symm ▸ hv

@[rocq_alias dimsum.examples.rec_heap_bij.heap_bij_shared_lookup]
theorem heap_bij_shared_lookup (p₁ p₂ : Prov) (bij : HeapBij) :
    ⊢ heap_bij_auth bij -∗ heap_bij_shared p₁ p₂ -∗ ⌜hb_bij bij !! p₂ = some (HBShared p₁)⌝ := by
  unfold heap_bij_auth heap_bij_shared
  iintro ⟨ha,-⟩ hs
  iapply shared_view_lookup _ _ _ _ $$ ha hs

@[rocq_alias dimsum.examples.rec_heap_bij.heap_bij_shared_lookup_big]
theorem heap_bij_shared_lookup_big (m : Rel) (bij : HeapBij) :
    ⊢ heap_bij_auth bij -∗ ([∗map] p₂ ↦ p₁ ∈ m, heap_bij_shared p₁ p₂) -∗ ⌜m ⊆ hb_shared bij⌝ := by
  iintro ha hs
  iinduction m using LawfulFiniteMap.induction_on generalizing ha hs with
  | hemp =>
    ipureintro
    exact map_empty_subseteq _
  | hins p₂ p₁ s hp ih =>
    icases (bigSepM_insert hp).mp $$ hs with ⟨hp,hs⟩
    ihave %hs := ih $$ ha hs
    ihave %he := heap_bij_shared_lookup p₁ p₂ bij $$ ha hp
    ipureintro
    exact insert_subseteq_l _ _ _ _ ((hb_shared_lookup_Some ..).mpr he) hs

private theorem alloc_const_s_raw (m : GMap Prov HeapBijElem) (p : Prov) (h : Block)
    (hp : p ∉ (FiniteMap.dom_set m : PS)) :
    heap_bij_auth_bij m ⊢ |==> (heap_bij_auth_bij (<[p := HBConstant h]>m) ∗ heap_bij_const_s p h) := by
  simp [mem_dom_set] at hp
  unfold heap_bij_auth_bij heap_bij_const_s heap_bijUR_s_inj
  rw [map_insert]
  refine Entails.trans ?_ (bupd_mono (UPred.ownM_op _ _).mp)
  refine UPred.bupd_ownM_update (Update.prod _ .id (Update.prod _ ?_ ?_))
  · exact HeapView.update_one_alloc (by rw [get?_map,hp]; rfl) DFrac.valid_own_one Agree.toAgree_valid
  · change (unit : PrivView) ~~> unit • unit
    rw [unit_left_id]

@[rocq_alias dimsum.examples.rec_heap_bij.heap_bij_alloc_const_s]
theorem heap_bij_alloc_const_s (bij : HeapBij) (p : Prov) (h : Block)
    (hp : p ∉ (FiniteMap.dom_set (hb_bij bij) : PS)) :
    ⊢ heap_bij_auth bij ==∗ heap_bij_auth (hb_update_const_s p h bij) ∗ heap_bij_const_s p h := by
  simp only [heap_bij_auth,hb_update_const_s,restrict_shared]
  iintro ⟨ha,hb⟩
  imod alloc_const_s_raw _ p h hp $$ ha with ⟨ha,hc⟩
  imodintro
  iframe

@[rocq_alias dimsum.examples.rec_heap_bij.heap_bij_alloc_const_s_big]
theorem heap_bij_alloc_const_s_big (s : Blocks) (bij : HeapBij)
    (hd : (FiniteMap.dom_set s : PS) ## FiniteMap.dom_set (hb_bij bij)) :
    ⊢ heap_bij_auth bij ==∗ heap_bij_auth (hb_update_const_s_big s bij) ∗
      [∗map] p ↦ h ∈ s, heap_bij_const_s p h := by
  iintro ha
  iinduction s using LawfulFiniteMap.induction_on generalizing %bij %hd ha with
  | hemp =>
    rw [hb_update_const_s_big_empty]
    imodintro
    iframe
    iapply bigSepM_empty.mpr
    itrivial
  | hins p h s hp ih =>
    obtain ⟨hm,hd⟩ := dom_insert_disj hd
    rw [hb_update_const_s_big_insert]
    imod ih $$ %bij %hd ha with ⟨ha,hs⟩
    imod heap_bij_alloc_const_s (hb_update_const_s_big s bij) p h
      (dom_map_union_fresh HBConstant hp hm) $$ ha with ⟨ha,hp⟩
    imodintro
    iframe ha
    iapply (bigSepM_insert hp).mpr
    iframe

@[rocq_alias dimsum.examples.rec_heap_bij.heap_bij_alloc_const_i_disj]
theorem heap_bij_alloc_const_i_disj (p : Prov) (bij : HeapBij)
    (hn : p ∉ hb_provs_i bij) : p ∉ hb_shared_i bij := fun h => hn (mem_union.mpr (.inr h))

private theorem alloc_const_i_raw (m : Blocks) (p : Prov) (h : Block) (hp : m !! p = none) :
    heap_bij_auth_priv_i m ⊢ |==> (heap_bij_auth_priv_i (<[p := h]>m) ∗ heap_bij_const_i p h) := by
  unfold heap_bij_auth_priv_i heap_bij_const_i heap_bijUR_i_inj
  rw [map_insert]
  refine Entails.trans ?_ (bupd_mono (UPred.ownM_op _ _).mp)
  refine UPred.bupd_ownM_update (Update.prod _ .id (Update.prod _ ?_ ?_))
  · change (unit : SharedView) ~~> unit • unit
    rw [unit_left_id]
  · exact HeapView.update_one_alloc (by rw [get?_map,hp]; rfl) DFrac.valid_own_one Agree.toAgree_valid

@[rocq_alias dimsum.examples.rec_heap_bij.heap_bij_alloc_const_i]
theorem heap_bij_alloc_const_i (bij : HeapBij) (p : Prov) (h : Block) (hn : p ∉ hb_provs_i bij) :
    ⊢ heap_bij_auth bij ==∗ heap_bij_auth (hb_update_const_i p h bij
        (heap_bij_alloc_const_i_disj p bij hn)) ∗ heap_bij_const_i p h := by
  simp only [heap_bij_auth,hb_update_const_i]
  iintro ⟨ha,hb⟩
  imod alloc_const_i_raw _ p h (fresh_priv hn) $$ hb with ⟨hb,hc⟩
  imodintro
  iframe

@[rocq_alias dimsum.examples.rec_heap_bij.heap_bij_alloc_const_i_big]
theorem heap_bij_alloc_const_i_big (s : Blocks) (bij : HeapBij) hd
    (hd' : (FiniteMap.dom_set s : PS) ## hb_provs_i bij) :
    ⊢ heap_bij_auth bij ==∗ heap_bij_auth (hb_update_const_i_big s bij hd) ∗
      [∗map] p ↦ h ∈ s, heap_bij_const_i p h := by
  rw [hb_update_const_i_big_alt_eq]
  clear hd
  iintro ha
  iinduction s using LawfulFiniteMap.induction_on generalizing %bij %hd' ha with
  | hemp =>
    rw [hb_update_const_i_big_alt_empty]
    imodintro
    iframe
    iapply bigSepM_empty.mpr
    itrivial
  | hins p h s hp ih =>
    obtain ⟨hm,hd⟩ := dom_insert_disj hd'
    have hs : (FiniteMap.dom_set s : PS) ## hb_shared_i bij :=
      disjoint_mono _ _ _ _ hd (fun _ h => h) (fun _ h => mem_union.mpr (.inr h))
    have hn : p ∉ hb_provs_i (hb_update_const_i_big_alt s bij) := by
      rw [← hb_update_const_i_big_alt_eq s bij hs,hb_provs_i_hb_update_const_i_big,mem_union,
        mem_dom_set,hp]
      exact fun h => h.elim Bool.false_ne_true hm
    rw [hb_update_const_i_big_alt_insert bij p h s (heap_bij_alloc_const_i_disj p _ hn) hs]
    imod ih $$ %bij %hd ha with ⟨ha,hs⟩
    imod heap_bij_alloc_const_i _ p h hn $$ ha with ⟨ha,hp⟩
    imodintro
    iframe ha
    iapply (bigSepM_insert hp).mpr
    iframe

/-! ## Removal, observation and replacement (761–855) -/

private theorem free_const_s_raw (m : GMap Prov HeapBijElem) (p : Prov) (h : Block) :
    heap_bij_auth_bij m ∗ heap_bij_const_s p h ⊢ |==> heap_bij_auth_bij (delete m p) := by
  unfold heap_bij_auth_bij heap_bij_const_s heap_bijUR_s_inj
  rw [map_delete]
  refine (UPred.ownM_op _ _).mpr.trans (UPred.bupd_ownM_update
    (Update.prod _ .id (Update.prod _ HeapView.update_one_delete ?_)))
  change (unit : PrivView) • unit ~~> unit
  rw [unit_left_id]

@[rocq_alias dimsum.examples.rec_heap_bij.heap_bij_free_const_s]
theorem heap_bij_free_const_s (bij : HeapBij) (p : Prov) (h : Block) :
    ⊢ heap_bij_auth bij ∗ heap_bij_const_s p h ==∗ heap_bij_auth (hb_delete_s p bij) := by
  simp only [heap_bij_auth,hb_delete_s,restrict_shared]
  iintro ⟨⟨ha,hb⟩,hc⟩
  imod free_const_s_raw _ p h $$ [$ha $hc] with hm
  imodintro
  iframe

@[rocq_alias dimsum.examples.rec_heap_bij.heap_bij_free_const_s_big]
theorem heap_bij_free_const_s_big (s : Blocks) (bij : HeapBij) :
    ⊢ heap_bij_auth bij -∗ ([∗map] p ↦ h ∈ s, heap_bij_const_s p h) ==∗ heap_bij_auth (hb_delete_s_big s bij) := by
  iintro ha hm
  iinduction s using LawfulFiniteMap.induction_on generalizing %bij ha hm with
  | hemp =>
    rw [hb_delete_s_big_empty]
    iclear hm
    imodintro
    iexact ha
  | hins p h s hp ih =>
    rw [hb_delete_s_big_insert]
    icases (bigSepM_insert hp).mp $$ hm with ⟨hp,hm⟩
    imod ih $$ %bij ha hm with ha
    iapply heap_bij_free_const_s _ p h $$ [$ha $hp]

private theorem free_const_i_raw (m : Blocks) (p : Prov) (h : Block) :
    heap_bij_auth_priv_i m ∗ heap_bij_const_i p h ⊢ |==> heap_bij_auth_priv_i (delete m p) := by
  unfold heap_bij_auth_priv_i heap_bij_const_i heap_bijUR_i_inj
  rw [map_delete]
  refine (UPred.ownM_op _ _).mpr.trans (UPred.bupd_ownM_update
    (Update.prod _ .id (Update.prod _ ?_ HeapView.update_one_delete)))
  change (unit : SharedView) • unit ~~> unit
  rw [unit_left_id]

@[rocq_alias dimsum.examples.rec_heap_bij.heap_bij_free_const_i]
theorem heap_bij_free_const_i (bij : HeapBij) (p : Prov) (h : Block) :
    ⊢ heap_bij_auth bij ∗ heap_bij_const_i p h ==∗ heap_bij_auth (hb_delete_i p bij) := by
  simp only [heap_bij_auth,hb_delete_i]
  iintro ⟨⟨ha,hb⟩,hc⟩
  imod free_const_i_raw _ p h $$ [$hb $hc] with hm
  imodintro
  iframe

@[rocq_alias dimsum.examples.rec_heap_bij.heap_bij_free_const_i_big]
theorem heap_bij_free_const_i_big (s : Blocks) (bij : HeapBij) :
    ⊢ heap_bij_auth bij -∗ ([∗map] p ↦ h ∈ s, heap_bij_const_i p h) ==∗ heap_bij_auth (hb_delete_i_big s bij) := by
  iintro ha hm
  iinduction s using LawfulFiniteMap.induction_on generalizing %bij ha hm with
  | hemp =>
    rw [hb_delete_i_big_empty]
    iclear hm
    imodintro
    iexact ha
  | hins p h s hp ih =>
    rw [hb_delete_i_big_insert]
    icases (bigSepM_insert hp).mp $$ hm with ⟨hp,hm⟩
    imod ih $$ %bij ha hm with ha
    iapply heap_bij_free_const_i _ p h $$ [$ha $hp]

@[rocq_alias dimsum.examples.rec_heap_bij.heap_bij_const_s_lookup]
theorem heap_bij_const_s_lookup (p : Prov) (f : Block) (bij : HeapBij) :
    ⊢ heap_bij_auth bij -∗ heap_bij_const_s p f -∗ ⌜hb_bij bij !! p = some (HBConstant f)⌝ := by
  unfold heap_bij_auth heap_bij_const_s
  iintro ⟨ha,-⟩ hs
  iapply shared_view_lookup _ _ _ _ $$ ha hs

@[rocq_alias dimsum.examples.rec_heap_bij.heap_bij_const_s_lookup_big]
theorem heap_bij_const_s_lookup_big (m : Blocks) (bij : HeapBij) :
    ⊢ heap_bij_auth bij -∗ ([∗map] p ↦ h ∈ m, heap_bij_const_s p h) -∗ ⌜m ⊆ hb_priv_s bij⌝ := by
  iintro ha hs
  iinduction m using LawfulFiniteMap.induction_on generalizing ha hs with
  | hemp =>
    ipureintro
    exact map_empty_subseteq _
  | hins p h s hp ih =>
    icases (bigSepM_insert hp).mp $$ hs with ⟨hp,hs⟩
    ihave %hs := ih $$ ha hs
    ihave %he := heap_bij_const_s_lookup p h bij $$ ha hp
    ipureintro
    exact insert_subseteq_l _ _ _ _ ((hb_priv_s_lookup_Some ..).mpr he) hs

private theorem private_view_lookup (m : Blocks) (p : Prov) (f : Block) :
    ⊢ heap_bij_auth_priv_i m -∗ heap_bij_const_i p f -∗ ⌜m !! p = some f⌝ := by
  unfold heap_bij_auth_priv_i heap_bij_const_i
  refine wand_intro (wand_intro ((sep_mono emp_sep.mp .rfl).trans
    ((UPred.ownM_op _ _).mpr.trans ((UPred.ownM_valid _).trans
      (internalCmraValid_discrete.mp.trans (pure_mono ?_))))))
  intro hv
  obtain ⟨w,_,_,hw,_,hi⟩ := HeapView.auth_op_frag_valid_total_discrete_iff hv.2.2
  rw [get?_map,Option.map_eq_some_iff] at hw
  obtain ⟨v,hv,rfl⟩ := hw
  have he : HBIConstant f = HBIConstant v := Agree.toAgree_included.mp hi
  cases he
  exact hv

@[rocq_alias dimsum.examples.rec_heap_bij.heap_bij_const_i_lookup]
theorem heap_bij_const_i_lookup (p : Prov) (f : Block) (bij : HeapBij) :
    ⊢ heap_bij_auth bij -∗ heap_bij_const_i p f -∗ ⌜hb_priv_i bij !! p = some f⌝ := by
  unfold heap_bij_auth
  iintro ⟨-,ha⟩ hs
  iapply private_view_lookup _ _ _ $$ ha hs

private theorem update_const_s_raw (m : GMap Prov HeapBijElem) (p : Prov) (f h : Block) :
    heap_bij_auth_bij m ∗ heap_bij_const_s p f ⊢ |==>
      (heap_bij_auth_bij (<[p := HBConstant h]>m) ∗ heap_bij_const_s p h) := by
  unfold heap_bij_auth_bij heap_bij_const_s heap_bijUR_s_inj
  rw [map_insert]
  refine (UPred.ownM_op _ _).mpr.trans (Entails.trans ?_ (bupd_mono (UPred.ownM_op _ _).mp))
  exact UPred.bupd_ownM_update (Update.prod _ .id (Update.prod _ (HeapView.update_replace Agree.toAgree_valid) .id))

@[rocq_alias dimsum.examples.rec_heap_bij.heap_bij_update_const_s]
theorem heap_bij_update_const_s (bij : HeapBij) (p : Prov) (f h : Block) :
    ⊢ heap_bij_auth bij ∗ heap_bij_const_s p f ==∗
      heap_bij_auth (hb_update_const_s p h bij) ∗ heap_bij_const_s p h := by
  simp only [heap_bij_auth,hb_update_const_s,restrict_shared]
  iintro ⟨⟨ha,hb⟩,hc⟩
  imod update_const_s_raw _ p f h $$ [$ha $hc] with ⟨ha,hc⟩
  imodintro
  iframe

/-! ## Updating an entire bijection (857–941) -/

-- Freeing every unprotected constant leaves the old shared entries and exactly ho.
private def retain_blocks (bij : HeapBij) (ho : Blocks) :=
  hb_delete_s_big (PartialMap.difference (hb_priv_s bij) ho) bij

private theorem retained_lookup (bij : HeapBij) (ho : Blocks) (hh : ho ⊆ hb_priv_s bij)
    (p : Prov) (e : HeapBijElem) :
    hb_bij (retain_blocks bij ho) !! p = some e ↔
    match e with
    | HBShared i => hb_bij bij !! p = some (HBShared i)
    | HBConstant v => ho !! p = some v := by
  simp only [retain_blocks,hb_delete_s_big,restrict_shared,lookup_difference_Some,get?_map,
    Option.map_eq_none_iff,lookup_difference_None,Option.isSome_iff_exists]
  cases e with
  | HBShared i =>
    refine ⟨And.left,fun h => ⟨h,.inl ((hb_priv_s_lookup_None ..).mpr ?_)⟩⟩
    intro v hv
    rw [h] at hv
    cases hv
  | HBConstant v =>
    constructor
    · rintro ⟨h,hn | ⟨v',hv'⟩⟩
      · rw [(hb_priv_s_lookup_Some ..).mpr h] at hn
        cases hn
      · have he := (hb_priv_s_lookup_Some ..).mp (hh p v' hv')
        rw [h] at he
        cases he
        exact hv'
    · exact fun h => ⟨(hb_priv_s_lookup_Some ..).mp (hh p v h),.inr ⟨v,h⟩⟩

private theorem dom_witness {V} {m : GMap Prov V} {p : Prov} (h : p ∈ (FiniteMap.dom_set m : PS)) :
    ∃ x, m !! p = some x := Option.isSome_iff_exists.mp (mem_dom_set.mp h)

private theorem restore_blocks (bij : HeapBij) (ho : Blocks) :
    hb_update_const_s_big (PartialMap.difference (hb_priv_s bij) ho) (retain_blocks bij ho) = bij := by
  apply (heap_bij_eq ..).mpr
  refine ⟨equiv_iff_eq.mp fun p => ?_,rfl⟩
  simp only [retain_blocks,hb_update_const_s_big,hb_delete_s_big,restrict_shared,lookup_union,
    get?_map]
  erw [get?_difference (m₁ := hb_bij bij),get?_map]
  cases he : PartialMap.difference (hb_priv_s bij) ho !! p with
  | none => rfl
  | some v =>
    rw [(hb_priv_s_lookup_Some ..).mp ((lookup_difference_Some ..).mp he).1]
    rfl

private theorem restore_disjoint (bij : HeapBij) (ho : Blocks) :
    (FiniteMap.dom_set (PartialMap.difference (hb_priv_s bij) ho) : PS) ##
      FiniteMap.dom_set (hb_bij (retain_blocks bij ho)) := by
  rintro p ⟨hp,hp'⟩
  obtain ⟨v,hv⟩ := dom_witness hp
  obtain ⟨e,he⟩ := dom_witness hp'
  have hn := ((lookup_difference_Some ..).mp he).2
  rw [get?_map,hv] at hn
  cases hn

@[rocq_alias dimsum.examples.rec_heap_bij.heap_bij_update_all]
theorem heap_bij_update_all (bij' bij : HeapBij) (ho hs : Blocks)
    (h₁ : ho ⊆ hb_priv_s bij) (h₂ : ho ⊆ hb_priv_s bij')
    (hsub : hb_shared bij ⊆ hb_shared bij') (hpi : PartialMap.difference (hb_priv_i bij) hs = hb_priv_i bij') :
    ⊢ heap_bij_auth bij -∗ ([∗map] ps ↦ pi ∈ hb_shared bij, heap_bij_shared pi ps) -∗
      ([∗map] p ↦ h ∈ PartialMap.difference (hb_priv_s bij) ho, heap_bij_const_s p h) -∗
      ([∗map] p ↦ h ∈ hs, heap_bij_const_i p h) ==∗
      heap_bij_auth bij' ∗ ([∗map] ps ↦ pi ∈ hb_shared bij', heap_bij_shared pi ps) ∗
      ([∗map] p ↦ h ∈ PartialMap.difference (hb_priv_s bij') ho, heap_bij_const_s p h) := by
  let kept := hb_delete_i_big hs (retain_blocks bij ho)
  let added := PartialMap.difference (hb_shared bij') (hb_shared bij)
  have lift_entry {ps pi} (h : hb_bij bij !! ps = some (HBShared pi)) :=
    (hb_shared_lookup_Some ..).mp (hsub ps pi ((hb_shared_lookup_Some ..).mpr h))
  have add_entry {ps pi} (h : added !! ps = some pi) :=
    (hb_shared_lookup_Some ..).mp ((lookup_difference_Some ..).mp h).1
  have hf : ∀ pi ps, added !! ps = some pi → pi ∉ hb_provs_i kept := by
    intro pi ps h
    have he := add_entry h
    rw [elem_of_hb_provs_i]
    rintro (⟨v,hv⟩ | ⟨ps',hv⟩)
    · change PartialMap.difference (hb_priv_i bij) hs !! pi = some v at hv
      rw [hpi,hb_disj _ _ _ he] at hv
      cases hv
    · have hv' := (retained_lookup bij ho h₁ ps' (HBShared pi)).mp hv
      have he' := lift_entry hv'
      simplify_bij
      exact (hb_shared_lookup_None ..).mp ((lookup_difference_Some ..).mp h).2 _ hv'
  have ha : ∀ pi ps ps', added !! ps = some pi → added !! ps' = some pi → ps = ps' := by
    intro pi ps ps' h h'
    have he := add_entry h
    have he' := add_entry h'
    simplify_bij
    rfl
  have hk : ∀ pi ps, added !! ps = some pi → same_prov_kind pi ps :=
    fun pi ps h => hb_shared_prov _ ps pi (add_entry h)
  have hd : (FiniteMap.dom_set added : PS) ## FiniteMap.dom_set (hb_bij kept) := by
    rintro p ⟨hp,hp'⟩
    obtain ⟨pi,hi⟩ := dom_witness hp
    obtain ⟨e,he⟩ := dom_witness hp'
    have he' := (retained_lookup bij ho h₁ p e).mp he
    cases e with
    | HBShared q =>
      exact (hb_shared_lookup_None ..).mp ((lookup_difference_Some ..).mp hi).2 q he'
    | HBConstant v =>
      have hc := (hb_priv_s_lookup_Some ..).mp (h₂ p v he')
      rw [add_entry hi] at hc
      cases hc
  have heq : hb_share_big added kept hf ha hk = retain_blocks bij' ho := by
    refine (heap_bij_eq ..).mpr ⟨equiv_iff_eq.mp fun p => ?_,hpi⟩
    apply Option.ext
    intro e
    change (PartialMap.map HBShared added ∪ₘ hb_bij (retain_blocks bij ho)) !! p = some e ↔ _
    rw [lookup_union_Some_raw,get?_map,retained_lookup bij ho h₁,retained_lookup bij' ho h₂]
    cases hi : added !! p with
    | none =>
      cases e with
      | HBConstant => simp
      | HBShared q =>
        simp only [Option.map_none,reduceCtorEq,true_and,false_or]
        refine ⟨lift_entry,fun h => ?_⟩
        rcases (lookup_difference_None ..).mp hi with hn | hn
        · rw [(hb_shared_lookup_Some ..).mpr h] at hn
          cases hn
        · obtain ⟨i,hi⟩ := Option.isSome_iff_exists.mp hn
          have ho' := (hb_shared_lookup_Some ..).mp hi
          have he := lift_entry ho'
          rw [h] at he
          cases he
          exact ho'
    | some i =>
      have he := add_entry hi
      cases e with
      | HBShared q => simp [he]
      | HBConstant v =>
        have hn : ho !! p ≠ some v := by
          intro hv
          have hc := (hb_priv_s_lookup_Some ..).mp (h₂ _ _ hv)
          rw [he] at hc
          cases hc
        simp [hn]
  iintro hauth hsh hc hs
  imod heap_bij_free_const_s_big _ _ $$ hauth hc with hauth
  imod heap_bij_free_const_i_big _ _ $$ hauth hs with hauth
  ihave hauth' : (heap_bij_auth kept) $$ [hauth]
  · ieval (unfold kept retain_blocks)
    iexact hauth
  imod heap_bij_alloc_shared_big added kept hf ha hk hd $$ hauth' with ⟨hauth,hnew⟩
  rw [heq]
  imod heap_bij_alloc_const_s_big _ _ (restore_disjoint bij' ho) $$ hauth with ⟨hauth,hc⟩
  rw [restore_blocks]
  imodintro
  iframe hauth hc
  have hu : hb_shared bij ∪ₘ added = hb_shared bij' := union_difference_cancel hsub
  rw [← hu]
  iapply (bigSepM_union (map_disjoint_difference_r' (hb_shared bij) (hb_shared bij'))).mpr
  iframe

/-! ## Locations, values and binary operators (945–988) -/

@[rocq_alias dimsum.examples.rec_heap_bij.loc_in_bij]
def loc_in_bij (li ls : Loc) : UPred heap_bijUR :=
  iprop(⌜same_prov_kind li.1 ls.1⌝ ∗ ⌜li.2 = ls.2⌝ ∗ heap_bij_shared li.1 ls.1)

@[rocq_alias dimsum.examples.rec_heap_bij.loc_in_bij_Persistent]
instance loc_in_bij_Persistent (li ls : Loc) : Persistent (loc_in_bij li ls) := by
  unfold loc_in_bij
  infer_instance

@[rocq_alias dimsum.examples.rec_heap_bij.loc_in_bij_same_prov_kind]
theorem loc_in_bij_same_prov_kind (li ls : Loc) :
    loc_in_bij li ls ⊢ ⌜same_prov_kind li.1 ls.1⌝ := by
  unfold loc_in_bij
  iintro ⟨hp,-⟩
  iexact hp

@[rocq_alias dimsum.examples.rec_heap_bij.val_in_bij]
def val_in_bij (vi vs : RecVal) : UPred heap_bijUR :=
  match vi,vs with
  | ValNum n,ValNum m => iprop(⌜n = m⌝)
  | ValBool a,ValBool b => iprop(⌜a = b⌝)
  | ValFn f,ValFn g => iprop(⌜f = g⌝)
  | ValLoc l _,ValLoc l' _ => loc_in_bij l l'
  | _,_ => iprop(False)

@[rocq_alias dimsum.examples.rec_heap_bij.val_in_bij_Persistent]
instance val_in_bij_Persistent (vi vs : RecVal) : Persistent (val_in_bij vi vs) := by
  cases vi <;> cases vs <;> simp only [val_in_bij] <;> infer_instance

private theorem bijScalar (vi vs : RecVal) (h : ∀ l t, vs ≠ ValLoc l t) :
    val_in_bij vi vs ⊢ ⌜vi = vs⌝ := by
  cases vs
  case ValLoc l t => exact (h l t rfl).elim
  all_goals
    cases vi <;> simp only [val_in_bij] <;> iintro %he <;> ipureintro <;> simp_all

@[rocq_alias dimsum.examples.rec_heap_bij.big_sepL2_ValNum_inv_r]
theorem big_sepL2_ValNum_inv_r (vl : List RecVal) (zl : List Int) :
    ⊢ ([∗list] _i ↦ v;z ∈ vl;zl.map ValNum, val_in_bij v z) -∗ ⌜vl = zl.map ValNum⌝ := by
  iintro hs
  iinduction vl generalizing %zl hs with
  | nil =>
    ihave %he := bigSepL2_nil_inv_left $$ hs
    ipureintro
    exact he.symm
  | cons v vl ih =>
    icases bigSepL2_cons_inv_left.mp $$ hs with ⟨%a,%as',%he,hv,hs⟩
    cases zl with
    | nil => cases he
    | cons z zl =>
      cases he
      ihave %hv := bijScalar _ _ (by intro a b e; cases e) $$ hv
      ihave %ht := ih $$ %zl hs
      ipureintro
      rw [hv,ht]
      rfl

@[rocq_alias dimsum.examples.rec_heap_bij.eval_binop_bij]
theorem eval_binop_bij (o : RecBinOp) (v₁ v₂ v₁' v₂' v : RecVal)
    (he : eval_binop o v₁ v₂ = some v) :
    ⊢ val_in_bij v₁' v₁ -∗ val_in_bij v₂' v₂ -∗
      ∃ v', ⌜eval_binop o v₁' v₂' = some v'⌝ ∗ val_in_bij v' v := by
  cases o <;> cases v₁ <;> cases v₂ <;> cases he
  all_goals
    iintro h₁ h₂
    ihave %h₂ := bijScalar _ _ (by intro a b e; cases e) $$ h₂
    subst v₂'
  all_goals
    try
      ihave %h₁ := bijScalar _ _ (by intro a b e; cases e) $$ h₁
      subst v₁'
      iexists _
      isplit
      · ipureintro
        rfl
      simp only [val_in_bij]
      ipureintro
      trivial
  cases v₁' <;> simp only [val_in_bij] <;> try (icases h₁ with %h; contradiction)
  unfold loc_in_bij
  icases h₁ with ⟨%hk,%he,hs⟩
  iexists _
  isplit
  · ipureintro
    rfl
  simp only [offset_loc]
  iframe
  ipureintro
  exact ⟨hk,congrArg (· + _) he⟩

/-! ## Relating shared parts of heaps (990–1123) -/

@[rocq_alias dimsum.examples.rec_heap_bij.heap_in_bij]
def heap_in_bij (bij : HeapBij) (h h' : HeapState) : UPred heap_bijUR :=
  iprop(∀ p₁ p₂ o, ⌜hb_bij bij !! p₂ = some (HBShared p₁)⌝ -∗
    ⌜(h.h_heap !! (p₁,o)).isSome ↔ (h'.h_heap !! (p₂,o)).isSome⌝ ∗
    ∀ v₁ v₂, ⌜h.h_heap !! (p₁,o) = some v₁⌝ -∗ ⌜h'.h_heap !! (p₂,o) = some v₂⌝ -∗ val_in_bij v₁ v₂)

@[rocq_alias dimsum.examples.rec_heap_bij.heap_in_bij_Persistent]
instance heap_in_bij_Persistent (bij : HeapBij) (h h' : HeapState) : Persistent (heap_in_bij bij h h') := by
  unfold heap_in_bij
  refine forall_persistent _ (h := ?_)
  intro p₁
  refine forall_persistent _ (h := ?_)
  intro p₂
  refine forall_persistent _ (h := ?_)
  intro o
  infer_instance

@[rocq_alias dimsum.examples.rec_heap_bij.heap_in_bij_mono_bij]
theorem heap_in_bij_mono_bij (bij bij' : HeapBij) (h h' : HeapState)
    (hs : ∀ p₁ p₂, hb_bij bij' !! p₂ = some (HBShared p₁) → hb_bij bij !! p₂ = some (HBShared p₁)) :
    ⊢ heap_in_bij bij h h' -∗ heap_in_bij bij' h h' := by
  unfold heap_in_bij
  iintro hh %p₁ %p₂ %o %he
  iapply hh $$ %p₁ %p₂ %o %(hs p₁ p₂ he)

@[rocq_alias dimsum.examples.rec_heap_bij.heap_in_bij_alive]
theorem heap_in_bij_alive (bij : HeapBij) (h₁ h₂ : HeapState) (l₁ l₂ : Loc)
    (ha : heap_alive h₂ l₂) (hh : hb_bij bij !! l₂.1 = some (HBShared l₁.1)) (he : l₁.2 = l₂.2) :
    ⊢ heap_in_bij bij h₁ h₂ -∗ ⌜heap_alive h₁ l₁⌝ := by
  rcases l₁ with ⟨p₁,o⟩
  rcases l₂ with ⟨p₂,o'⟩
  dsimp only at he
  subst o'
  unfold heap_in_bij
  iintro h
  ihave ⟨%he,-⟩ := h $$ %p₁ %p₂ %o %hh
  ipureintro
  exact he.mpr ha

@[rocq_alias dimsum.examples.rec_heap_bij.heap_in_bij_lookup]
theorem heap_in_bij_lookup (bij : HeapBij) (h₁ h₂ : HeapState) (l₁ l₂ : Loc) (v : RecVal)
    (ha : h₂.h_heap !! l₂ = some v) (hh : hb_bij bij !! l₂.1 = some (HBShared l₁.1)) (he : l₁.2 = l₂.2) :
    ⊢ heap_in_bij bij h₁ h₂ -∗ ∃ v', ⌜h₁.h_heap !! l₁ = some v'⌝ ∗ val_in_bij v' v := by
  rcases l₁ with ⟨p₁,o⟩
  rcases l₂ with ⟨p₂,o'⟩
  dsimp only at he
  subst o'
  unfold heap_in_bij
  iintro h
  ihave ⟨%he,hv⟩ := h $$ %p₁ %p₂ %o %hh
  obtain ⟨v',hv'⟩ := Option.isSome_iff_exists.mp (he.mpr (Option.isSome_of_eq_some ha))
  iexists v'
  isplit
  · ipureintro
    exact hv'
  iapply hv $$ %v' %v %hv' %ha

private theorem same_shared (bij : HeapBij) {pi ps qi qs : Prov}
    (hp : hb_bij bij !! ps = some (HBShared pi)) (hq : hb_bij bij !! qs = some (HBShared qi)) :
    pi = qi ↔ ps = qs := by
  constructor
  · rintro rfl
    simplify_bij
    rfl
  · rintro rfl
    rw [hp] at hq
    cases hq
    rfl

@[rocq_alias dimsum.examples.rec_heap_bij.heap_in_bij_update]
theorem heap_in_bij_update (bij : HeapBij) (h₁ h₂ : HeapState) (l₁ l₂ : Loc) (v₁ v₂ : RecVal)
    (hh : hb_bij bij !! l₂.1 = some (HBShared l₁.1)) (he : l₁.2 = l₂.2) :
    ⊢ heap_in_bij bij h₁ h₂ -∗ val_in_bij v₁ v₂ -∗
      heap_in_bij bij (heap_update h₁ l₁ v₁) (heap_update h₂ l₂ v₂) := by
  rcases l₁ with ⟨pi,i⟩
  rcases l₂ with ⟨ps,j⟩
  dsimp only at he hh
  subst j
  unfold heap_in_bij
  iintro h hv %p₁ %p₂ %o %hp
  ihave ⟨%he,hv'⟩ := h $$ %p₁ %p₂ %o %hp
  simp only [heap_update]
  isplit
  · ipureintro
    rw [lookup_alter_is_Some,lookup_alter_is_Some]
    exact he
  have heq : (pi,i) = (p₁,o) ↔ (ps,i) = (p₂,o) := by
    simp only [Prod.mk.injEq,same_shared bij hh hp]
  by_cases hl : (pi,i) = (p₁,o)
  · rw [hl,heq.mp hl,lookup_alter_eq,lookup_alter_eq]
    iintro %w₁ %w₂ %ha %hb
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp ha
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hb
    iexact hv
  · rw [lookup_alter_ne _ _ hl,lookup_alter_ne _ _ (mt heq.mpr hl)]
    iexact hv'

@[rocq_alias dimsum.examples.rec_heap_bij.heap_in_bij_update_r]
theorem heap_in_bij_update_r (bij : HeapBij) (h₁ h₂ : HeapState) (l₂ : Loc) (v₂ : RecVal)
    (hn : ∀ p, hb_bij bij !! l₂.1 = some (HBShared p) → False) :
    ⊢ heap_in_bij bij h₁ h₂ -∗ heap_in_bij bij h₁ (heap_update h₂ l₂ v₂) := by
  simp only [heap_in_bij,heap_update]
  iintro h %p₁ %p₂ %o %hp
  have hne : l₂ ≠ (p₂,o) := by
    rintro rfl
    exact hn _ hp
  rw [lookup_alter_ne _ _ hne]
  iapply h $$ %p₁ %p₂ %o %hp

@[rocq_alias dimsum.examples.rec_heap_bij.heap_in_bij_share]
theorem heap_in_bij_share (h : Block) (pi ps : Prov) (hi hs : HeapState) (bij : HeapBij) hf hk
    (hi' : ∀ o, hi.h_heap !! (pi,o) = h !! o) (hs' : ∀ o, hs.h_heap !! (ps,o) = h !! o) :
    ⊢ heap_in_bij bij hi hs -∗ ([∗map] _k ↦ v ∈ h, val_in_bij v v) -∗
      heap_in_bij (hb_share pi ps bij hf hk) hi hs := by
  simp only [heap_in_bij,hb_share]
  iintro hh hv %p₁ %p₂ %o %hp
  rcases get?_insert_some_iff.mp hp with ⟨rfl,he⟩ | ⟨_,he⟩
  · cases he
    rw [hi',hs']
    isplit
    · ipureintro
      exact Iff.rfl
    iintro %v₁ %v₂ %ha %hb
    rw [ha] at hb
    cases hb
    iapply bigSepM_lookup ha $$ hv
  · iapply hh $$ %p₁ %p₂ %o %he

@[rocq_alias dimsum.examples.rec_heap_bij.heap_in_bij_alloc]
theorem heap_in_bij_alloc (l₁ l₂ : Loc) (hi hs : HeapState) (n : Int) (bij : HeapBij) hf hk
    (hi' : heap_is_fresh hi l₁) (hs' : heap_is_fresh hs l₂) :
    ⊢ heap_in_bij bij hi hs -∗
      heap_in_bij (hb_share l₁.1 l₂.1 bij hf hk) (heap_alloc hi l₁ n) (heap_alloc hs l₂ n) := by
  simp only [heap_in_bij,hb_share]
  iintro hh %p₁ %p₂ %o %hp
  simp only [heap_alloc,heap_alloc_h]
  rcases get?_insert_some_iff.mp hp with ⟨he,he'⟩ | ⟨hne,he⟩
  · have he'' : l₁.1 = p₁ := by cases he'; rfl
    have absent (h : HeapState) (l : Loc) (hf : heap_is_fresh h l) : h.h_heap !! (l.1,o) = none := by
      apply Option.eq_none_iff_forall_not_mem.mpr
      exact fun v hv => hf.1 (lookup_heap_Some_elem_of_h_provs (l.1,o) h v hv)
    rw [← he,← he'',lookup_union_l _ _ _ (absent hi l₁ hi'),lookup_union_l _ _ _ (absent hs l₂ hs'),
      lookup_kmap_block,lookup_kmap_block,ite_eq_left rfl,ite_eq_left rfl]
    isplit
    · ipureintro
      exact Iff.rfl
    iintro %v₁ %v₂ %ha %hb
    obtain ⟨rfl,_⟩ := (zero_block_lookup_Some ..).mp ha
    obtain ⟨rfl,_⟩ := (zero_block_lookup_Some ..).mp hb
    simp only [val_in_bij]
    ipureintro
    trivial
  · have hne' : l₁.1 ≠ p₁ := by
      rintro rfl
      exact fresh_shared hf he
    rw [lookup_union_r _ _ _ (by rw [lookup_kmap_block,ite_eq_right hne']),
      lookup_union_r _ _ _ (by rw [lookup_kmap_block,ite_eq_right hne])]
    iapply hh $$ %p₁ %p₂ %o %he

@[rocq_alias dimsum.examples.rec_heap_bij.heap_in_bij_alloc_r]
theorem heap_in_bij_alloc_r (l₂ : Loc) (hi hs : HeapState) (n : Int) (bij : HeapBij)
    (hn : ∀ p, hb_bij bij !! l₂.1 = some (HBShared p) → False) :
    ⊢ heap_in_bij bij hi hs -∗ heap_in_bij bij hi (heap_alloc hs l₂ n) := by
  unfold heap_in_bij
  iintro h %p₁ %p₂ %o %hp
  have hne : l₂.1 ≠ p₂ := by
    rintro rfl
    exact hn _ hp
  simp only [heap_alloc,heap_alloc_h]
  rw [lookup_union_r _ _ _ (by rw [lookup_kmap_block,ite_eq_right hne])]
  iapply h $$ %p₁ %p₂ %o %hp

@[rocq_alias dimsum.examples.rec_heap_bij.heap_in_bij_free]
theorem heap_in_bij_free (hi hs : HeapState) (l₁ l₂ : Loc) (bij : HeapBij)
    (he : hb_bij bij !! l₂.1 = some (HBShared l₁.1)) :
    ⊢ heap_in_bij bij hi hs -∗ heap_in_bij bij (heap_free hi l₁) (heap_free hs l₂) := by
  simp only [heap_in_bij,heap_free]
  iintro h %p₁ %p₂ %o %hp
  rw [heap_filter_lookup _ (· ≠ l₁.1),heap_filter_lookup _ (· ≠ l₂.1)]
  by_cases hn : p₁ = l₁.1
  · simp only [hn,(same_shared bij hp he).mp hn,ne_eq,not_true_eq_false,ite_false]
    isplit
    · ipureintro
      trivial
    iintro %v₁ %v₂ %ha
    cases ha
  · rw [ite_eq_left hn,ite_eq_left (mt (same_shared bij hp he).mpr hn)]
    iapply h $$ %p₁ %p₂ %o %hp

@[rocq_alias dimsum.examples.rec_heap_bij.heap_in_bij_free_r]
theorem heap_in_bij_free_r (l₂ : Loc) (hi hs : HeapState) (bij : HeapBij)
    (hn : ∀ p, hb_bij bij !! l₂.1 = some (HBShared p) → False) :
    ⊢ heap_in_bij bij hi hs -∗ heap_in_bij bij hi (heap_free hs l₂) := by
  simp only [heap_in_bij,heap_free]
  iintro h %p₁ %p₂ %o %hp
  have hne : p₂ ≠ l₂.1 := by
    rintro rfl
    exact hn _ hp
  rw [heap_filter_lookup _ (· ≠ l₂.1),ite_eq_left hne]
  iapply h $$ %p₁ %p₂ %o %hp

/-! ## Full invariant and its operations (1125–1445) -/

@[rocq_alias dimsum.examples.rec_heap_bij.heap_bij_inv]
def heap_bij_inv (hi hs : HeapState) : UPred heap_bijUR :=
  iprop(∃ bij, ⌜(FiniteMap.dom_set (hb_bij bij) : PS) ⊆ hs.h_provs⌝ ∗
    ⌜hb_provs_i bij ⊆ hi.h_provs⌝ ∗ ⌜heap_preserved (hb_priv_s bij) hs⌝ ∗
    ⌜heap_preserved (hb_priv_i bij) hi⌝ ∗
    ([∗map] p₂ ↦ p₁ ∈ hb_shared bij, heap_bij_shared p₁ p₂) ∗ heap_bij_auth bij ∗
    heap_in_bij bij hi hs ∗ heap_bij_statics (h_static_provs hi) ∗ heap_bij_statics (h_static_provs hs))

private theorem inv_intro (hi hs : HeapState) (bij : HeapBij)
    (ds : (FiniteMap.dom_set (hb_bij bij) : PS) ⊆ hs.h_provs)
    (di : hb_provs_i bij ⊆ hi.h_provs)
    (ps : heap_preserved (hb_priv_s bij) hs) (pi : heap_preserved (hb_priv_i bij) hi) :
    ⊢ ([∗map] p₂ ↦ p₁ ∈ hb_shared bij, heap_bij_shared p₁ p₂) -∗ heap_bij_auth bij -∗
      heap_in_bij bij hi hs -∗ heap_bij_statics (h_static_provs hi) -∗ heap_bij_statics (h_static_provs hs) -∗
      heap_bij_inv hi hs := by
  unfold heap_bij_inv
  iintro hsh ha #hb hti hts
  iexists bij
  iframe
  iframe hb
  ipureintro
  exact ⟨ds,di,ps,pi⟩

@[rocq_alias dimsum.examples.rec_heap_bij.heap_bij_inv_lookup]
theorem heap_bij_inv_lookup (hi hs : HeapState) (li ls : Loc) (v : RecVal)
    (hv : hs.h_heap !! ls = some v) :
    ⊢ heap_bij_inv hi hs -∗ loc_in_bij li ls -∗ ∃ v', ⌜hi.h_heap !! li = some v'⌝ ∗ val_in_bij v' v := by
  unfold heap_bij_inv loc_in_bij
  iintro ⟨%bij,-,-,-,-,-,ha,hb,-⟩ ⟨-,%he,hl⟩
  ihave %hp := heap_bij_shared_lookup _ _ _ $$ ha hl
  iapply heap_in_bij_lookup bij hi hs li ls v hv hp he $$ hb

@[rocq_alias dimsum.examples.rec_heap_bij.heap_bij_inv_alive]
theorem heap_bij_inv_alive (hi hs : HeapState) (li ls : Loc) (hv : heap_alive hs ls) :
    ⊢ heap_bij_inv hi hs -∗ loc_in_bij li ls -∗ ⌜heap_alive hi li⌝ := by
  unfold heap_bij_inv loc_in_bij
  iintro ⟨%bij,-,-,-,-,-,ha,hb,-⟩ ⟨-,%he,hl⟩
  ihave %hp := heap_bij_shared_lookup _ _ _ $$ ha hl
  iapply heap_in_bij_alive bij hi hs li ls hv hp he $$ hb

@[rocq_alias dimsum.examples.rec_heap_bij.heap_bij_inv_lookup_s]
theorem heap_bij_inv_lookup_s (l : Loc) (hi hs : HeapState) (hs' : Block) :
    ⊢ heap_bij_inv hi hs -∗ heap_bij_const_s l.1 hs' -∗ ⌜hs.h_heap !! l = hs' !! l.2⌝ := by
  unfold heap_bij_inv
  iintro ⟨%bij,-,-,%ps,-,-,ha,-⟩ hl
  ihave %hp := heap_bij_const_s_lookup _ _ _ $$ ha hl
  ipureintro
  exact ps _ _ ((hb_priv_s_lookup_Some ..).mpr hp)

private theorem shared_not_private {bij : HeapBij} {p q : Prov}
    (hp : hb_bij bij !! p = some (HBShared q)) : hb_priv_s bij !! p = none := by
  rw [hb_priv_s_lookup_None,hp]
  intro v he
  cases he

@[rocq_alias dimsum.examples.rec_heap_bij.heap_bij_inv_update]
theorem heap_bij_inv_update (hi hs : HeapState) (li ls : Loc) (vi vs : RecVal) :
    ⊢ heap_bij_inv hi hs -∗ loc_in_bij li ls -∗ val_in_bij vi vs -∗
      heap_bij_inv (heap_update hi li vi) (heap_update hs ls vs) := by
  rw [heap_bij_inv.eq_def hi hs,loc_in_bij]
  iintro hi' hl hv
  icases hi' with ⟨%bij,%ds,%di,%ps,%pi,hsh,ha,hb,hti,hts⟩
  icases hl with ⟨-,%he,hl⟩
  ihave %hp := heap_bij_shared_lookup _ _ _ $$ ha hl
  ihave hb := heap_in_bij_update bij hi hs li ls vi vs hp he $$ hb hv
  ihave hk := inv_intro (heap_update hi li vi) (heap_update hs ls vs) bij ds di (heap_preserved_update ls vs _ _ ps (shared_not_private hp))
    (heap_preserved_update li vi _ _ pi (hb_disj _ _ _ hp)) $$ hsh ha hb
  rw [h_static_provs_heap_update,h_static_provs_heap_update]
  iapply hk $$ hti hts

private theorem update_const_shared (bij : HeapBij) (p : Prov) (b : Block) :
    ∀ i q, hb_bij (hb_update_const_s p b bij) !! q = some (HBShared i) → hb_bij bij !! q = some (HBShared i) := by
  intro i q h
  rcases get?_insert_some_iff.mp h with ⟨_,h⟩ | ⟨_,h⟩
  · cases h
  · exact h

private theorem change_const_s (hi hs hs' : HeapState) (p : Prov) (b : Block)
    (hd : hs'.h_provs = hs.h_provs) (ht : h_static_provs hs' = h_static_provs hs)
    (hp : ∀ m, heap_preserved m hs → m !! p = none → heap_preserved m hs')
    (hu : ∀ bij, (∀ i, hb_bij bij !! p = some (HBShared i) → False) →
          (⊢ heap_in_bij bij hi hs -∗ heap_in_bij bij hi hs')) :
    ⊢ heap_bij_inv hi hs -∗ heap_bij_const_s p b ==∗
      heap_bij_inv hi hs' ∗ heap_bij_const_s p (h_block hs' p) := by
  rw [heap_bij_inv.eq_def hi hs]
  iintro ⟨%bij,%ds,%di,%ps,%pi,hsh,ha,hb,hti,hts⟩ hc
  ihave %he := heap_bij_const_s_lookup _ _ _ $$ ha hc
  have hn : ∀ i, hb_bij bij !! p ≠ some (HBShared i) := by
    rw [he]
    intro i h
    cases h
  have ds' : (FiniteMap.dom_set (hb_bij (hb_update_const_s p (h_block hs' p) bij)) : PS) ⊆ hs'.h_provs := by
    simp only [hb_update_const_s,restrict_shared,dom_insert_lookup_L _ _ _ (Option.isSome_of_eq_some he),hd]
    exact ds
  have ps' : heap_preserved (hb_priv_s (hb_update_const_s p (h_block hs' p) bij)) hs' := by
    rw [hb_priv_s_update_const_s]
    exact heap_preserved_insert_const _ _ _ (hp _
      (heap_preserved_mono _ _ _ ps delete_subset_self) (get?_delete_eq rfl))
  have hsub := update_const_shared bij p (h_block hs' p)
  imod heap_bij_update_const_s bij p b (h_block hs' p) $$ [$ha $hc] with ⟨ha,hc⟩
  imodintro
  iframe hc
  ihave hb := hu bij hn $$ hb
  ihave hb := heap_in_bij_mono_bij _ _ _ _ hsub $$ hb
  have hk := inv_intro hi hs' (hb_update_const_s p (h_block hs' p) bij) ds'
    (fun i h => di i (hb_provs_i_update_const_s _ _ _ i h)) ps' pi
  rw [hb_shared_update_const_s _ _ _ hn,ht] at hk
  iapply hk $$ hsh ha hb hti hts

@[rocq_alias dimsum.examples.rec_heap_bij.heap_bij_inv_update_s]
theorem heap_bij_inv_update_s (l : Loc) (v : RecVal) (hi hs : HeapState) (hs' : Block) :
    ⊢ heap_bij_inv hi hs -∗ heap_bij_const_s l.1 hs' ==∗
      heap_bij_inv hi (heap_update hs l v) ∗ heap_bij_const_s l.1 (h_block (heap_update hs l v) l.1) :=
  change_const_s hi hs (heap_update hs l v) l.1 hs' rfl rfl (heap_preserved_update l v hs)
    (fun bij => heap_in_bij_update_r bij hi hs l v)

@[rocq_alias dimsum.examples.rec_heap_bij.heap_bij_inv_alloc_s]
theorem heap_bij_inv_alloc_s (hi hs : HeapState) (ls : Loc) (n : Int) (hf : heap_is_fresh hs ls) :
    ⊢ heap_bij_inv hi hs ==∗ heap_bij_inv hi (heap_alloc hs ls n) ∗
      heap_bij_const_s ls.1 (h_block (heap_alloc hs ls n) ls.1) := by
  rw [heap_bij_inv.eq_def hi hs]
  iintro ⟨%bij,%ds,%di,%ps,%pi,hsh,ha,hb,hti,hts⟩
  have hx : ls.1 ∉ (FiniteMap.dom_set (hb_bij bij) : PS) := fun h => hf.1 (ds _ h)
  have hn : ∀ i, hb_bij bij !! ls.1 ≠ some (HBShared i) :=
    fun _ h => hx (mem_dom_set.mpr (Option.isSome_of_eq_some h))
  let b := h_block (heap_alloc hs ls n) ls.1
  have ds' : (FiniteMap.dom_set (hb_bij (hb_update_const_s ls.1 b bij)) : PS) ⊆ (heap_alloc hs ls n).h_provs := by
    rw [h_provs_heap_alloc]
    simp only [hb_update_const_s,restrict_shared,dom_insert_L]
    intro i
    rw [mem_union,mem_union]
    exact Or.imp_right (ds i)
  have ps' : heap_preserved (hb_priv_s (hb_update_const_s ls.1 b bij)) (heap_alloc hs ls n) := by
    rw [hb_priv_s_update_const_s]
    exact heap_preserved_insert_const _ _ _ (heap_preserved_alloc ls n _ _
      (heap_preserved_mono _ _ _ ps delete_subset_self) (get?_delete_eq rfl))
  have hsub := update_const_shared bij ls.1 b
  imod heap_bij_alloc_const_s bij ls.1 b hx $$ ha with ⟨ha,hc⟩
  imodintro
  ihave hb := heap_in_bij_alloc_r ls hi hs n bij hn $$ hb
  ihave hb := heap_in_bij_mono_bij _ _ _ _ hsub $$ hb
  have hk := inv_intro hi (heap_alloc hs ls n) (hb_update_const_s ls.1 b bij) ds'
    (fun i h => di i (hb_provs_i_update_const_s _ _ _ i h)) ps' pi
  rw [hb_shared_update_const_s _ _ _ hn,h_static_provs_heap_alloc _ _ _ hf.2.2] at hk
  ihave hi' := hk $$ hsh ha hb hti hts
  unfold b
  iframe

@[rocq_alias dimsum.examples.rec_heap_bij.heap_bij_inv_alloc]
theorem heap_bij_inv_alloc (hi hs : HeapState) (li ls : Loc) (n : Int)
    (fi : heap_is_fresh hi li) (fs : heap_is_fresh hs ls) :
    ⊢ heap_bij_inv hi hs ==∗ heap_bij_inv (heap_alloc hi li n) (heap_alloc hs ls n) ∗ loc_in_bij li ls := by
  rw [heap_bij_inv.eq_def hi hs,loc_in_bij]
  iintro ⟨%bij,%ds,%di,%ps,%pi,hsh,ha,hb,hti,hts⟩
  have hf : li.1 ∉ hb_provs_i bij := fun h => fi.1 (di _ h)
  have hx : ls.1 ∉ (FiniteMap.dom_set (hb_bij bij) : PS) := fun h => fs.1 (ds _ h)
  have hk : same_prov_kind li.1 ls.1 := by
    have hi := fi.2.2
    have hs := fs.2.2
    cases hi' : li.1 <;> cases hs' : ls.1 <;> simp [same_prov_kind,hi',hs',is_ProvBlock] at hi hs ⊢
  have ds' : (FiniteMap.dom_set (hb_bij (hb_share li.1 ls.1 bij hf hk)) : PS) ⊆ (heap_alloc hs ls n).h_provs := by
    simp only [hb_share,dom_insert_L,h_provs_heap_alloc]
    intro i
    rw [mem_union,mem_union]
    exact Or.imp_right (ds i)
  have di' : hb_provs_i (hb_share li.1 ls.1 bij hf hk) ⊆ (heap_alloc hi li n).h_provs := by
    intro i h
    rw [h_provs_heap_alloc,mem_union]
    exact (mem_union.mp (hb_provs_i_share _ _ _ _ _ i h)).imp_right (di i)
  have ps' : heap_preserved (hb_priv_s (hb_share li.1 ls.1 bij hf hk)) (heap_alloc hs ls n) := by
    rw [hb_priv_s_share]
    exact heap_preserved_alloc ls n _ _ (heap_preserved_mono _ _ _ ps delete_subset_self) (get?_delete_eq rfl)
  have hx' : hb_shared bij !! ls.1 = none := by
    rw [hb_shared_lookup_None]
    exact fun _ h => hx (mem_dom_set.mpr (Option.isSome_of_eq_some h))
  have intro' := inv_intro (heap_alloc hi li n) (heap_alloc hs ls n) (hb_share li.1 ls.1 bij hf hk)
    ds' di' ps' (heap_preserved_alloc li n hi (hb_priv_i bij) pi (fresh_priv hf))
  rw [hb_shared_share,(bigSepM_insert hx').to_eq,h_static_provs_heap_alloc _ _ _ fi.2.2,
    h_static_provs_heap_alloc _ _ _ fs.2.2] at intro'
  imod heap_bij_alloc_shared bij li.1 ls.1 hf hk hx $$ ha with ⟨ha,#hl⟩
  ihave hb := heap_in_bij_alloc li ls hi hs n bij hf hk fi fs $$ hb
  imodintro
  isplitl [hsh ha hb hti hts]
  · iapply intro' $$ [$hl $hsh] ha hb hti hts
  iframe hl
  ipureintro
  exact ⟨hk,fi.2.1.trans fs.2.1.symm⟩

@[rocq_alias dimsum.examples.rec_heap_bij.heap_bij_inv_alloc_list]
theorem heap_bij_inv_alloc_list (hi hi' hs hs' : HeapState) (lsi lss : List Loc) (xs : List Int)
    (ai : heap_alloc_list xs lsi hi hi') (as' : heap_alloc_list xs lss hs hs') :
    ⊢ heap_bij_inv hi hs ==∗ heap_bij_inv hi' hs' ∗
      ([∗list] _i ↦ li;ls ∈ lsi;lss, loc_in_bij li ls) := by
  iintro hb
  iinduction xs generalizing %lsi %lss %hi %hi' %hs %hs' %ai %as' hb with
  | nil =>
    obtain ⟨rfl,rfl⟩ := ai
    obtain ⟨rfl,rfl⟩ := as'
    imodintro
    iframe
    iapply bigSepL2_nil.mpr
    itrivial
  | cons x xs ih =>
    obtain ⟨li,lsi,rfl,fi,ai⟩ := ai
    obtain ⟨ls,lss,rfl,fs,as'⟩ := as'
    rw [bigSepL2_cons.to_eq]
    imod heap_bij_inv_alloc hi hs li ls x fi fs $$ hb with ⟨hb,$⟩
    iapply ih $$ %lsi %lss %(heap_alloc hi li x) %hi' %(heap_alloc hs ls x) %hs' %ai %as' hb


@[rocq_alias dimsum.examples.rec_heap_bij.heap_bij_inv_range]
theorem heap_bij_inv_range (hi hs : HeapState) (li ls : Loc) (n : Int) (hr : heap_range hs ls n) :
    ⊢ heap_bij_inv hi hs -∗ loc_in_bij li ls -∗ ⌜heap_range hi li n⌝ := by
  unfold heap_bij_inv loc_in_bij heap_in_bij
  iintro ⟨%bij,-,-,-,-,-,ha,hb,-⟩ ⟨-,%he,hl⟩
  ihave %hp := heap_bij_shared_lookup _ _ _ $$ ha hl
  unfold heap_range
  iintro %l %hl'
  ihave ⟨%ha,-⟩ := hb $$ %li.1 %ls.1 %l.2 %hp
  ipureintro
  rw [← hl'] at ha
  rw [he]
  exact ha.trans (hr (ls.1,l.2) rfl)

@[rocq_alias dimsum.examples.rec_heap_bij.heap_bij_inv_free_s]
theorem heap_bij_inv_free_s (ls : Loc) (hi hs : HeapState) (hs' : Block) (_hls : is_ProvBlock ls.1) :
    ⊢ heap_bij_inv hi hs -∗ heap_bij_const_s ls.1 hs' ==∗ heap_bij_inv hi (heap_free hs ls) := by
  iintro hb hc
  imod change_const_s hi hs (heap_free hs ls) ls.1 hs' (h_provs_heap_free _ _) (h_static_provs_heap_free _ _)
    (heap_preserved_free ls hs)
    (heap_in_bij_free_r ls hi hs) $$ hb hc with ⟨hb,-⟩
  imodintro
  iexact hb

@[rocq_alias dimsum.examples.rec_heap_bij.heap_bij_inv_free]
theorem heap_bij_inv_free (hi hs : HeapState) (li ls : Loc) (_hbs : is_ProvBlock ls.1) :
    ⊢ heap_bij_inv hi hs -∗ loc_in_bij li ls -∗ heap_bij_inv (heap_free hi li) (heap_free hs ls) := by
  rw [heap_bij_inv.eq_def hi hs,loc_in_bij]
  iintro ⟨%bij,%ds,%di,%ps,%pi,hsh,ha,hb,hti,hts⟩ ⟨-,-,hl⟩
  ihave %hp := heap_bij_shared_lookup _ _ _ $$ ha hl
  ihave hb := heap_in_bij_free hi hs li ls bij hp $$ hb
  have hk := inv_intro (heap_free hi li) (heap_free hs ls) bij ds di
    (heap_preserved_free ls _ _ ps (shared_not_private hp)) (heap_preserved_free li _ _ pi (hb_disj _ _ _ hp))
  rw [h_static_provs_heap_free,h_static_provs_heap_free] at hk
  iapply hk $$ hsh ha hb hti hts

@[rocq_alias dimsum.examples.rec_heap_bij.heap_bij_inv_free_list]
theorem heap_bij_inv_free_list (hi hs hs' : HeapState) (lis lss : List (Loc × Int))
    (lis' lss' : List Loc) (hf : heap_free_list lss hs hs') (he : lis.map Prod.snd = lss.map Prod.snd)
    (hei : lis' = lis.map Prod.fst) (hes : lss' = lss.map Prod.fst) :
    ⊢ heap_bij_inv hi hs -∗ ([∗list] _i ↦ li;ls ∈ lis';lss', loc_in_bij li ls) -∗
      ∃ hi', ⌜heap_free_list lis hi hi'⌝ ∗ heap_bij_inv hi' hs' := by
  subst lis' lss'
  iintro hb hls
  iinduction lss generalizing %hi %hs %hs' %lis %hf %he hb hls with
  | nil =>
    have he' : lis = [] := List.map_eq_nil_iff.mp he
    subst lis
    change hs' = hs at hf
    subst hs'
    iclear hls
    iexists hi
    iframe
    ipureintro
    rfl
  | cons a lss ih =>
    rcases a with ⟨ls,z⟩
    obtain _|⟨⟨li,z'⟩,lis⟩ := lis
    · cases he
    simp only [List.map_cons,List.cons.injEq] at he
    obtain ⟨rfl,he⟩ := he
    obtain ⟨hp,hr,hf⟩ := hf
    simp only [List.map_cons,bigSepL2_cons.to_eq]
    icases hls with ⟨hl,hls⟩
    ihave %hk := loc_in_bij_same_prov_kind _ _ $$ hl
    ihave %hri := heap_bij_inv_range hi hs li ls z' hr $$ hb hl
    ihave hb := heap_bij_inv_free hi hs li ls hp $$ hb hl
    ihave ⟨%hi',%hf',hb⟩ := ih $$ %(heap_free hi li) %(heap_free hs ls) %hs' %lis %hf %he hb hls
    iexists hi'
    iframe
    ipureintro
    exact ⟨(same_prov_kind_is_ProvBlock_iff _ _ hk).mpr hp,hri,hf'⟩

@[rocq_alias dimsum.examples.rec_heap_bij.heap_bij_inv_share]
theorem heap_bij_inv_share (hi hs : HeapState) (p : Prov) (h : Block) :
    ⊢ heap_bij_inv hi hs -∗ heap_bij_const_i p h -∗ heap_bij_const_s p h -∗
      ([∗map] _o ↦ v ∈ h, val_in_bij v v) ==∗ heap_bij_inv hi hs ∗ loc_in_bij (p,0) (p,0) := by
  unfold heap_bij_inv loc_in_bij
  iintro ⟨%bij,%ds,%di,%ps,%pi,hsh,ha,hb,hti,hts⟩ h₁ h₂ hv
  ihave %hi' := heap_bij_const_i_lookup _ _ _ $$ ha h₁
  ihave %hs' := heap_bij_const_s_lookup _ _ _ $$ ha h₂
  imod heap_bij_free_const_i bij p h $$ [$ha $h₁] with ha
  imod heap_bij_free_const_s _ p h $$ [$ha $h₂] with ha
  have hd : hb_provs_i (hb_delete_s p (hb_delete_i p bij)) = hb_provs_i bij \ {p} := by
    rw [hb_provs_i_delete_s,hb_provs_i_delete_i]
    · rw [elem_of_hb_shared_i]
      rintro ⟨q,hq⟩
      rw [hb_disj _ _ _ hq] at hi'
      cases hi'
    · rw [hb_shared_s_delete_i,elem_of_hb_shared_s,hs']
      rintro ⟨q,hq⟩
      cases hq
  let deleted := hb_delete_s p (hb_delete_i p bij)
  have hf : p ∉ hb_provs_i deleted := by
    rw [show hb_provs_i deleted = _ from hd,mem_diff,mem_singleton]
    simp
  have hk := same_prov_kind_equiv.refl p
  have hx : p ∉ (FiniteMap.dom_set (hb_bij deleted) : PS) := by
    rw [mem_dom_set]
    change ¬(delete (hb_bij bij) p !! p).isSome
    rw [get?_delete_eq rfl]
    exact Bool.false_ne_true
  imod heap_bij_alloc_shared (hb_delete_s p (hb_delete_i p bij)) p p hf hk hx $$ ha with ⟨ha,#hl⟩
  have ds' : (FiniteMap.dom_set (hb_bij (hb_share p p deleted hf hk)) : PS) ⊆ hs.h_provs := by
    intro q
    simp only [hb_share,deleted,hb_delete_s,hb_delete_i,restrict_shared,dom_insert_L,dom_delete_L,
      mem_union,mem_diff,mem_singleton]
    rintro (rfl | ⟨hq,_⟩)
    · exact ds _ (mem_dom_set.mpr (Option.isSome_of_eq_some hs'))
    · exact ds _ hq
  have di' : hb_provs_i (hb_share p p deleted hf hk) ⊆ hi.h_provs := by
    intro q hq
    have he := hb_provs_i_share p p deleted hf hk _ hq
    rw [mem_union,mem_singleton,show hb_provs_i deleted = _ from hd,mem_diff] at he
    rcases he with rfl | ⟨he,_⟩
    · exact di _ ((elem_of_hb_provs_i ..).mpr (.inl ⟨h,hi'⟩))
    · exact di _ he
  have ps' : heap_preserved (hb_priv_s (hb_share p p deleted hf hk)) hs := by
    rw [hb_priv_s_share]
    unfold deleted
    rw [hb_priv_s_delete_s,hb_priv_s_delete_i]
    exact heap_preserved_mono _ _ _ (heap_preserved_mono _ _ _ ps delete_subset_self) delete_subset_self
  have intro' := inv_intro hi hs (hb_share p p (hb_delete_s p (hb_delete_i p bij)) hf hk) ds' di' ps'
    (heap_preserved_mono _ (delete (hb_priv_i bij) p) _ pi delete_subset_self)
  rw [hb_shared_share,hb_shared_delete_s,hb_shared_delete_i,
    (bigSepM_insert (get?_delete_eq rfl)).to_eq] at intro'
  ihave hb := heap_in_bij_mono_bij bij (hb_delete_s p (hb_delete_i p bij)) _ _
    (fun _ _ he => (get?_delete_some_iff.mp he).2) $$ hb
  ihave hb := heap_in_bij_share h p p hi hs (hb_delete_s p (hb_delete_i p bij)) hf hk
    (fun o => pi (p,o) h hi') (fun o => ps (p,o) h ((hb_priv_s_lookup_Some ..).mpr hs')) $$ hb hv
  imodintro
  isplitl [hsh ha hb hti hts]
  · unfold heap_bij_inv at intro'
    iapply intro' $$ [$hl hsh] ha hb hti hts
    iapply big_sepM_delete_2 _ _ p (fun _ => inferInstance) $$ hsh
  iframe hl
  ipureintro
  exact ⟨hk,rfl⟩

@[rocq_alias dimsum.examples.rec_heap_bij.heap_bij_inv_share_big]
theorem heap_bij_inv_share_big (hi hs : HeapState) (m : Blocks) :
    ⊢ heap_bij_inv hi hs -∗ ([∗map] p ↦ h ∈ m, heap_bij_const_i p h) -∗
      ([∗map] p ↦ h ∈ m, heap_bij_const_s p h) -∗
      ([∗map] _p ↦ h ∈ m, [∗map] _o ↦ v ∈ h, val_in_bij v v) ==∗
      heap_bij_inv hi hs ∗ ([∗map] p ↦ _h ∈ m, loc_in_bij (p,0) (p,0)) := by
  iintro hb hi hs hv
  iinduction m using LawfulFiniteMap.induction_on generalizing hb hi hs hv with
  | hemp =>
    iclear hi hs hv
    imodintro
    iframe
    iapply bigSepM_empty.mpr
    itrivial
  | hins p b m hp ih =>
    simp only [(bigSepM_insert hp).to_eq]
    icases hi with ⟨hi,hi'⟩
    icases hs with ⟨hs,hs'⟩
    icases hv with ⟨hv,hv'⟩
    imod heap_bij_inv_share hi hs p b $$ hb hi hs hv with ⟨hb,$⟩
    iapply ih $$ hb hi' hs' hv'

@[rocq_alias dimsum.examples.rec_heap_bij.rec_heap_bij_init]
def rec_heap_bij_init (h₀ : Blocks) : UPred heap_bijUR :=
  iprop(([∗map] p ↦ v ∈ h₀, heap_bij_const_i p v) ∗ ([∗map] p ↦ v ∈ h₀, heap_bij_const_s p v))

@[rocq_alias dimsum.examples.rec_heap_bij.rec_heap_bij_init_union]
theorem rec_heap_bij_init_union (h₁ h₂ : Blocks) (hd : h₁ ##ₘ h₂) :
    rec_heap_bij_init (h₁ ∪ₘ h₂) ⊣⊢ rec_heap_bij_init h₁ ∗ rec_heap_bij_init h₂ := by
  unfold rec_heap_bij_init
  erw [(bigSepM_union hd).to_eq,(bigSepM_union hd).to_eq]
  constructor
  · iintro ⟨⟨hi,hj⟩,hs,ht⟩
    iframe
  iintro ⟨⟨hi,hs⟩,hj,ht⟩
  iframe

@[rocq_alias dimsum.examples.rec_heap_bij.heap_bij_inv_share_init]
theorem heap_bij_inv_share_init (hi hs : HeapState) (f : Ident) (statics : List (Ident × Int)) :
    ⊢ heap_bij_inv hi hs -∗ rec_heap_bij_init (fd_init_heap f statics) ==∗
      ([∗list] l ∈ static_locs f statics, loc_in_bij l l) ∗ heap_bij_inv hi hs := by
  unfold rec_heap_bij_init
  iintro hb ⟨hi,hs⟩
  imod heap_bij_inv_share_big hi hs _ $$ hb hi hs [] with ⟨hb,hl⟩
  · iapply bigSepM_intro (P := iprop(emp))
    intro p b hp
    obtain ⟨_,_,_,_,rfl⟩ := (fd_init_heap_lookup_Some _ _ _ _).mp hp
    apply bigSepM_intro
    intro i v hv
    obtain ⟨rfl,_⟩ := (zero_block_lookup_Some _ _ _).mp hv
    exact pure_intro (show (0 : Int) = 0 from rfl)
    itrivial
  imodintro
  iframe hb
  have hd : NoDupKeys (List.zipWith (fun p sv => (p,zero_block sv.2)) (static_provs f statics) statics) := by
    unfold NoDupKeys
    rw [List.map_zipWith]
    have hk := List.map_fst_zip (l₁ := static_provs f statics) (l₂ := statics)
      (Nat.le_of_eq (static_provs_length _ f statics))
    rw [List.zip,List.map_zipWith] at hk
    rw [hk]
    exact NoDup_static_provs _ _
  unfold fd_init_heap static_locs
  rw [(bigSepM_ofList hd).to_eq,(bigSepL_zip_with _).to_eq,bigSepL_map]
  iapply bigSepL_impl $$ hl
  imodintro
  iintro %i %p %hp h
  have hlt := ((static_provs_lookup_Some _ _ _ _ _).mp hp).2
  rw [List.getElem?_eq_getElem hlt]
  iexact h

@[rocq_alias dimsum.examples.rec_heap_bij.heap_bij_inv_share_inits]
theorem heap_bij_inv_share_inits (hi hs : HeapState) (fns : GMap Ident (List (Ident × Int))) :
    ⊢ heap_bij_inv hi hs -∗ rec_heap_bij_init (fds_init_heap fns) ==∗
      ([∗map] f ↦ fn ∈ fns, [∗list] l ∈ static_locs f fn, loc_in_bij l l) ∗
        heap_bij_inv hi hs := by
  iintro hb hm
  iinduction fns using LawfulFiniteMap.induction_on generalizing %hi %hs hb hm with
  | hemp =>
    iclear hm
    imodintro
    iframe
    iapply bigSepM_empty.mpr
    itrivial
  | hins f fn m hf ih =>
    rw [fds_init_heap_insert f fn m hf,(rec_heap_bij_init_union _ _
      (fds_init_heap_map_disjoint _ _ _ hf)).to_eq,(bigSepM_insert hf).to_eq]
    icases hm with ⟨hf,hm⟩
    imod ih $$ %hi %hs hb hm with ⟨hm,hb⟩
    imod heap_bij_inv_share_init hi hs f fn $$ hb hf with ⟨hf,hb⟩
    imodintro
    iframe

/-! ## Starting from private blocks (1447–1481) -/

@[rocq_alias dimsum.examples.rec_heap_bij.heap_bij_init_bij]
def heap_bij_init_bij (h₀ : Blocks) : HeapBij :=
  hb_update_const_s_big h₀ (hb_update_const_i_big h₀ ∅
    (by
      rintro p ⟨_,hp⟩
      obtain ⟨q,hq⟩ := (elem_of_hb_shared_i ..).mp hp
      rw [show hb_bij ∅ = ∅ from rfl,get?_empty] at hq
      contradiction))

@[rocq_alias dimsum.examples.rec_heap_bij.heap_bij_init]
theorem heap_bij_init (ps : PS) : satisfiable iprop(heap_bij_auth ∅ ∗ heap_bij_statics ps) := by
  let sh := HeapView.Auth (.own 1) (PartialMap.map toAgree (∅ : GMap Prov HeapBijElem))
  let pr := HeapView.Auth (.own 1) (PartialMap.map (toAgree ∘ HBIConstant) (∅ : Blocks))
  refine satisfiable_init (some (toAgree ps),sh,pr) _ ?_ ?_
  · exact ⟨Agree.toAgree_valid,HeapView.auth_one_valid,HeapView.auth_one_valid⟩
  rw [Prod.mk_split (some (toAgree ps)),(UPred.ownM_op _ _).to_eq,
    Prod.mk_split sh,Prod.mk_op_snd,(UPred.ownM_op _ _).to_eq]
  change (heap_bij_statics ps ∗ heap_bij_auth_bij (hb_bij ∅) ∗ heap_bij_auth_priv_i (hb_priv_i ∅)) ⊢ _
  unfold heap_bij_auth
  iintro ⟨ht,ha,hb⟩
  imodintro
  iframe

private theorem preserved_from_blocks (bs : Blocks) : heap_preserved bs (heap_from_blocks bs) := by
  intro l h he
  rw [h_block_lookup2,h_block_heap_from_blocks,lookup_total_correct _ _ _ he]

private theorem initial_bij (bs : Blocks) :
    hb_bij (heap_bij_init_bij bs) = PartialMap.map HBConstant bs ∧
      hb_priv_i (heap_bij_init_bij bs) = bs := by
  exact ⟨map_union_empty _,map_union_empty _⟩

private theorem initial_unshared (bs : Blocks) (p q : Prov) :
    hb_bij (heap_bij_init_bij bs) !! p ≠ some (HBShared q) := by
  rw [(initial_bij bs).1,get?_map]
  cases bs !! p <;> simp

@[rocq_alias dimsum.examples.rec_heap_bij.heap_bij_inv_init]
theorem heap_bij_inv_init (bs : Blocks) :
    satisfiable iprop(heap_bij_inv (heap_from_blocks bs) (heap_from_blocks bs) ∗ rec_heap_bij_init bs) := by
  have hd : (FiniteMap.dom_set bs : PS) ## hb_shared_i ∅ := by
    rw [hb_shared_i_empty]
    exact LawfulSet.disjoint_empty_right
  have hd' : (FiniteMap.dom_set bs : PS) ## hb_provs_i ∅ := by
    rw [hb_provs_i_empty]
    exact LawfulSet.disjoint_empty_right
  have hd'' : (FiniteMap.dom_set bs : PS) ## FiniteMap.dom_set (hb_bij (hb_update_const_i_big bs ∅ hd)) := by
    change (FiniteMap.dom_set bs : PS) ## FiniteMap.dom_set (∅ : GMap Prov HeapBijElem)
    rw [dom_empty_L]
    exact LawfulSet.disjoint_empty_right
  have ds : (FiniteMap.dom_set (hb_bij (heap_bij_init_bij bs)) : PS) ⊆ (heap_from_blocks bs).h_provs := by
    rw [(initial_bij bs).1,dom_fmap_L,h_provs_heap_from_blocks]
  have di : hb_provs_i (heap_bij_init_bij bs) ⊆ (heap_from_blocks bs).h_provs := by
    have hds : (FiniteMap.dom_set bs : PS) ## hb_shared_s (hb_update_const_i_big bs ∅ hd) := by
      rw [hb_shared_s_hb_update_const_i_big,hb_shared_s_empty]
      exact LawfulSet.disjoint_empty_right
    rw [heap_bij_init_bij,hb_provs_i_hb_update_const_s_big _ _ hds,hb_provs_i_hb_update_const_i_big,
      hb_provs_i_empty,LawfulSet.union_empty_right,h_provs_heap_from_blocks]
  have ps : heap_preserved (hb_priv_s (heap_bij_init_bij bs)) (heap_from_blocks bs) := by
    apply heap_preserved_mono _ _ _ (preserved_from_blocks bs)
    intro p h he
    rw [hb_priv_s_lookup_Some,(initial_bij bs).1,get?_map] at he
    simpa using he
  have pi : heap_preserved (hb_priv_i (heap_bij_init_bij bs)) (heap_from_blocks bs) := by
    rw [(initial_bij bs).2]
    exact preserved_from_blocks bs
  refine satisfiable_bmono _ _ (heap_bij_init (h_static_provs (heap_from_blocks bs))) ?_
  iintro ⟨ha,#ht⟩
  imod heap_bij_alloc_const_i_big bs _ hd hd' $$ ha with ⟨ha,hi⟩
  imod heap_bij_alloc_const_s_big bs _ hd'' $$ ha with ⟨ha,hs⟩
  imodintro
  unfold rec_heap_bij_init
  iframe hi hs
  have hk := inv_intro (heap_from_blocks bs) (heap_from_blocks bs) (heap_bij_init_bij bs) ds di ps pi
  ihave ha' : (heap_bij_auth (heap_bij_init_bij bs)) $$ [ha]
  · unfold heap_bij_init_bij
    iexact ha
  iapply hk $$ [] ha' [] ht ht
  · iapply bigSepM_intro (P := iprop(emp))
    intro p q hp
    exact (initial_unshared bs p q ((hb_shared_lookup_Some _ _ _).mp hp)).elim
    itrivial
  unfold heap_in_bij
  iintro %p₁ %p₂ %o %hp
  exact (initial_unshared bs p₂ p₁ hp).elim

/-! ## The wrapper, simulation and linking (1482–2022) -/

section Wrapper

@[rocq_alias dimsum.examples.rec_heap_bij.rec_heap_bij_pre]
def rec_heap_bij_pre (e : RecEvent) (_s : Unit) : Prepost.{0,0,0} (RecEvent × Unit) heap_bijUR :=
  let vsi := vals_of_event e
  let hi := heap_of_event e
  pp_quant fun vss : List RecVal =>
  pp_quant fun hs : HeapState =>
  pp_star iprop(heap_bij_inv hi hs ∗ [∗list] _i ↦ vi;vs ∈ vsi;vss, val_in_bij vi vs)
    (pp_end (event_set_vals_heap e vss hs,()))

@[rocq_alias dimsum.examples.rec_heap_bij.rec_heap_bij_post]
def rec_heap_bij_post (e : RecEvent) (_s : Unit) : Prepost.{0,0,0} (RecEvent × Unit) heap_bijUR :=
  let vss := vals_of_event e
  let hs := heap_of_event e
  pp_quant fun vsi : List RecVal =>
  pp_quant fun hi : HeapState =>
  pp_star iprop(heap_bij_inv hi hs ∗ [∗list] _i ↦ vi;vs ∈ vsi;vss, val_in_bij vi vs)
    (pp_end (event_set_vals_heap e vsi hi,()))

@[rocq_alias dimsum.examples.rec_heap_bij.rec_heap_bij_trans]
abbrev rec_heap_bij_trans (m : ModTrans.{s,0} rec_event) : ModTrans.{s,0} rec_event :=
  prepost_trans.{0,0,0,0,0,s,0} rec_heap_bij_pre rec_heap_bij_post m

@[rocq_alias dimsum.examples.rec_heap_bij.rec_heap_bij]
abbrev rec_heap_bij (h₀ : Blocks) (m : Module.{s,0} rec_event) :
    Module.{s,0} rec_event :=
  ⟨rec_heap_bij_trans m.m_trans,
    ((SMFilter,m.m_init),((PPOutside,()),uPred_shrink (rec_heap_bij_init h₀)))⟩

@[rocq_alias dimsum.examples.rec_heap_bij.rec_heap_bij_trefines]
theorem rec_heap_bij_trefines (m m' : Module.{s,0} rec_event) (h₀ : Blocks)
    [VisNoAng m.m_trans] (ht : trefines m m') :
    trefines (rec_heap_bij h₀ m) (rec_heap_bij h₀ m') :=
  prepost_mod_trefines.{0,0,0,0,0,s,0} rec_heap_bij_pre rec_heap_bij_post m m' () (rec_heap_bij_init h₀) ht

@[rocq_alias dimsum.examples.rec_heap_bij.rec_heap_bij_N]
def rec_heap_bij_N (n : Nat) (h₀ : Blocks) (m : Module.{s,0} rec_event) :
    Module.{s,0} rec_event :=
  Nat.rec m (fun _ => rec_heap_bij h₀) n

@[rocq_alias dimsum.examples.rec_heap_bij.rec_heap_bij_N_vis_no_all]
instance rec_heap_bij_N_vis_no_all (n : Nat) (m : Module.{s,0} rec_event) (h₀ : Blocks)
    [VisNoAng m.m_trans] : VisNoAng (rec_heap_bij_N n h₀ m).m_trans := by
  induction n with
  | zero => exact (inferInstance : VisNoAng m.m_trans)
  | succ n ih =>
    change VisNoAng (rec_heap_bij_trans (rec_heap_bij_N n h₀ m).m_trans)
    infer_instance

@[rocq_alias dimsum.examples.rec_heap_bij.rec_heap_bij_call]
def rec_heap_bij_call (n : Ordinal.{s}) (fns₁ fns₂ : GMap Ident FnDef) (INV : UPred heap_bijUR) : Prop :=
  ∀ n' f es₁' es₂' K₁' K₂' es₁ es₂ vs₁' vs₂' h₁' h₂' b r rf',
    RecExprFill es₁' K₁' (Call (Val (ValFn f)) es₁) →
    RecExprFill es₂' K₂' (Call (Val (ValFn f)) es₂) →
    n' ⊆ n →
    List.Forall₂ (fun e v => e = Val v) es₁ vs₁' →
    List.Forall₂ (fun e v => e = Val v) es₂ vs₂' →
    satisfiable iprop(heap_bij_inv h₁' h₂' ∗
      ([∗list] _i ↦ v₁;v₂ ∈ vs₁';vs₂', val_in_bij v₁ v₂) ∗ INV ∗ r ∗ rf') →
    (∀ v₁'' v₂'' h₁'' h₂'' rf'',
      satisfiable iprop(heap_bij_inv h₁'' h₂'' ∗ val_in_bij v₁'' v₂'' ∗ INV ∗ r ∗ rf'') →
      Rec (expr_fill K₁' (Val v₁'')) h₁'' () fns₁ ⪯{rec_trans, rec_heap_bij_trans rec_trans, n', true}
        ((SMProg,Rec (expr_fill K₂' (Val v₂'')) h₂'' () fns₂),((PPInside,()),uPred_shrink rf''))) →
    Rec es₁' h₁' () fns₁ ⪯{rec_trans, rec_heap_bij_trans rec_trans, n', b}
      ((SMProg,Rec es₂' h₂' () fns₂),((PPInside,()),uPred_shrink rf'))

@[rocq_alias dimsum.examples.rec_heap_bij.rec_heap_bij_return]
def rec_heap_bij_return (n : Ordinal.{s}) (fns₁ fns₂ : GMap Ident FnDef) (Ki Ks : List ExprEctx)
    (r INV : UPred heap_bijUR) : Prop :=
  ∀ n' v₁ v₂ h₁' h₂' rf' b, n' ⊆ n →
    satisfiable iprop(heap_bij_inv h₁' h₂' ∗ val_in_bij v₁ v₂ ∗ INV ∗ r ∗ rf') →
    Rec (expr_fill Ki (Val v₁)) h₁' () fns₁ ⪯{rec_trans, rec_heap_bij_trans rec_trans, n', b}
      ((SMProg,Rec (expr_fill Ks (Val v₂)) h₂' () fns₂),((PPInside,()),uPred_shrink rf'))

@[rocq_alias dimsum.examples.rec_heap_bij.rec_heap_bij_call_mono]
theorem rec_heap_bij_call_mono (n n' : Ordinal.{s}) (fns₁ fns₂ : GMap Ident FnDef) (INV : UPred heap_bijUR)
    (hc : rec_heap_bij_call n fns₁ fns₂ INV) (hn : n' ⊆ n) : rec_heap_bij_call n' fns₁ fns₂ INV := by
  intro k f e₁ e₂ K₁ K₂ es₁ es₂ vs₁ vs₂ h₁ h₂ b r rf hi hs hk
  exact hc k f e₁ e₂ K₁ K₂ es₁ es₂ vs₁ vs₂ h₁ h₂ b r rf hi hs (o_le.trans hk hn)

@[rocq_alias dimsum.examples.rec_heap_bij.rec_heap_bij_return_mono]
theorem rec_heap_bij_return_mono (n n' : Ordinal.{s}) (fns₁ fns₂ : GMap Ident FnDef)
    (K₁ K₂ : List ExprEctx) (r INV : UPred heap_bijUR)
    (hr : rec_heap_bij_return n fns₁ fns₂ K₁ K₂ r INV) (hn : n' ⊆ n) :
    rec_heap_bij_return n' fns₁ fns₂ K₁ K₂ r INV := by
  intro k v₁ v₂ h₁ h₂ rf b hk
  exact hr k v₁ v₂ h₁ h₂ rf b (o_le.trans hk hn)

end Wrapper

section Simulation

private def bijResource (INV : UPred heap_bijUR) (b : Bool) (x y : Unit × UPred heap_bijUR) : Prop :=
  (if b then x.2 ⊣⊢ y.2 else True) ∧ (y.2 ⊢ INV ∗ (INV -∗ y.2))

private instance bijResourceTrans (INV : UPred heap_bijUR) (b : Bool) :
    Trans (bijResource INV b) (bijResource INV b) (bijResource INV b) where
  trans h₁ h₂ := by
    refine ⟨?_,h₂.2⟩
    cases b
    · trivial
    exact BiEntails.trans h₁.1 h₂.1

private abbrev BijWrapped :=
  (SeqMapCase.{s,0} rec_event × RecState.{s}) ×
    (@PPCase.{0,0,s} RecEvent RecEvent × Unit) × uPred_small heap_bijUR

private def bijBody (INV : UPred heap_bijUR) (fns₁ fns₂ : GMap Ident FnDef)
    (n : Ordinal.{s}) (x : RecState.{s}) (y : BijWrapped.{s}) : Prop :=
  ∃ K₁ K₂ f vs₁ vs₂ fn₁ fn₂ r rf,
    y.2.2 = uPred_shrink rf ∧ x.st_fns = fns₁ ∧ y.1.2.st_fns = fns₂ ∧
    fns₁ !! f = some fn₁ ∧ fns₂ !! f = some fn₂ ∧
    x.st_expr = expr_fill K₁ (AllocA fn₁.fd_vars (subst_static f fn₁.fd_static_vars
      (static_labels f (fn₁.fd_static_vars.map Prod.snd) ()) (subst_l fn₁.fd_args vs₁ fn₁.fd_body))) ∧
    y.1.2.st_expr = expr_fill K₂ (AllocA fn₂.fd_vars (subst_static f fn₂.fd_static_vars
      (static_labels f (fn₂.fd_static_vars.map Prod.snd) ()) (subst_l fn₂.fd_args vs₂ fn₂.fd_body))) ∧
    vs₁.length = fn₁.fd_args.length ∧ y.1.1 = SMProg ∧ y.2.1.1 = PPInside ∧
    satisfiable iprop(heap_bij_inv x.st_heap y.1.2.st_heap ∗
      ([∗list] _i ↦ v₁;v₂ ∈ vs₁;vs₂, val_in_bij v₁ v₂) ∗ INV ∗ r ∗ rf) ∧
    rec_heap_bij_return n fns₁ fns₂ K₁ K₂ r INV

@[rocq_alias dimsum.examples.rec_heap_bij.rec_heap_bij_proof]
theorem rec_heap_bij_proof (INV : UPred heap_bijUR) (fns₁ fns₂ : GMap Ident FnDef)
    (h₀ : Blocks)
    (hd : (FiniteMap.dom_set fns₁ : GSet Ident) = FiniteMap.dom_set fns₂)
    (hlen : ∀ f fn₁, fns₁ !! f = some fn₁ → ∃ fn₂, fns₂ !! f = some fn₂ ∧
      fn₁.fd_args.length = fn₂.fd_args.length ∧ fn₁.fd_static_vars = fn₂.fd_static_vars)
    (hinit : ∀ hi hs, ⊢ rec_heap_bij_init h₀ -∗ heap_bij_inv hi hs ==∗ INV ∗ heap_bij_inv hi hs)
    (hfn : ∀ (n : Ordinal.{s}) K₁ K₂ f fn₁ fn₂ (vs₁ vs₂ : List RecVal) h₁ h₂ r rf,
      fns₁ !! f = some fn₁ → fns₂ !! f = some fn₂ →
      vs₁.length = fn₁.fd_args.length → vs₂.length = fn₂.fd_args.length →
      satisfiable iprop(heap_bij_inv h₁ h₂ ∗
        ([∗list] _i ↦ v₁;v₂ ∈ vs₁;vs₂, val_in_bij v₁ v₂) ∗ INV ∗ r ∗ rf) →
      rec_heap_bij_call n fns₁ fns₂ INV →
      rec_heap_bij_return n fns₁ fns₂ K₁ K₂ r INV →
      Rec (expr_fill K₁ (AllocA fn₁.fd_vars (subst_static f fn₁.fd_static_vars
        (static_labels f (fn₁.fd_static_vars.map Prod.snd) ()) (subst_l fn₁.fd_args vs₁ fn₁.fd_body))))
        h₁ () fns₁ ⪯{rec_trans, rec_heap_bij_trans rec_trans, n, false}
        ((SMProg,Rec (expr_fill K₂ (AllocA fn₂.fd_vars (subst_static f fn₂.fd_static_vars
          (static_labels f (fn₂.fd_static_vars.map Prod.snd) ()) (subst_l fn₂.fd_args vs₂ fn₂.fd_body))))
          h₂ () fns₂),((PPInside,()),uPred_shrink rf))) :
    trefines (rec_mod.{s} fns₁) (rec_heap_bij h₀ (rec_mod fns₂)) := by
  refine trefines.trans ?_ (mod_prepost_impl_prop.{0,0,0,0,0,s,0} (rec_mod fns₂)
    rec_heap_bij_pre rec_heap_bij_post () INV (rec_heap_bij_init h₀) ?_)
  case refine_2 =>
    intro e vss hs
    simp only [pp_to_all]
    iintro h₀ ⟨⟨hb,hvs⟩,he⟩
    imod hinit _ _ $$ h₀ hb with ⟨hv,hb⟩
    imodintro
    iframe
  clear hinit
  apply rec_prepost_proof.{s} (bijResource INV)
  · refine ⟨trivial,?_⟩
    iintro hv
    isplitl [hv]
    · iexact hv
    iintro hv
    iexact hv
  · exact fun _ _ h => ⟨BiEntails.rfl,h.2⟩
  · exact fun _ _ _ _ h => ⟨trivial,h.2⟩
  rintro n Ki Ks f fn₁ vs₁ h₁ ⟨⟩ ⟨⟩ r₁ ⟨_,hstat⟩ hf₁ vs₂ h₂ rf hsat
  simp only [vals_of_event,heap_of_event] at hsat
  iSatStart hsat
  iintro ⟨hr,⟨⟨hb,hv⟩,-⟩,hrf⟩
  ihave %hvs := bigSepL2_length $$ hv
  iSatStop hsat
  obtain ⟨fn₂,hf₂,hl,_⟩ := hlen _ _ hf₁
  refine ⟨vs₂,h₂,(),(),fn₂,rfl,hf₂,by trivial,?_⟩
  intro hl₂
  have hl₁ := hvs.trans (hl₂.trans hl.symm)
  refine ⟨hl₁,?_⟩
  rintro ⟨⟩ _ call ret
  refine tsim_remember' (bijBody INV fns₁ fns₂) _ _ _ _ ?_ ?_
  · intro n' hn
    refine ⟨Ki,Ks,f,vs₁,vs₂,fn₁,fn₂,iprop(INV -∗ r₁),rf,rfl,rfl,rfl,hf₁,hf₂,rfl,rfl,
      hl₁,rfl,rfl,?_,?_⟩
    · iSatMono hsat
      dsimp only at hstat
      ihave ⟨hi,hk⟩ := hstat $$ hr
      iframe
    iSatClear
    intro m vi vs hi hs rf' b hm hs'
    refine tsim_mono _ _ _ _ _ _ (ret n' vi vs hi hs () () b () rf' hn ?_) hm
    refine ⟨[vi],hi,r₁,rfl,⟨BiEntails.rfl,hstat⟩,?_⟩
    iSatMono hs'
    iintro ⟨hb,hv,hi,hr,hrf⟩
    simp only [heap_of_event,vals_of_event,bigSepL2_cons.to_eq,bigSepL2_nil.to_eq]
    iframe
    iapply hr $$ hi
  iSatClear
  rintro n' hn loop ⟨ei,hi,⟨⟩,fi⟩ ⟨⟨c,⟨es,hs,⟨⟩,fs⟩⟩,⟨⟨pp,⟨⟩⟩,x⟩⟩ hb
  dsimp only [bijBody] at hb
  obtain ⟨Li,Ls,g,wi,ws,gi,gs,r,rf',rfl,hei,hes,hgi,hgs,rfl,rfl,hwi,rfl,rfl,hsat,hk⟩ := hb
  subst fi fs
  obtain ⟨gs',hg,hlg,_⟩ := hlen g gi hgi
  cases Option.some.inj (hgs.symm.trans hg)
  iSatStart hsat
  iintro ⟨hb,hv,hi,hr,hrf⟩
  ihave %hw := bigSepL2_length $$ hv
  iSatStop hsat
  refine hfn n' Li Ls g gi gs wi ws hi hs r rf' hgi hgs hwi (hw.symm.trans (hwi.trans hlg))
    ?_ ?_ hk
  · iSatMono hsat
    iframe
  iSatClear
  rintro m g' _ _ Ki' Ks' es₁ es₂ wi' ws' hi' hs' b r' rf'' ⟨rfl⟩ ⟨rfl⟩ hm hai has hsat hk'
  have ev (es : List RecExpr) (vs : List RecVal) (h : List.Forall₂ (fun e v => e = Val v) es vs) :
      es = vs.map Val := by
    induction h with
    | nil => rfl
    | cons h _ ih => simp only [List.map_cons,h,ih]
  rw [ev _ _ hai,ev _ _ has]
  cases hg : fns₁ !! g' with
  | some gi' =>
    tstep_both
    constructor
    case right => intro he; rw [he] at hg; contradiction
    rintro gi'' ⟨⟩ hgi' _
    cases Option.some.inj (hg.symm.trans hgi')
    obtain ⟨gs',hgs',hlen',_⟩ := hlen _ _ hg
    tstep_s
    refine .inl ⟨gs',(),hgs',by trivial,?_⟩
    intro hslen
    tend
    iSatStart hsat
    iintro ⟨hb,hv,hi,hr,hrf⟩
    ihave %hw' := bigSepL2_length $$ hv
    iSatStop hsat
    have hilen := hw'.trans (hslen.trans hlen'.symm)
    refine ⟨hilen,?_⟩
    apply loop _ _ _ hm
    intro k hkm
    refine ⟨Ki',Ks',g',wi',ws',gi',gs',r',rf'',rfl,rfl,rfl,hg,hgs',rfl,rfl,hilen,rfl,rfl,?_,?_⟩
    · iSatMono hsat
      iframe
    intro k' u v i s rf b hk₁ ht
    exact tsim_mono_to_true _ _ _ _ _ _ (hk' u v i s rf ht) (o_le.trans (o_le.S_S hk₁) hkm)
  | none =>
    have hg₂ : fns₂ !! g' = none := by
      have hu : g' ∉ (FiniteMap.dom_set fns₁ : GSet Ident) := by simp [mem_dom_set,hg]
      rw [hd] at hu
      simpa [mem_dom_set] using hu
    rw [← ev _ _ hai,← ev _ _ has]
    apply call m g' Ki' Ks' es₁ es₂ wi' ws' hi' hs' () () b () rf'' (o_le.trans hm hn) hg hg₂ hai has
    refine ⟨wi',hi',iprop(INV ∗ r'),rfl,⟨trivial,?_⟩,?_,?_⟩
    · dsimp only
      iintro ⟨hi,hr⟩
      isplitl [hi]
      · iexact hi
      iintro hi
      iframe
    · iSatMono hsat
      iintro ⟨hb,hv,hi,hr,hrf⟩
      simp only [vals_of_event,heap_of_event]
      iframe
    iSatClear
    rintro u i ⟨⟩ ⟨⟩ r₅ ⟨he,_⟩ vs s rf hs
    refine ⟨vs[0]?.getD default,s,(),rfl,?_⟩
    apply tsim_mono_b _ _ _ _ true
    apply hk'
    change (INV ∗ r') ⊣⊢ r₅ at he
    iSatMono hs
    rw [← he.to_eq]
    simp only [vals_of_event,heap_of_event]
    iintro ⟨⟨hi,hr⟩,⟨⟨hb,hv⟩,-⟩,hrf⟩
    icases bigSepL2_cons_inv_left.mp $$ hv with ⟨%v,%_,%hvs,hv,-⟩
    subst vs
    simp only [List.getElem?_cons_zero,Option.getD_some]
    iframe

end Simulation

section Properties

private def bijLinkInv (ips : SeqProductCase) (_ _ _ : Unit) (x₁ x₂ x : UPred heap_bijUR)
    (ics₁ ics₂ : List SeqProductCase) : Prop :=
  ics₁ = ics₂ ∧
    match ips with
    | none => x ⊣⊢ x₁ ∗ x₂
    | some SPLeft => x₁ = iprop(x ∗ x₂)
    | some SPRight => x₂ = iprop(x ∗ x₁)

@[rocq_alias dimsum.examples.rec_heap_bij.rec_heap_bij_combine]
theorem rec_heap_bij_combine (fns₁ fns₂ : GSet Ident) (m₁ m₂ : Module.{s,0} rec_event)
    (h₀₁ h₀₂ h₀ : Blocks) [VisNoAng m₁.m_trans] [VisNoAng m₂.m_trans]
    (hd : h₀₁ ##ₘ h₀₂) (he : h₀ = h₀₁ ∪ₘ h₀₂) :
    trefines (rec_link fns₁ fns₂ (rec_heap_bij h₀₁ m₁) (rec_heap_bij h₀₂ m₂))
      (rec_heap_bij h₀ (rec_link fns₁ fns₂ m₁ m₂)) := by
  subst h₀
  refine prepost_link.{0,0,0,0,0,s,0,0,0,0,0} bijLinkInv
    rec_heap_bij_pre rec_heap_bij_post rec_heap_bij_pre rec_heap_bij_post
    rec_heap_bij_pre rec_heap_bij_post (rec_link_filter fns₁ fns₂) (rec_link_filter fns₁ fns₂)
    m₁ m₂ () () (rec_heap_bij_init h₀₁) (rec_heap_bij_init h₀₂) (rec_heap_bij_init (h₀₁ ∪ₘ h₀₂))
    [] [] () ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro p cs e p' cs' e' ok hr
    cases e <;> simp only [rec_link_filter] at hr <;> grind
  · exact ⟨rfl,rec_heap_bij_init_union _ _ hd⟩
  · rintro ⟨⟩ ⟨⟩ ⟨⟩ x₁ x₂ x cs _ _ cs' e _ ⟨rfl,hx⟩ ⟨rfl,rfl,hr⟩ vs hs x' hsat
    refine ⟨rfl,vs,hs,event_set_vals_heap e vs hs,cs',iprop(x' ∗ x₂),true,?_,rfl,?_,fun _ => ⟨rfl,rfl⟩⟩
    · iSatMono hsat
      rw [hx.to_eq]
      iintro ⟨⟨ha,hb⟩,hy,hx⟩
      iframe
    exact ⟨rfl,rfl,by cases e <;> exact hr⟩

  · rintro ⟨⟩ ⟨⟩ ⟨⟩ x₁ x₂ x cs _ _ cs' e _ ⟨rfl,hx⟩ ⟨rfl,rfl,hr⟩ vs hs x' hsat
    refine ⟨rfl,vs,hs,event_set_vals_heap e vs hs,cs',iprop(x' ∗ x₁),true,?_,rfl,?_,fun _ => ⟨rfl,rfl⟩⟩
    · iSatMono hsat
      rw [hx.to_eq]
      iintro ⟨⟨ha,hb⟩,hy,hx⟩
      iframe
    exact ⟨rfl,rfl,by cases e <;> exact hr⟩
  · rintro ⟨⟩ ⟨⟩ ⟨⟩ _ x₂ x cs _ e _ ⟨rfl,rfl⟩ vs hi cs' _ x' hsat ⟨rfl,rfl,hr⟩
    refine ⟨rfl,vals_of_event e,heap_of_event e,cs',iprop(x ∗ x'),true,?_,?_,fun _ => ⟨rfl,rfl⟩⟩
    · iSatMono hsat
      simp only [heap_of_event_event_set_vals_heap]
      iintro ⟨hx,⟨⟨hb,hv⟩,-⟩,ha,hc⟩
      ihave %hlen := bigSepL2_length $$ hv
      rw [vals_of_event_event_set_vals_heap e vs hi hlen]
      iframe
    exact ⟨by cases e <;> rfl,rfl,by cases e <;> exact hr⟩
  · rintro ⟨⟩ ⟨⟩ ⟨⟩ _ x₂ x cs _ e _ ⟨rfl,rfl⟩ vs hi cs' _ x' hsat ⟨rfl,rfl,hr⟩
    refine ⟨e,cs',true,⟨rfl,rfl,?_⟩,rfl,rfl,vs,hi,iprop(x' ∗ x₂),?_,rfl,rfl,.rfl⟩
    · cases e <;> exact hr
    iSatMono hsat
    iintro ⟨hx,hy,ha,hc⟩
    iframe

  · rintro ⟨⟩ ⟨⟩ ⟨⟩ x₁ _ x cs _ e _ ⟨rfl,rfl⟩ vs hi cs' _ x' hsat ⟨rfl,rfl,hr⟩
    refine ⟨rfl,vals_of_event e,heap_of_event e,cs',iprop(x ∗ x'),true,?_,?_,fun _ => ⟨rfl,rfl⟩⟩
    · iSatMono hsat
      simp only [heap_of_event_event_set_vals_heap]
      iintro ⟨hx,⟨⟨hb,hv⟩,-⟩,ha,hc⟩
      ihave %hlen := bigSepL2_length $$ hv
      rw [vals_of_event_event_set_vals_heap e vs hi hlen]
      iframe
    exact ⟨by cases e <;> rfl,rfl,by cases e <;> exact hr⟩
  · rintro ⟨⟩ ⟨⟩ ⟨⟩ x₁ _ x cs _ e _ ⟨rfl,rfl⟩ vs hi cs' _ x' hsat ⟨rfl,rfl,hr⟩
    refine ⟨e,cs',true,⟨rfl,rfl,?_⟩,rfl,rfl,vs,hi,iprop(x₁ ∗ x'),?_,rfl,rfl,.rfl⟩
    · cases e <;> exact hr
    iSatMono hsat
    iintro ⟨hx,hy,ha,hc⟩
    iframe

@[rocq_alias dimsum.examples.rec_heap_bij.rec_heap_bij_sim_call_bind]
theorem rec_heap_bij_sim_call_bind (args : List RecExpr) (vs' ws' : List RecVal) (es ei : RecExpr)
    (Ks Ki : List ExprEctx) (vss vsi : GMap Ident RecVal) (vfi vfs : RecVal)
    (n : Ordinal.{s}) (b : Bool) (hi hs : HeapState) (fns₁ fns₂ : GMap Ident FnDef)
    (rf r INV : UPred heap_bijUR)
    [hfi : RecExprFill ei Ki (Call (Val vfi) (vs'.map Val ++ args.map (subst_map vsi)))]
    [hfs : RecExprFill es Ks (Call (Val vfs) (ws'.map Val ++ args.map (subst_map vss)))]
    (hsat : satisfiable iprop(heap_bij_inv hi hs ∗ ([∗map] _k ↦ vi;vs ∈ vsi;vss, val_in_bij vi vs) ∗
      ([∗list] _i ↦ v;w ∈ vs';ws', val_in_bij v w) ∗ val_in_bij vfi vfs ∗ INV ∗ r ∗ rf))
    (_hd : (FiniteMap.dom_set vss : GSet Ident) ⊆ FiniteMap.dom_set vsi)
    (hc : rec_heap_bij_call n fns₁ fns₂ INV)
    (hk : ∀ (vs ws : List RecVal) hi' hs' b' n' rf' f, n' ⊆ n →
      satisfiable iprop(heap_bij_inv hi' hs' ∗ ([∗map] _k ↦ vi;vs ∈ vsi;vss, val_in_bij vi vs) ∗
        ([∗list] _i ↦ v;w ∈ vs' ++ vs;ws' ++ ws, val_in_bij v w) ∗ INV ∗ r ∗ rf') →
      Rec (expr_fill Ki (Call (Val (ValFn f)) ((vs' ++ vs).map Val))) hi' () fns₁
        ⪯{rec_trans, rec_heap_bij_trans rec_trans, n', b'}
        ((SMProg,Rec (expr_fill Ks (Call (Val (ValFn f)) ((ws' ++ ws).map Val))) hs' () fns₂),
          ((PPInside,()),uPred_shrink rf')))
    (ha : ∀ e ∈ args, ∀ es ei hi hs (n : Ordinal.{s}) b Ki Ks r rf,
      RecExprFill es Ks (subst_map vss e) → RecExprFill ei Ki (subst_map vsi e) →
      rec_heap_bij_call n fns₁ fns₂ INV →
      satisfiable iprop(heap_bij_inv hi hs ∗ ([∗map] _k ↦ vi;vs ∈ vsi;vss, val_in_bij vi vs) ∗ INV ∗ r ∗ rf) →
      rec_heap_bij_return n fns₁ fns₂ Ki Ks r INV →
      Rec ei hi () fns₁ ⪯{rec_trans, rec_heap_bij_trans rec_trans, n, b}
        ((SMProg,Rec es hs () fns₂),((PPInside,()),uPred_shrink rf))) :
    Rec ei hi () fns₁ ⪯{rec_trans, rec_heap_bij_trans rec_trans, n, b}
      ((SMProg,Rec es hs () fns₂),((PPInside,()),uPred_shrink rf)) := by
  obtain ⟨rfl⟩ := hfi
  obtain ⟨rfl⟩ := hfs
  induction args generalizing n b vs' ws' hs hi rf with
  | nil =>
    specialize hk [] []
    simp only [List.map_nil,List.append_nil] at hk ⊢
    tstep_s
    rintro f rfl
    iSatStart hsat
    iintro ⟨hb,hm,hvs,hf,hi,hr,hrf⟩
    ihave %he := bijScalar _ _ (by intro a b e; cases e) $$ hf
    subst vfi
    iSatStop hs'
    apply hk hi hs b n rf f (o_le.refl _)
    iSatMono hs'
    iframe
  | cons e args ih =>
    let X := iprop(([∗map] _k ↦ vi;vs ∈ vsi;vss, val_in_bij vi vs) ∗ ([∗list] _i ↦ v;w ∈ vs';ws', val_in_bij v w) ∗
      val_in_bij vfi vfs ∗ r)
    refine ha e List.mem_cons_self _ _ hi hs n b _ _ X rf
      (rec_expr_fill_expr_fill _ Ks _ _ (he := rec_expr_fill_expr_fill _
        [CallCtx vfs ws' (args.map (subst_map vss))] _ _ (he := rec_expr_fill_end _)))
      (rec_expr_fill_expr_fill _ Ki _ _ (he := rec_expr_fill_expr_fill _
        [CallCtx vfi vs' (args.map (subst_map vsi))] _ _ (he := rec_expr_fill_end _))) hc ?_ ?_
    · iSatMono hsat
      iintro ⟨hb,#hm,#hvs,hf,hi,hr,hrf⟩
      unfold X
      iframe hb hm hvs hf hi hr hrf
    iSatClear
    intro n' v w hi' hs' rf' b' hn hs
    simp only [List.nil_append,List.cons_append,expr_fill_cons,expr_fill_item]
    have happ (xs : List RecVal) (x : RecVal) (l : List RecExpr) :
        xs.map Val ++ Val x :: l = (xs ++ [x]).map Val ++ l := by simp
    rw [happ,happ]
    refine ih (vs' ++ [v]) (ws' ++ [w]) n' b' hi' hs' rf' ?_
      (rec_heap_bij_call_mono n n' _ _ _ hc hn) ?_ (fun y hy => ha y (List.mem_cons_of_mem _ hy))
    · iSatMono hs
      unfold X
      iintro ⟨hb,hv,hi,⟨hm,hvs,hf,hr⟩,hrf⟩
      iframe
      iapply bigSepL2_nil.mpr
      itrivial
    intro vs ws hi'' hs'' b'' n'' rf'' f hn' hs
    simp only [List.append_assoc] at hs ⊢
    exact hk (v::vs) (w::ws) hi'' hs'' b'' n'' rf'' f (o_le.trans hn' hn) hs

end Properties

section Reflexivity

@[rocq_alias dimsum.examples.rec_heap_bij.rec_heap_bij_sim_refl_static]
theorem rec_heap_bij_sim_refl_static (INV : UPred heap_bijUR) (vss vsi : GMap Ident RecVal)
    (e es ei : RecExpr) (hi hs : HeapState) (n : Ordinal.{s}) (b : Bool) (Ki Ks : List ExprEctx)
    (fns₁ fns₂ : GMap Ident FnDef) (r rf : UPred heap_bijUR)
    [hfs : RecExprFill es Ks (subst_map vss e)] [hfi : RecExprFill ei Ki (subst_map vsi e)]
    (hd : (FiniteMap.dom_set vss : GSet Ident) ⊆ FiniteMap.dom_set vsi)
    (hc : rec_heap_bij_call n fns₁ fns₂ INV) (hk : rec_heap_bij_return n fns₁ fns₂ Ki Ks r INV)
    (ht : is_static_expr false e)
    (hsat : satisfiable iprop(heap_bij_inv hi hs ∗ ([∗map] _k ↦ vi;vs ∈ vsi;vss, val_in_bij vi vs) ∗ INV ∗ r ∗ rf)) :
    Rec ei hi () fns₁ ⪯{rec_trans, rec_heap_bij_trans rec_trans, n, b}
      ((SMProg,Rec es hs () fns₂),((PPInside,()),uPred_shrink rf)) := by
  induction e using expr_ind generalizing vss vsi es ei hi hs n b Ki Ks r rf
  all_goals obtain ⟨rfl⟩ := hfs; obtain ⟨rfl⟩ := hfi
  case alloc | free | ret | wait => cases ht
  case var x =>
    simp only [subst_map]
    cases he : vss !! x with
    | none => tstep_s
    | some v =>
      obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp
        (mem_dom_set.mp (hd x (mem_dom_set.mpr (Option.isSome_of_eq_some he))))
      rw [hw]
      apply hk _ _ _ _ _ _ b (o_le.refl _)
      iSatMono hsat
      iintro ⟨hb,hm,hi,hr,hrf⟩
      iframe hb hi hr hrf
      iapply bigSepM2_lookup hw he $$ hm
  case val v =>
    simp only [subst_map]
    apply hk _ _ _ _ _ _ b (o_le.refl _)
    iSatMono hsat
    iintro ⟨hb,-,hi,hr,hrf⟩
    iframe
    cases v <;> try cases ht
    all_goals simp only [val_in_bij]; ipureintro; trivial
  case bin e₁ op e₂ ih₁ ih₂ =>
    simp only [is_static_expr,Bool.and_eq_true] at ht
    simp only [subst_map]
    refine ih₁ vss vsi _ _ hi hs n b _ _
      iprop(([∗map] _k ↦ vi;vs ∈ vsi;vss, val_in_bij vi vs) ∗ r) rf hd hc ?_ ht.1 ?_
    case refine_2 =>
      iSatMono hsat
      iintro ⟨hb,#hm,hi,hr,hrf⟩
      iframe hb hm hi hr hrf
    iSatClear
    intro n' vi vs hi' hs' rf' b' hn hs
    simp only [List.nil_append,List.cons_append,expr_fill_cons,expr_fill_item]
    refine ih₂ vss vsi _ _ hi' hs' n' b' _ _
      iprop(([∗map] _k ↦ vi;vs ∈ vsi;vss, val_in_bij vi vs) ∗ val_in_bij vi vs ∗ r)
      rf' hd (rec_heap_bij_call_mono _ _ _ _ _ hc hn) ?_ ht.2 ?_
    case refine_2 =>
      iSatMono hs
      iintro ⟨hb,#hv,hi,⟨#hm,hr⟩,hrf⟩
      iframe hb hm hv hi hr hrf
    iSatClear
    intro n'' wi ws hi'' hs'' rf'' b'' hn' hs
    simp only [List.nil_append,List.cons_append,expr_fill_cons,expr_fill_item]
    tstep_s
    intro w hw
    iSatStart hs
    iintro ⟨hb,hw',hi,⟨-,hv,hr⟩,hrf⟩
    ihave ⟨%u,%hu,hu'⟩ := eval_binop_bij op vs ws vi wi w hw $$ hv hw'
    iSatStop hs'
    tstep_i
    refine ⟨u,hu,?_⟩
    apply hk _ _ _ _ _ _ _ (o_le.trans hn' hn)
    iSatMono hs'
    iframe

  case load e ih =>
    simp only [is_static_expr] at ht
    simp only [subst_map]
    refine ih vss vsi _ _ hi hs n b _ _
      iprop(([∗map] _k ↦ vi;vs ∈ vsi;vss, val_in_bij vi vs) ∗ r) rf hd hc ?_ ht ?_
    case refine_2 =>
      iSatMono hsat
      iintro ⟨hb,#hm,hi,hr,hrf⟩
      iframe hb hm hi hr hrf
    iSatClear
    intro n' vi vs hi' hs' rf' b' hn hs
    simp only [List.nil_append,List.cons_append,expr_fill_cons,expr_fill_item]
    tstep_s
    rintro l ⟨⟩ v' rfl hl
    iSatStart hs
    iintro ⟨hb,hv,hi,⟨-,hr⟩,hrf⟩
    cases vi <;> try (simp only [val_in_bij]; icases hv with %h; contradiction)
    rename_i li t
    rw [show val_in_bij (ValLoc li t) (ValLoc l ()) = loc_in_bij li l from rfl]
    ihave ⟨%w,%hw,#hw'⟩ := heap_bij_inv_lookup hi' hs' li l v' hl $$ hb hv
    iSatStop hs'
    tstep_i
    refine ⟨w,hw,?_⟩
    apply hk _ _ _ _ _ _ _ hn
    iSatMono hs'
    iframe hb hi hr hrf hw'
  case store e₁ e₂ ih₁ ih₂ =>
    simp only [is_static_expr,Bool.and_eq_true] at ht
    simp only [subst_map]
    refine ih₁ vss vsi _ _ hi hs n b _ _
      iprop(([∗map] _k ↦ vi;vs ∈ vsi;vss, val_in_bij vi vs) ∗ r) rf hd hc ?_ ht.1 ?_
    case refine_2 =>
      iSatMono hsat
      iintro ⟨hb,#hm,hi,hr,hrf⟩
      iframe hb hm hi hr hrf
    iSatClear
    intro n' vi vs hi' hs' rf' b' hn hs
    simp only [List.nil_append,List.cons_append,expr_fill_cons,expr_fill_item]
    refine ih₂ vss vsi _ _ hi' hs' n' b' _ _
      iprop(([∗map] _k ↦ vi;vs ∈ vsi;vss, val_in_bij vi vs) ∗ val_in_bij vi vs ∗ r)
      rf' hd (rec_heap_bij_call_mono _ _ _ _ _ hc hn) ?_ ht.2 ?_
    case refine_2 =>
      iSatMono hs
      iintro ⟨hb,#hv,hi,⟨#hm,hr⟩,hrf⟩
      iframe hb hm hv hi hr hrf
    iSatClear
    intro n'' wi ws hi'' hs'' rf'' b'' hn' hs
    simp only [List.nil_append,List.cons_append,expr_fill_cons,expr_fill_item]
    tstep_s
    rintro l ⟨⟩ rfl hl
    iSatStart hs
    iintro ⟨hb,#hw,hi,⟨-,hv,hr⟩,hrf⟩
    cases vi <;> try (simp only [val_in_bij]; icases hv with %h; contradiction)
    rename_i li t
    rw [show val_in_bij (ValLoc li t) (ValLoc l ()) = loc_in_bij li l from rfl]
    ihave %ha := heap_bij_inv_alive hi'' hs'' li l hl $$ hb hv
    ihave hb := heap_bij_inv_update hi'' hs'' li l wi ws $$ hb hv hw
    iSatStop hs'
    tstep_i
    refine ⟨ha,?_⟩
    apply hk _ _ _ _ _ _ _ (o_le.trans hn' hn)
    iSatMono hs'
    iframe hb hi hr hrf hw
  case cond e e₁ e₂ ih ih₁ ih₂ =>
    simp only [is_static_expr,Bool.and_eq_true] at ht
    simp only [subst_map]
    refine ih vss vsi _ _ hi hs n b _ _
      iprop(([∗map] _k ↦ vi;vs ∈ vsi;vss, val_in_bij vi vs) ∗ r) rf hd hc ?_ ht.1.1 ?_
    case refine_2 =>
      iSatMono hsat
      iintro ⟨hb,#hm,hi,hr,hrf⟩
      iframe hb hm hi hr hrf
    iSatClear
    intro n' vi vs hi' hs' rf' b' hn hs
    simp only [List.nil_append,List.cons_append,expr_fill_cons,expr_fill_item]
    tstep_s
    rintro cond rfl
    iSatStart hs
    iintro ⟨hb,hv,hi,⟨hm,hr⟩,hrf⟩
    ihave %he := bijScalar _ _ (by intro a b e; cases e) $$ hv
    subst vi
    iSatStop hsok
    tstep_i
    cases cond <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    · refine ih₂ vss vsi _ _ hi' hs' n' true Ki Ks r rf' hd (rec_heap_bij_call_mono _ _ _ _ _ hc hn)
        (rec_heap_bij_return_mono _ _ _ _ _ _ _ _ hk hn) ht.2 ?_
      iSatMono hsok
      iframe
    refine ih₁ vss vsi _ _ hi' hs' n' true Ki Ks r rf' hd (rec_heap_bij_call_mono _ _ _ _ _ hc hn)
      (rec_heap_bij_return_mono _ _ _ _ _ _ _ _ hk hn) ht.1.2 ?_
    iSatMono hsok
    iframe
  case letE x e₁ e₂ ih₁ ih₂ =>
    simp only [is_static_expr,Bool.and_eq_true] at ht
    simp only [subst_map]
    refine ih₁ vss vsi _ _ hi hs n b _ _
      iprop(([∗map] _k ↦ vi;vs ∈ vsi;vss, val_in_bij vi vs) ∗ r) rf hd hc ?_ ht.1 ?_
    case refine_2 =>
      iSatMono hsat
      iintro ⟨hb,#hm,hi,hr,hrf⟩
      iframe hb hm hi hr hrf
    iSatClear
    intro n' vi vs hi' hs' rf' b' hn hs
    simp only [List.nil_append,List.cons_append,expr_fill_cons,expr_fill_item]
    tstep_s
    tstep_i
    rw [← subst_subst_map_delete,← subst_subst_map_delete]
    refine ih₂ (<[x := vs]>vss) (<[x := vi]>vsi) _ _ hi' hs' n' true Ki Ks r rf' ?_
      (rec_heap_bij_call_mono _ _ _ _ _ hc hn) (rec_heap_bij_return_mono _ _ _ _ _ _ _ _ hk hn) ht.2 ?_
    · intro y hy
      rw [mem_dom_set,get?_insert_isSome] at hy ⊢
      exact hy.imp_right fun h => ⟨h.1,mem_dom_set.mp (hd y (mem_dom_set.mpr h.2))⟩
    iSatMono hs
    iintro ⟨hb,hv,hi,⟨hm,hr⟩,hrf⟩
    iframe hb hi hr hrf
    iapply bigSepM2_insert_elim (Φ := fun _ => val_in_bij) (i := x) $$ hv hm

  case call e args ih ihargs =>
    simp only [is_static_expr,is_static_expr_allArgs,List.all_eq_true,Bool.and_eq_true] at ht
    simp only [subst_map,subst_map_mapArgs]
    refine ih vss vsi _ _ hi hs n b _ _
      iprop(([∗map] _k ↦ vi;vs ∈ vsi;vss, val_in_bij vi vs) ∗ r) rf hd hc ?_ ht.1 ?_
    case refine_2 =>
      iSatMono hsat
      iintro ⟨hb,#hm,hi,hr,hrf⟩
      iframe hb hm hi hr hrf
    iSatClear
    intro n' vi vs hi' hs' rf' b' hn hs
    simp only [List.nil_append,List.cons_append,expr_fill_cons,expr_fill_item]
    refine @rec_heap_bij_sim_call_bind args [] [] _ _ Ks Ki vss vsi vi vs n' b' hi' hs'
      fns₁ fns₂ rf' r INV (rec_expr_fill_expr_fill _ Ki _ _ (he := rec_expr_fill_end _))
      (rec_expr_fill_expr_fill _ Ks _ _ (he := rec_expr_fill_end _)) ?_ hd (rec_heap_bij_call_mono _ _ _ _ _ hc hn) ?_ ?_
    · iSatMono hs
      iintro ⟨hb,hv,hi,⟨hm,hr⟩,hrf⟩
      simp only [bigSepL2_nil.to_eq]
      iframe
    · iSatClear
      intro vs ws hi'' hs'' b'' n'' rf'' f hn' hsat
      simp only [List.nil_append] at hsat ⊢
      have hall (xs : List RecVal) : List.Forall₂ (fun e v => e = Val v) (xs.map Val) xs := by
        induction xs with
        | nil => exact .nil
        | cons _ _ ih => exact .cons rfl ih
      refine hc n'' f _ _ Ki Ks (vs.map Val) (ws.map Val) vs ws hi'' hs'' b'' r rf''
        inferInstance inferInstance (o_le.trans hn' hn) (hall vs) (hall ws) ?_ ?_
      · iSatMono hsat
        iintro ⟨hb,-,hv,hi,hr,hrf⟩
        iframe
      intro u v i s rf hs
      exact hk _ _ _ _ _ _ true (o_le.trans hn' hn) hs
    intro x hx es ei hi hs n b Ki Ks r rf hfs hfi hc hs' hk
    exact @ihargs x hx vss vsi es ei hi hs n b Ki Ks r rf hfs hfi hd hc hk (ht.2 x hx) hs'

end Reflexivity

section ReflexiveWrapper

private theorem localsVal (li ls : List Loc) (ti ts : List label)
    (hi : li.length = ti.length) (hs : ls.length = ts.length) (he : li.length = ls.length) :
    ([∗list] _k ↦ i;s ∈ li;ls, loc_in_bij i s) ⊢
      [∗list] _k ↦ i;s ∈ List.zipWith ValLoc li ti;List.zipWith ValLoc ls ts, val_in_bij i s := by
  rw [(bigSepL2_forall (fun _ _ _ => inferInstance)).to_eq,
    (bigSepL2_forall (fun _ _ _ => inferInstance)).to_eq]
  iintro h
  isplit
  · ipureintro
    simp only [List.length_zipWith]
    omega
  iintro %k %x %y %hx %hy
  icases h with ⟨-,hh⟩
  rw [List.getElem?_zipWith] at hx hy
  split at hx <;> try contradiction
  split at hy <;> try contradiction
  cases hx
  cases hy
  simp only [val_in_bij]
  iapply hh $$ %k %_ %_ %_ %_ <;> assumption

private theorem staticVal (ls : List Loc) (ts : List label) (he : ls.length = ts.length) :
    ([∗list] l ∈ ls, loc_in_bij l l) ⊢
      [∗list] _k ↦ i;s ∈ List.zipWith ValLoc ls ts;List.zipWith ValLoc ls ts, val_in_bij i s := by
  iintro h
  iapply bigSepL_sepL2_diag
  rw [(big_sepL_zip_with_same_length _ _ _ _ he).to_eq]
  simp only [val_in_bij]
  iapply bigSepL2_const_sepL_left.mpr
  isplit
  · ipureintro
    exact he
  iexact h

@[rocq_alias dimsum.examples.rec_heap_bij.rec_heap_bij_refl]
theorem rec_heap_bij_refl (fns : GMap Ident FnDef) :
    trefines (rec_mod.{s} fns) (rec_heap_bij (fds_init_heap (PartialMap.map fd_static_vars fns)) (rec_mod fns)) := by
  let INV := iprop([∗map] f ↦ fn ∈ fns, [∗list] l ∈ static_locs f fn.fd_static_vars, loc_in_bij l l)
  refine rec_heap_bij_proof INV fns fns _ rfl (fun _ _ hf => ⟨_,hf,rfl,rfl⟩) ?_ ?_
  · intro hi hs
    iintro hinit hb
    imod heap_bij_inv_share_inits _ _ _ $$ hb hinit with ⟨hs,hb⟩
    imodintro
    unfold INV
    rw [IrisAdapter.bigSepM_fmap]
    iframe
  intro n Ki Ks f fn fn' vs ws hi hs r rf hf hf' hv hw hsat hc hk
  cases Option.some.inj (hf.symm.trans hf')
  rw [subst_l_subst_map _ _ _ hv.symm,subst_l_subst_map _ _ _ hw.symm]
  tstep_s
  let sizes := fn.fd_vars.map Prod.snd
  let ls := heap_fresh_list sizes ∅ hs
  obtain ⟨hs',as'⟩ := heap_alloc_list_fresh sizes ∅ hs
  obtain ⟨ts,⟨⟩,hls⟩ := label_state_alloc_list_inhabited sizes ls ()
    (heap_alloc_list_length _ ls _ _ as')
  refine ⟨ls,ts,hs',(),as',hls,?_⟩
  intro hp
  tstep_i
  rintro li ti hi' ⟨⟩ ai hli
  refine ⟨hp,?_⟩
  have hsn : sizes.length = ls.length := heap_alloc_list_length _ ls _ _ as'
  have hin : sizes.length = li.length := heap_alloc_list_length _ _ _ _ ai
  have hst : sizes.length = ts.length := label_state_alloc_list_length _ _ _ _ _ hls hsn
  have hit : sizes.length = ti.length := label_state_alloc_list_length _ _ _ _ _ hli hin
  have hsl : (static_locs f fn.fd_static_vars).length =
      (static_labels f (fn.fd_static_vars.map Prod.snd) ()).length := by
    rw [static_locs,List.length_map,static_provs_length,static_labels_length,List.length_map]
  have hsize : sizes.length = fn.fd_vars.length := List.length_map _
  have hsta : (static_locs f fn.fd_static_vars).length = fn.fd_static_vars.length := by
    rw [static_locs,List.length_map,static_provs_length]
  simp only [subst_static,List.nil_append]
  simp (disch := first | omega | simp only [List.length_map,List.length_zipWith]; omega) only
    [subst_l_subst_map,← subst_map_subst_map]
  refine @rec_heap_bij_sim_refl_static INV _ _ fn.fd_body _ _ hi' hs' n true
    _ _ fns fns
    iprop(([∗list] _k ↦ i;s ∈ li;ls, loc_in_bij i s) ∗ r) rf
    (rec_expr_fill_expr_fill _ Ks _ _ (he := rec_expr_fill_FreeA _ _ _ _ (he := rec_expr_fill_end _)))
    (rec_expr_fill_expr_fill _ Ki _ _ (he := rec_expr_fill_FreeA _ _ _ _ (he := rec_expr_fill_end _)))
    ?_ hc ?_ fn.fd_static ?_
  · simp (disch := first | omega | simp only [List.length_map,List.length_zipWith]; omega) only
      [dom_union_L,dom_list_to_map_L,List.map_fst_zip]
    exact fun _ h => h
  · iSatClear
    intro n' u v i s rf' b hn hsat
    simp only [List.nil_append,List.cons_append,expr_fill_cons,expr_fill_item]
    tstep_s
    rintro s' ⟨⟩ hfree _
    tstep_i
    iSatStart hsat
    iintro ⟨hb,hv,hi,⟨hl,hr⟩,hrf⟩
    ihave ⟨%i',%hf',hb⟩ := heap_bij_inv_free_list i s s' (li.zip sizes) (ls.zip sizes) li ls
      hfree (by rw [List.map_snd_zip (Nat.le_of_eq hin),List.map_snd_zip (Nat.le_of_eq hsn)])
      (List.map_fst_zip (Nat.le_of_eq hin.symm)).symm (List.map_fst_zip (Nat.le_of_eq hsn.symm)).symm $$ hb hl
    iSatStop hsok
    refine ⟨i',(),hf',by trivial,?_⟩
    apply hk _ _ _ _ _ _ _ hn
    iSatMono hsok
    iframe
  iSatMonoBupd hsat
  iintro ⟨hb,hvs,#hi,hr,hrf⟩
  imod heap_bij_inv_alloc_list hi hi' hs hs' li ls sizes ai as' $$ hb with ⟨hb,#hl⟩
  imodintro
  simp only [← list_to_map_app]
  iframe hb hi hl hr hrf
  iapply big_sepM2_list_to_map_2 _ _ val_in_bij inferInstance _
  · simp (disch := first | omega | simp only [List.length_map,List.length_zipWith]; omega) only
      [List.map_append,List.map_fst_zip]
  simp (disch := first | omega | simp only [List.length_map,List.length_zipWith]; omega) only
    [List.map_append,List.map_snd_zip]
  rw [List.append_assoc,List.append_assoc]
  iapply bigSepL2_app_wand $$ hvs []
  iapply bigSepL2_app_wand $$ [] []
  · iapply staticVal _ _ hsl
    unfold INV
    iapply bigSepM_lookup hf $$ hi
  iapply localsVal li ls ti ts (hin.symm.trans hit) (hsn.symm.trans hst)
    (hin.symm.trans hsn) $$ hl

end ReflexiveWrapper

section Adequacy

private def bijClosed (hinit : Blocks) (h : HeapState)
    (m : Module.{s,0} rec_event) (_ : Ordinal.{s})
    (x : (rec_closed h (rec_heap_bij hinit m)).m_trans.m_state)
    (y : (rec_closed h m).m_trans.m_state) : Prop :=
  ∃ rr, x.1.2.2.2 = uPred_shrink rr ∧ x.1.2.1.2 = y.1.2 ∧ x.2 = y.2 ∧
    ((x.2 = RCStart h ∧ x.1.2.1.1 = SMFilter ∧ x.1.2.2.1.1 = PPOutside ∧ x.1.1 = y.1.1 ∧
      y.1.1 = SMFilter ∧ rr = rec_heap_bij_init hinit) ∨
     (((∃ e, x.1.2.1.1 = SMProgRecv e ∧ y.1.1 = SMProgRecv e) ∨
       (x.1.2.1.1 = SMProg ∧ y.1.1 = SMProg)) ∧
       x.1.1 = SMProg ∧ x.2 = RCRunning ∧ x.1.2.2.1.1 = PPInside))

@[rocq_alias dimsum.examples.rec_heap_bij.rec_heap_bij_rec_closed]
theorem rec_heap_bij_rec_closed (hinit bs : Blocks) (m : Module.{s,0} rec_event)
    (hh : PartialMap.submap hinit bs) :
    let h := heap_from_blocks bs
    trefines (rec_closed h (rec_heap_bij hinit m)) (rec_closed h m) := by
  intro h
  apply tsim_implies_trefines
  intro n
  refine tsim_remember (bijClosed hinit h m) _ _ _ _ ?_ (fun _ _ _ _ _ h => h) ?_
  · exact ⟨_,rfl,rfl,rfl,.inl ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
  rintro n' _ loop ⟨⟨c₁,⟨⟨cf,s₁⟩,⟨⟨pp,⟨⟩⟩,x⟩⟩⟩,t₁⟩ ⟨⟨c₂,s₂⟩,t₂⟩ hb
  dsimp only [bijClosed] at hb
  obtain ⟨rr,rfl,rfl,rfl,hb⟩ := hb
  simp only [rec_closed,rec_closed_filter,seq_map_mod,rec_heap_bij]
  rcases hb with ⟨rfl,rfl,rfl,he,rfl,rfl⟩|⟨hr,rfl,rfl,rfl⟩
  · subst c₁
    tstep_i
    apply steps_impl_step_end
    intro ev Q hstep
    cases hstep
    rename_i f vs
    refine ⟨_,rfl,?_⟩
    tstep_s
    refine ⟨some (SMEEmit (ERCStart f vs)),rfl,?_⟩
    apply steps_spec_step_end _ _ _ _ _ RCStartS
    rintro _ rfl
    tstep_i
    apply steps_impl_step_end
    intro ev Q hstep
    cases hstep
    refine ⟨_,rfl,?_⟩
    tstep_s
    refine ⟨some (SMEReturn (¿ERCall f (vs.map ValNum) h ())),?_⟩
    apply steps_spec_step_end _ _ _ _ _ RCRecvStartS
    rintro _ rfl
    tstep_i
    intro ev he
    cases he
    tstep_i
    simp only [rec_heap_bij_pre,pp_to_ex,heap_of_event,vals_of_event,event_set_vals_heap]
    refine ⟨vs.map ValNum,h,iprop(True),?_,?_⟩
    · refine satisfiable_mono _ _ (heap_bij_inv_init bs) ?_
      unfold rec_heap_bij_init
      iintro ⟨hb,hi,hs⟩
      iframe hb
      isplitl [hi hs]
      · isplitl [hi]
        · iapply bigSepM_subseteq hh $$ hi
        iapply bigSepM_subseteq hh $$ hs
      simp only [(bigSepL2_map_left _).to_eq,(bigSepL2_map_right _).to_eq]
      iapply bigSepL2_intro
      isplit
      · ipureintro
        rfl
      imodintro
      iintro %k %x %y %hx %hy
      obtain rfl := Option.some.inj (hx.symm.trans hy)
      simp only [val_in_bij]
      ipureintro
      trivial
    apply loop _ _ _ (o_le.refl _)
    exact ⟨_,rfl,rfl,rfl,.inr ⟨.inl ⟨_,rfl,rfl⟩,rfl,rfl,rfl⟩⟩
  rcases hr with ⟨e,rfl,rfl⟩|⟨rfl,rfl⟩
  · tstep_both
    apply steps_impl_step_end
    intro ev Q hstep
    cases ev with
    | some e' =>
      rintro rfl
      tstep_s
      refine ⟨some e,rfl,?_⟩
      apply steps_spec_step_end _ _ _ _ _ hstep
      intro y hy
      tend
      refine ⟨y,hy,?_⟩
      apply loop _ _ _ (o_le.refl _)
      exact ⟨_,rfl,rfl,rfl,.inr ⟨.inr ⟨rfl,rfl⟩,rfl,rfl,rfl⟩⟩
    | none =>
      tstep_s
      refine ⟨none,?_⟩
      apply steps_spec_step_end _ _ _ _ _ hstep
      intro y hy
      tend
      refine ⟨y,hy,?_⟩
      apply loop _ _ _ (o_le.refl _)
      exact ⟨_,rfl,rfl,rfl,.inr ⟨.inl ⟨_,rfl,rfl⟩,rfl,rfl,rfl⟩⟩
  tstep_both
  apply steps_impl_step_end
  intro ev Q hstep
  tstep_s
  refine ⟨ev,?_⟩
  apply steps_spec_step_end _ _ _ _ _ hstep
  intro y hy
  cases ev with
  | none =>
    tend
    refine ⟨y,hy,?_⟩
    apply loop _ _ _ (o_le.refl _)
    exact ⟨_,rfl,rfl,rfl,.inr ⟨.inr ⟨rfl,rfl⟩,rfl,rfl,rfl⟩⟩
  | some e =>
    tend
    refine ⟨y,hy,?_⟩
    tstep_i
    intro hd
    simp only [rec_heap_bij_post,pp_to_all]
    intro vs hi r hs
    tstep_both
    apply steps_impl_step_end
    obtain ⟨d,e⟩ := e
    change d = _ at hd
    subst d
    intro ev R hclosed
    cases hclosed <;> intro he
    · cases e <;> simp only [event_set_vals_heap] at he <;> cases he
      rename_i f t w g
      tstep_s
      refine ⟨some (SMERecv (Outgoing,ERCall f w g t)),rfl,?_⟩
      apply steps_spec_step_end _ _ _ _ _ RCRunningS
      rintro _ rfl
      tend
      refine ⟨_,rfl,?_⟩
      tstep_both
      apply steps_impl_step_end
      intro ev Q hstep
      cases hstep
      tstep_s
      refine ⟨none,?_⟩
      apply steps_spec_step_end _ _ _ _ _ RCRecvCall1S
      rintro _ ⟨zs,rfl,rfl⟩
      tend
      simp only [heap_of_event,vals_of_event] at hs
      iSatStart hs
      iintro ⟨hr,⟨⟨hb,hv⟩,-⟩,hrr⟩
      ihave %hev := big_sepL2_ValNum_inv_r _ _ $$ hv
      subst vs
      iSatStop hsat
      refine ⟨_,⟨zs,rfl,rfl⟩,?_⟩
      tstep_i
      apply steps_impl_step_end
      intro ev R hc
      cases hc
      rename_i rv
      refine ⟨_,rfl,?_⟩
      tstep_s
      refine ⟨some (SMEEmit (ERCCall f zs rv)),rfl,?_⟩
      apply steps_spec_step_end _ _ _ _ _ RCRecvCall2S
      rintro _ rfl
      tstep_i
      apply steps_impl_step_end
      intro ev R hc
      cases hc
      refine ⟨_,rfl,?_⟩
      tstep_s
      refine ⟨some (SMEReturn (¿ERReturn (ValNum rv) g ())),?_⟩
      apply steps_spec_step_end _ _ _ _ _ RCRecvRetS
      rintro _ rfl
      tstep_i
      intro ev he
      cases he
      tstep_i
      simp only [rec_heap_bij_pre,pp_to_ex,heap_of_event,vals_of_event,event_set_vals_heap]
      refine ⟨[ValNum rv],g,iprop(True),?_,?_⟩
      · iSatMono hsat
        iframe
        rw [bigSepL2_cons.to_eq,bigSepL2_nil.to_eq]
        isplit
        · simp only [val_in_bij]
          ipureintro
          trivial
        itrivial
      apply loop _ _ _ (o_le.refl _)
      exact ⟨_,rfl,rfl,rfl,.inr ⟨.inl ⟨_,rfl,rfl⟩,rfl,rfl,rfl⟩⟩
    cases e <;> simp only [event_set_vals_heap] at he <;> cases he
    rename_i t v g
    tstep_s
    refine ⟨some (SMERecv (Outgoing,ERReturn v g t)),rfl,?_⟩
    apply steps_spec_step_end _ _ _ _ _ RCRunningEndS
    rintro _ rfl
    tstep_s
    refine ⟨none,?_⟩
    apply steps_spec_step_end _ _ _ _ _ RCRecvEnd1EndS
    rintro _ ⟨z,rfl,rfl⟩
    simp only [heap_of_event,vals_of_event] at hs
    iSatStart hs
    iintro ⟨-,⟨⟨-,hv⟩,-⟩,-⟩
    have hnum := big_sepL2_ValNum_inv_r vs [z]
    simp only [List.map_cons,List.map_nil] at hnum
    ihave %hev := hnum $$ hv
    subst vs
    iSatStop
    tend
    refine ⟨_,rfl,?_⟩
    tstep_i
    apply steps_impl_step_end
    intro ev R hc
    cases hc
    refine ⟨_,⟨z,rfl,rfl⟩,?_⟩
    tstep_i
    apply steps_impl_step_end
    intro ev R hc
    cases hc
    refine ⟨_,rfl,?_⟩
    tstep_s
    refine ⟨some (SMEEmit (ERCEnd (ValNum z))),rfl,?_⟩
    apply steps_spec_step_end _ _ _ _ _ RCEndS
    rintro _ rfl
    tstep_i
    apply steps_impl_step_end
    intro ev R hc
    cases hc

@[rocq_alias dimsum.examples.rec_heap_bij.rec_heap_bij_trefines_implies_ctx_refines]
theorem rec_heap_bij_trefines_implies_ctx_refines (fnsi fnss : GMap Ident FnDef)
    (hdom : (FiniteMap.dom_set fnsi : GSet Ident) = FiniteMap.dom_set fnss)
    (hst : PartialMap.map fd_static_vars fnsi = PartialMap.map fd_static_vars fnss)
    (href : trefines (rec_mod.{s} fnsi)
      (rec_heap_bij (fds_init_heap (PartialMap.map fd_static_vars fnss)) (rec_mod fnss))) :
    rec_ctx_refines.{s} fnsi fnss := by
  intro c _
  have trim (m : GMap Ident FnDef) : m ∪ₘ c = m ∪ₘ (PartialMap.difference c m) := map_difference_union_r m c
  have maps (m d : GMap Ident FnDef) :
      PartialMap.map fd_static_vars (m ∪ₘ d) =
        PartialMap.map fd_static_vars m ∪ₘ PartialMap.map fd_static_vars d := LawfulPartialMap.map_union
  have he : PartialMap.difference c fnsi = PartialMap.difference c fnss := map_difference_eq_dom_L c fnsi fnss hdom
  unfold rec_syn_link
  rw [trim fnsi,trim fnss,maps,maps,hst,congrArg (PartialMap.map fd_static_vars) he]
  refine trefines.trans ?_ (rec_heap_bij_rec_closed _ _ _ (fun _ _ hx => hx))
  apply seq_map_mod_trefines
  refine trefines.trans (rec_syn_link_refines_link _ _ (map_disjoint_difference_r' fnsi c)) ?_
  rw [hdom,he]
  refine trefines.trans (rec_link_trefines _ _ _ _ _ _ href (rec_heap_bij_refl _)) ?_
  have hd := disjoint_map (f := fd_static_vars) (g := fd_static_vars) (map_disjoint_difference_r' fnss c)
  refine trefines.trans (rec_heap_bij_combine _ _ _ _ _ _ _ (fds_init_heap_disj _ _ hd)
    (fds_init_heap_union _ _ hd)) ?_
  exact rec_heap_bij_trefines _ _ _ (rec_link_refines_syn_link _ _ (map_disjoint_difference_r' fnss c))

end Adequacy

/-! ## Removing a temporary across an external call (2024–2090) -/

namespace rec_heap_bij_example

@[rocq_alias dimsum.examples.rec_heap_bij.rec_heap_bij_example.bij_alloc]
def bij_alloc : FnDef :=
  ⟨[],[],[(ι"tmp",1)],LetE ι"_" (Store (Var ι"tmp") (Val (ValNum 1)))
     (LetE ι"_" (Call (Val (ValFn ι"ext")) []) (Load (Var ι"tmp"))),rfl⟩

@[rocq_alias dimsum.examples.rec_heap_bij.rec_heap_bij_example.bij_alloc_opt]
def bij_alloc_opt : FnDef :=
  ⟨[],[],[],LetE ι"_" (Call (Val (ValFn ι"ext")) []) (Val (ValNum 1)),rfl⟩

@[rocq_alias dimsum.examples.rec_heap_bij.rec_heap_bij_example.bij_alloc_opt_refines]
theorem bij_alloc_opt_refines :
    trefines (rec_mod.{s} (<[ι"f" := bij_alloc_opt]>∅))
      (rec_heap_bij ∅ (rec_mod (<[ι"f" := bij_alloc]>∅))) := by
  apply rec_heap_bij_proof iprop(True)
  · rw [dom_insert_L,dom_insert_L]
  · intro f fn hf
    simp only [get?_insert_some_iff,get?_empty,reduceCtorEq,_root_.and_false,_root_.or_false] at hf
    obtain ⟨rfl,rfl⟩ := hf
    exact ⟨_,get?_insert_eq rfl,rfl,rfl⟩
  · intro hi hs
    iintro - hb
    imodintro
    iframe
  intro n Ki Ks f fi fs vi vs hi hs r rf hfi hfs hvi hvs hsat hc hr
  simp only [get?_insert_some_iff,get?_empty,reduceCtorEq,_root_.and_false,_root_.or_false] at hfi hfs
  obtain ⟨rfl,rfl⟩ := hfi
  obtain ⟨_,rfl⟩ := hfs
  obtain rfl := List.length_eq_zero_iff.mp (show vi.length = 0 from hvi)
  obtain rfl := List.length_eq_zero_iff.mp (show vs.length = 0 from hvs)
  let l := heap_fresh ∅ hs
  have hf := heap_fresh_is_fresh ∅ hs
  tstep_s
  refine ⟨[l],[()],heap_alloc hs l 1,(),⟨l,[],rfl,hf,rfl,rfl⟩,
    label_state_alloc_list_default [1] [l],?_⟩
  intro _
  tstep_i
  rintro ls ts h' ⟨⟩ ⟨rfl,rfl⟩ ht
  refine ⟨by simp [bij_alloc_opt],?_⟩
  simp (disch := decide) only [bij_alloc,bij_alloc_opt,List.nil_append,List.map_nil,List.map_cons,
    List.zip_cons_cons,List.zip_nil_left,List.zipWith_cons_cons,List.zipWith_nil_left,
    subst_l,subst_static,subst,subst_mapArgs,ite_eq_left]
  tstep_s
  rintro l' ⟨⟩ he ha
  cases he
  simp only [List.nil_append,List.cons_append,expr_fill_cons,expr_fill_item]
  tstep_s
  simp (disch := decide) only [subst,subst_mapArgs,List.map_nil,
    ite_eq_right,List.nil_append,List.cons_append,expr_fill_cons,expr_fill_item]
  let saved := iprop(heap_bij_const_s l.1 (h_block (heap_update (heap_alloc hs l 1) l (ValNum 1)) l.1) ∗ r)
  refine hc n ι"ext" _ _ (LetECtx ι"_" (Val (ValNum 1)) :: FreeACtx [] :: Ki)
    (LetECtx ι"_" (Load (Val (ValLoc l ()))) :: FreeACtx [(l,1)] :: Ks)
    [] [] [] [] _ _ _ saved rf ⟨rfl⟩ ⟨rfl⟩ (o_le.refl _) .nil .nil ?_ ?_
  · iSatMonoBupd hsat
    iintro ⟨hb,hv,-,hr,hrf⟩
    imod heap_bij_inv_alloc_s _ _ l 1 hf $$ hb with ⟨hb,hl⟩
    imod heap_bij_inv_update_s l (ValNum 1) _ _ _ $$ hb hl with ⟨hb,hl⟩
    imodintro
    unfold saved
    iframe
  iSatClear
  intro vi vs hi' hs' rf' ht'
  iSatStart ht'
  iintro ⟨hb,-,-,⟨hl,hr⟩,hrf⟩
  ihave %hl' := heap_bij_inv_lookup_s l _ _ _ $$ hb hl
  iSatStop ht''
  simp only [expr_fill_cons,expr_fill_item]
  tstep_i
  simp only [List.nil_append,List.cons_append,expr_fill_cons,expr_fill_item,subst]
  tstep_i
  refine ⟨hi',(),rfl,trivial,?_⟩
  tstep_s
  simp only [List.nil_append,List.cons_append,expr_fill_cons,expr_fill_item,subst]
  tstep_s
  rintro l' ⟨⟩ v' he hv
  cases he
  rw [hl',h_block_lookup,show (l.1,l.2) = l from rfl] at hv
  simp only [heap_update,lookup_alter_eq,Option.map_eq_some_iff] at hv
  obtain ⟨_,_,hv⟩ := hv
  cases hv
  simp only [List.nil_append,List.cons_append,expr_fill_cons,expr_fill_item]
  tstep_s
  rintro h'' ⟨⟩ ⟨_,_,rfl⟩ _
  apply hr _ _ _ _ _ _ _ (o_le.refl _)
  iSatMonoBupd ht''
  imod heap_bij_inv_free_s l _ _ _ hf.2.2 $$ hb hl with hb
  imodintro
  iframe
  simp only [val_in_bij]
  ipureintro
  trivial

@[rocq_alias dimsum.examples.rec_heap_bij.rec_heap_bij_example.bij_alloc_ctx_refines]
theorem bij_alloc_ctx_refines :
    rec_ctx_refines.{s} (<[ι"f" := bij_alloc_opt]>∅) (<[ι"f" := bij_alloc]>∅) := by
  apply rec_heap_bij_trefines_implies_ctx_refines
  · rw [dom_insert_L,dom_insert_L]
  · rw [map_insert,map_insert]
    rfl
  rw [map_insert,map_empty,fds_init_heap_insert _ _ _ (get?_empty _),fds_init_heap_empty,map_union_empty]
  change trefines _ (rec_heap_bij ∅ _)
  exact bij_alloc_opt_refines

end rec_heap_bij_example

end RecHeapBij

end DimSum.Examples
