/-
DimSum, dimsum_examples/iris/rec_basic.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.Iris.Iris
public import DimSum.Examples.Rec
public import DimSum.Examples.HeapUR
public import DimSum.Iris.Adapter.Agreement
public import DimSum.Stdpp.Array

/-! Rec ghost state, arrays and the function table. -/

@[expose] public section

namespace DimSum.Examples

noncomputable section HotpotRec

open Iris Iris.Std Iris.ORA Iris.BI Iris.BI.BIBase Iris.Std.PartialMap
  Iris.Std.LawfulPartialMap Iris.Std.LawfulFiniteMap Iris.Std.LawfulFiniteSet
  BigSepL BigSepL2 BigSepM BigSepS DimSum.IrisAdapter
local stepindex Nat
universe u v

variable [params : RecLabelParams]

instance : OFE FnDef := OFE.ofDiscrete _
instance : OFE.Discrete FnDef := ⟨fun h => h⟩

@[rocq_alias dimsum.examples.iris.rec_basic.fnsUR]
abbrev fnsUR := Agree (GMap Ident FnDef)

@[rocq_alias dimsum.examples.iris.rec_basic.to_fns]
def to_fns (fns : GMap Ident FnDef) : fnsUR := toAgree fns

@[rocq_alias dimsum.examples.iris.rec_basic.recPreGS]
class RecPreGS (GF : BundledGFunctors.{v,v,v}) where
  [rec_heapUR_preG : ConstantG GF heapUR]
  [rec_fn_preG : ElemG GF (constantRF (Agree (ULift.{v} (GMap Ident FnDef))))]

attribute [rocq_alias dimsum.examples.iris.rec_basic.RecPreGS] RecPreGS.mk
attribute [rocq_alias dimsum.examples.iris.rec_basic.rec_heapUR_preG] RecPreGS.rec_heapUR_preG
attribute [rocq_alias dimsum.examples.iris.rec_basic.rec_fn_preG] RecPreGS.rec_fn_preG
export RecPreGS (rec_heapUR_preG rec_fn_preG)

@[rocq_alias dimsum.examples.iris.rec_basic.recGS]
class RecGS (GF : BundledGFunctors.{v,v,v}) where
  [rec_heapUR_G : ConstantG GF heapUR]
  [rec_fnG : ElemG GF (constantRF (Agree (ULift.{v} (GMap Ident FnDef))))]
  rec_heap_name : GName
  rec_fn_name : GName

attribute [rocq_alias dimsum.examples.iris.rec_basic.RecGS] RecGS.mk
attribute [rocq_alias dimsum.examples.iris.rec_basic.rec_heapUR_G] RecGS.rec_heapUR_G
attribute [rocq_alias dimsum.examples.iris.rec_basic.rec_fnG] RecGS.rec_fnG
attribute [rocq_alias dimsum.examples.iris.rec_basic.rec_heap_name] RecGS.rec_heap_name
attribute [rocq_alias dimsum.examples.iris.rec_basic.rec_fn_name] RecGS.rec_fn_name
export RecGS (rec_heapUR_G rec_fnG rec_heap_name rec_fn_name)

attribute [reducible,instance] RecGS.rec_heapUR_G RecGS.rec_fnG
attribute [reducible,instance 900] RecPreGS.rec_heapUR_preG RecPreGS.rec_fn_preG

@[rocq_alias dimsum.examples.iris.rec_basic.«recΣ»]
def «recΣ» : GFunctors.{v} :=
  [⟨constantRF (PUnit.{v+1} → heapUR)⟩, ⟨constantRF (Agree (ULift.{v} (GMap Ident FnDef)))⟩]

@[instance, rocq_alias dimsum.examples.iris.rec_basic.«subG_recΣ»]
opaque «subG_recΣ» (GF : BundledGFunctors.{v,v,v}) [h : SubG «recΣ» GF] : RecPreGS GF := {
  rec_heapUR_preG := ConstantG.lifted (A := heapUR) (h.get ⟨0,Nat.zero_lt_succ _⟩)
  rec_fn_preG := h.get ⟨1,Nat.lt_succ_self _⟩
}

@[reducible] def rec_heap_own {GF : BundledGFunctors.{v,v,v}} [RecGS GF] : BiOwn (IProp GF) heapUR :=
  bi_own_own (rec_heap_name GF)

scoped notation:65 l:66 " ↦ " v:66 => heapUR_ptsto rec_heap_own l (DFrac.own 1) v
scoped notation:65 p:66 " ↦∗ " b:66 => heapUR_block rec_heap_own p (DFrac.own 1) b
scoped notation:65 p:66 " ⤚ " d:66 => heapUR_dom rec_heap_own p (DFrac.own 1) d

@[rocq_alias dimsum.examples.iris.rec_basic.rec_inv]
abbrev rec_inv {GF : BundledGFunctors.{v,v,v}} [RecGS GF] : HeapState → IProp GF :=
  heapUR_inv rec_heap_own

scoped notation:65 p:66 " ↦? " s:66 => heapUR_uninit_block rec_heap_own p (DFrac.own 1) s

@[rocq_alias dimsum.examples.iris.rec_basic.array]
def array (l : Loc) (vs : List RecVal) : GMap Loc RecVal :=
  FiniteMap.kmap (fun i => l +ₗ i) (FiniteMap.map_seqZ 0 vs : GMap Int RecVal)

@[rocq_alias dimsum.examples.iris.rec_basic.array_nil]
theorem array_nil (l : Loc) : array l [] = ∅ := by
  rw [array,map_seqZ_nil,kmap_empty]

@[rocq_alias dimsum.examples.iris.rec_basic.array_cons]
theorem array_cons (l : Loc) (v : RecVal) (vs : List RecVal) :
    array l (v :: vs) = <[l := v]>(array (l +ₗ 1) vs) := by
  rw [array,map_seqZ_cons,kmap_insert,offset_loc_0,array]
  congr 1
  apply LawfulPartialMap.equiv_iff_eq.mp
  intro j
  apply Option.ext
  intro x
  simp only [lookup_kmap_Some,lookup_map_seqZ_Some]
  constructor
  · rintro ⟨i,he,hi,hv⟩
    refine ⟨i - 1,?_,by omega,?_⟩
    · rw [he,offset_loc_assoc,show 1 + (i - 1) = i by omega]
    rwa [show (i - 1 - 0).toNat = (i - (0 + 1)).toNat by omega]
  · rintro ⟨i,he,hi,hv⟩
    refine ⟨i + 1,?_,by omega,?_⟩
    · rw [he,offset_loc_assoc,Int.add_comm 1 i]
    rwa [show (i + 1 - (0 + 1)).toNat = (i - 0).toNat by omega]

@[rocq_alias dimsum.examples.iris.rec_basic.array_singleton]
theorem array_singleton (l : Loc) (v : RecVal) :
    array l [v] = <[l := v]>∅ := by rw [array_cons,array_nil]

@[rocq_alias dimsum.examples.iris.rec_basic.array_app]
theorem array_app (l : Loc) (vs₁ vs₂ : List RecVal) :
    array l (vs₁ ++ vs₂) = array l vs₁ ∪ₘ array (l +ₗ vs₁.length) vs₂ := by
  induction vs₁ generalizing l with
  | nil =>
    rw [List.nil_append,array_nil,map_empty_union]
    exact (congrArg (fun p => array p vs₂) (offset_loc_0 l)).symm
  | cons v vs ih =>
    rw [List.cons_append,array_cons,array_cons,← insert_union_l,ih,List.length_cons]
    congr 3
    refine (loc_eq _ _).mpr ⟨rfl,?_⟩
    dsimp only [offset_loc]
    omega

@[rocq_alias dimsum.examples.iris.rec_basic.array_insert]
theorem array_insert (l₁ l₂ : Loc) (v : RecVal) (vs : List RecVal)
    (he : l₁.1 = l₂.1) (hr : l₂.2 ≤ l₁.2 ∧ l₁.2 < l₂.2 + vs.length) :
    <[l₁ := v]>(array l₂ vs) = array l₂ (vs.set (l₁.2 - l₂.2).toNat v) := by
  have hl : l₁ = l₂ +ₗ (l₁.2 - l₂.2).toNat := Prod.ext he (by simp only [offset_loc]; omega)
  rw [array,array,map_seqZ_insert _ _ _ _ (by omega),kmap_insert,Int.zero_add]
  exact congrArg (fun i => <[i := v]>(array l₂ vs)) hl

@[rocq_alias dimsum.examples.iris.rec_basic.array_lookup_None]
theorem array_lookup_None (l l' : Loc) (vs : List RecVal) :
    array l vs !! l' = none ↔ (l.1 = l'.1 → l'.2 < l.2 ∨ l.2 + vs.length ≤ l'.2) := by
  simp only [array,lookup_kmap_None,lookup_map_seqZ_None]
  constructor
  · intro h he
    have hi := h (l'.2 - l.2) (Prod.ext he.symm (by simp only [offset_loc]; omega))
    omega
  · rintro h i rfl
    simp only [offset_loc] at h
    have := h trivial
    omega

@[rocq_alias dimsum.examples.iris.rec_basic.array_lookup_is_Some]
theorem array_lookup_is_Some (l l' : Loc) (vs : List RecVal) :
    (array l vs !! l').isSome ↔ l.1 = l'.1 ∧ l.2 ≤ l'.2 ∧ l'.2 < l.2 + vs.length := by
  rw [← Option.ne_none_iff_isSome,ne_eq,array_lookup_None]
  by_cases h : l.1 = l'.1 <;> simp [h]

@[rocq_alias dimsum.examples.iris.rec_basic.array_dom_eq]
theorem array_dom_eq (l : Loc) (vs vs' : List RecVal) (hl : vs.length = vs'.length) :
    (FiniteMap.dom_set (array l vs) : GSet Loc) = FiniteMap.dom_set (array l vs') := by
  rw [array,array,dom_kmap_L (S := GSet Int),dom_kmap_L (S := GSet Int),map_seqZ_dom_eq _ _ _ hl]

@[rocq_alias dimsum.examples.iris.rec_basic.zero_block_array]
theorem zero_block_array {GF : BundledGFunctors.{v,v,v}} {γ : BiOwn (IProp GF) heapUR}
    (l : Loc) (n : Int) (hl : l.2 = 0) :
    l.1 ↦∗[γ] zero_block n ⊢ l.1 ⤚[γ] FiniteMap.dom_set (zero_block n) ∗
      [∗map] k ↦ v ∈ array l (List.replicate n.toNat (ValNum 0)), k ↦[γ] v := by
  rcases l with ⟨p,i⟩
  change i = 0 at hl
  subst i
  have he : (fun z => (p,0) +ₗ z) = Prod.mk p := by funext z; simp [offset_loc]
  rw [array,he]
  exact .rfl

@[rocq_alias dimsum.examples.iris.rec_basic.big_sepM_array_cons]
theorem big_sepM_array_cons {PROP : Type u} [BI PROP] (l : Loc) (v : RecVal) (vs : List RecVal)
    (Φ : Loc → RecVal → PROP) :
    ([∗map] k ↦ w ∈ array l (v :: vs), Φ k w) ⊣⊢
      Φ l v ∗ [∗map] k ↦ w ∈ array (l +ₗ 1) vs, Φ k w := by
  rw [array_cons]
  apply bigSepM_insert
  rw [array_lookup_None]
  simp only [offset_loc]
  omega

variable {GF : BundledGFunctors.{v,v,v}}
local bi (IProp GF)

section Definitions
variable [gs : RecGS GF]

@[rocq_alias dimsum.examples.iris.rec_basic.rec_fn_auth]
def rec_fn_auth (fns : GMap Ident FnDef) : IProp GF :=
  iOwn (F := constantRF (Agree (ULift.{v} (GMap Ident FnDef)))) (rec_fn_name GF) (agreeUp (to_fns fns))

@[rocq_alias dimsum.examples.iris.rec_basic.rec_fn_mapsto_def]
def rec_fn_mapsto_def (f : Ident) (fn : Option FnDef) : IProp GF :=
  iprop(∃ fns, ⌜fns !! f = fn⌝ ∗ rec_fn_auth fns)

@[rocq_alias dimsum.examples.iris.rec_basic.rec_fn_mapsto_aux]
protected opaque rec_fn_mapsto_aux :
    {P : Ident → Option FnDef → IProp GF // P = rec_fn_mapsto_def} := ⟨_,rfl⟩

@[rocq_alias dimsum.examples.iris.rec_basic.rec_fn_mapsto]
def rec_fn_mapsto : Ident → Option FnDef → IProp GF := DimSum.Examples.rec_fn_mapsto_aux.val

@[rocq_alias dimsum.examples.iris.rec_basic.rec_fn_mapsto_unseal]
protected theorem rec_fn_mapsto_unseal :
    rec_fn_mapsto (GF := GF) = rec_fn_mapsto_def := DimSum.Examples.rec_fn_mapsto_aux.property

open DimSum.Examples (rec_fn_mapsto_unseal)

@[rocq_alias dimsum.examples.iris.rec_basic.rec_state_interp]
def rec_state_interp (σ : RecState.{u}) (os : Option HeapState) : IProp GF :=
  iprop(rec_fn_auth σ.st_fns ∗
    (match os with | some h => iprop(⌜σ.st_heap = h⌝) | none => rec_inv σ.st_heap))

scoped infix:65 " ↪ " => rec_fn_mapsto

@[rocq_alias dimsum.examples.iris.rec_basic.rec_fn_auth_pers]
instance rec_fn_auth_pers (fns : GMap Ident FnDef) : Persistent (rec_fn_auth (GF := GF) fns) := by
  unfold rec_fn_auth to_fns
  rw [agreeUp_toAgree]
  infer_instance

@[rocq_alias dimsum.examples.iris.rec_basic.rec_fn_mapsto_pers]
instance rec_fn_mapsto_pers (f : Ident) (fn : Option FnDef) : Persistent (PROP := IProp GF) (f ↪ fn) := by
  rw [rec_fn_mapsto_unseal]
  unfold rec_fn_mapsto_def
  infer_instance

@[rocq_alias dimsum.examples.iris.rec_basic.rec_fn_auth_agree]
theorem rec_fn_auth_agree (fns₁ fns₂ : GMap Ident FnDef) :
    ⊢ rec_fn_auth fns₁ -∗ rec_fn_auth fns₂ -∗ ⌜fns₁ = fns₂⌝ := by
  unfold rec_fn_auth to_fns
  rw [agreeUp_toAgree,agreeUp_toAgree]
  refine wand_intro (wand_intro ((sep_mono emp_sep.mp .rfl).trans
    (iOwn_cmraValid_op.trans (internalCmraValid_discrete.mp.trans (pure_mono ?_)))))
  exact fun hv => congrArg ULift.down (toAgree_op_valid_iff_eq.mp hv)

@[rocq_alias dimsum.examples.iris.rec_basic.rec_fn_intro]
theorem rec_fn_intro (f : Ident) (fn : Option FnDef) (fns : GMap Ident FnDef)
    (hf : fns !! f = fn) : rec_fn_auth fns ⊢@{IProp GF} f ↪ fn := by
  rw [rec_fn_mapsto_unseal,rec_fn_mapsto_def]
  iintro h
  iexists fns
  iframe
  ipureintro
  exact hf

@[rocq_alias dimsum.examples.iris.rec_basic.rec_fn_lookup]
theorem rec_fn_lookup (f : Ident) (fn : Option FnDef) (fns : GMap Ident FnDef) :
    ⊢ rec_fn_auth fns -∗ f ↪ fn -∗ ⌜fns !! f = fn⌝ := by
  rw [rec_fn_mapsto_unseal,rec_fn_mapsto_def]
  iintro h ⟨%fns',%hf,h'⟩
  ihave %he := rec_fn_auth_agree _ _ $$ h h'
  ipureintro
  exact he.symm ▸ hf

end Definitions

@[rocq_alias dimsum.examples.iris.rec_basic.recgs_alloc]
theorem recgs_alloc [pre : RecPreGS GF] (fns : GMap Ident FnDef) :
    ⊢ |==> ∃ gs : RecGS GF, @rec_inv _ GF gs ∅ ∗ @rec_fn_auth _ GF gs fns := by
  imod iOwn_alloc (F := constantRF (Agree (ULift.{v} (GMap Ident FnDef))))
    (agreeUp (to_fns fns)) (by rw [to_fns,agreeUp_toAgree]; exact Agree.toAgree_valid) with ⟨%γf,hf⟩
  imod constantOwn_alloc heapUR_init heapUR_init_valid with ⟨%γh,hh⟩
  imodintro
  iexists @RecGS.mk _ GF pre.rec_heapUR_preG pre.rec_fn_preG γh γf
  isplitl [hh]
  · unfold rec_inv
    iapply heapUR_init_own
    simp only [rec_heap_own,bi_own_own]
    iexact hh
  · unfold rec_fn_auth
    iexact hf

end HotpotRec

end DimSum.Examples
