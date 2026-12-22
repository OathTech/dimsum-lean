/-
DimSum, dimsum_examples/heapUR.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import Iris.Algebra.HeapView
public import DimSum.Iris.BiOwn
import DimSum.Iris.WeakEmbed
import DimSum.Stdpp.Submap
import DimSum.Stdpp.Array
import DimSum.Stdpp.AssocList
import DimSum.Stdpp.Difference
public import DimSum.Examples.Rec
public import DimSum.Stdpp.KMap

/-! Rec heap ownership, trading and brokering. -/

@[expose] public section

noncomputable section
namespace DimSum.Examples

open Iris Iris.Std Iris.ORA Iris.BI Iris.BI.BIBase Iris.Std.PartialMap
  Iris.Std.LawfulPartialMap Iris.Std.LawfulFiniteMap Iris.Std.LawfulFiniteSet
  BigSepL BigSepL2 BigSepM BigSepS
local stepindex Nat

variable [params : RecLabelParams]

/-! ## Authoritative resources and fragments (10–66) -/

@[rocq_alias dimsum.examples.heapUR.valO]
instance valO : OFE RecVal := OFE.ofDiscrete _
@[rocq_alias dimsum.examples.heapUR.locO]
instance locO : OFE Loc := OFE.ofDiscrete _
instance : OFE.Discrete RecVal := ⟨fun h => h⟩
instance : OFE.Discrete Loc := ⟨fun h => h⟩
instance : OFE (GSet Int) := OFE.ofDiscrete _
instance : OFE.Discrete (GSet Int) := ⟨fun h => h⟩

@[rocq_alias dimsum.examples.heapUR.heapUR]
abbrev heapUR :=
  HeapView Loc (Agree RecVal) (GMap Loc) × HeapView Prov (Agree (GSet Int)) (GMap Prov)

@[instance, rocq_alias dimsum.examples.heapUR.Shrink_instance_0]
opaque heapUR_cells_shrink : Shrink.{0,0} (HeapView Loc (Agree RecVal) (GMap Loc)) := by
  solve_shrink

@[instance, rocq_alias dimsum.examples.heapUR.Shrink_instance_1]
opaque heapUR_domains_shrink : Shrink.{0,0} (HeapView Prov (Agree (GSet Int)) (GMap Prov)) := by
  solve_shrink

@[instance, rocq_alias dimsum.examples.heapUR.heapUR_shrink]
opaque heapUR_shrink : Shrink.{0,0} heapUR := by solve_shrink

section Heap
variable {PROP : Type _} [BI PROP] [BUpd PROP] (O : BiOwn PROP heapUR)
local bi PROP

@[rocq_alias dimsum.examples.heapUR.heapUR_heap_inj]
def heapUR_heap_inj (h : HeapView Loc (Agree RecVal) (GMap Loc)) : PROP :=
  bi_own O (h, UORA.unit)

@[rocq_alias dimsum.examples.heapUR.heapUR_dom_inj]
def heapUR_dom_inj (h : HeapView Prov (Agree (GSet Int)) (GMap Prov)) : PROP :=
  bi_own O (UORA.unit, h)

@[rocq_alias dimsum.examples.heapUR.heapUR_ptsto_auth]
def heapUR_ptsto_auth (h : GMap Loc RecVal) : PROP :=
  heapUR_heap_inj O (HeapView.Auth (.own 1) (PartialMap.map toAgree h))

@[rocq_alias dimsum.examples.heapUR.heapUR_dom_auth]
def heapUR_dom_auth (d : GMap Prov (GSet Int)) : PROP :=
  heapUR_dom_inj O (HeapView.Auth (.own 1) (PartialMap.map toAgree d))

@[rocq_alias dimsum.examples.heapUR.heapUR_ptsto]
def heapUR_ptsto (l : Loc) (dq : DFrac) (v : RecVal) : PROP :=
  heapUR_heap_inj O (HeapView.Frag l dq (toAgree v))

@[rocq_alias dimsum.examples.heapUR.heapUR_dom]
def heapUR_dom (p : Prov) (dq : DFrac) (d : GSet Int) : PROP :=
  heapUR_dom_inj O (HeapView.Frag p dq (toAgree d))

@[rocq_alias dimsum.examples.heapUR.heapUR_block]
def heapUR_block (p : Prov) (dq : DFrac) (b : GMap Int RecVal) : PROP :=
  iprop(heapUR_dom O p dq (FiniteMap.dom_set b) ∗
    [∗map] l ↦ v ∈ (FiniteMap.kmap (Prod.mk p) b : GMap Loc RecVal), heapUR_ptsto O l dq v)

@[rocq_alias dimsum.examples.heapUR.heapUR_uninit_block]
def heapUR_uninit_block (p : Prov) (dq : DFrac) (b : GSet Int) : PROP :=
  iprop(heapUR_dom O p dq b ∗
    [∗set] l ∈ (FiniteSet.map (Prod.mk p) b : GSet Loc), ∃ v, heapUR_ptsto O l dq v)

@[rocq_alias dimsum.examples.heapUR.heapUR_inv]
def heapUR_inv (h : HeapState) : PROP :=
  iprop(heapUR_ptsto_auth O h.h_heap ∗
    heapUR_dom_auth O (PartialMap.map FiniteMap.dom_set (h_blocks h)))

scoped notation:65 l:66 " ↦[" O "] " v:66 => heapUR_ptsto O l (DFrac.own 1) v
scoped notation:65 l:66 " ↦[" O "]{" dq "} " v:66 => heapUR_ptsto O l dq v
scoped notation:65 l:66 " ↦∗[" O "] " v:66 => heapUR_block O l (DFrac.own 1) v
scoped notation:65 l:66 " ↦∗[" O "]{" dq "} " v:66 => heapUR_block O l dq v
scoped notation:65 l:66 " ⤚[" O "] " v:66 => heapUR_dom O l (DFrac.own 1) v
scoped notation:65 l:66 " ⤚[" O "]{" dq "} " v:66 => heapUR_dom O l dq v
scoped notation:65 l:66 " ↦?[" O "] " v:66 => heapUR_uninit_block O l (DFrac.own 1) v
scoped notation:65 l:66 " ↦?[" O "]{" dq "} " v:66 => heapUR_uninit_block O l dq v

end Heap

section Authority
variable {PROP : Type _} [BI PROP] [BIUpdate PROP] (O : BiOwn PROP heapUR)
local bi PROP

/-! ## Internal authority lemmas (68–237) -/

@[rocq_alias dimsum.examples.heapUR.heapUR_ptsto_auth_ext]
theorem heapUR_ptsto_auth_ext (h h' : GMap Loc RecVal) (e : h = h') :
    heapUR_ptsto_auth O h ⊢ heapUR_ptsto_auth O h' := e ▸ .rfl

@[rocq_alias dimsum.examples.heapUR.heapUR_dom_auth_ext]
theorem heapUR_dom_auth_ext (d d' : GMap Prov (GSet Int)) (e : d = d') :
    heapUR_dom_auth O d ⊢ heapUR_dom_auth O d' := e ▸ .rfl

@[rocq_alias dimsum.examples.heapUR.heapUR_ptsto_auth_alloc]
theorem heapUR_ptsto_auth_alloc (h : GMap Loc RecVal) (l : Loc) (v : RecVal)
    (hl : h !! l = none) :
    heapUR_ptsto_auth O h ⊢ |==> (heapUR_ptsto_auth O (<[l := v]>h) ∗ l ↦[O] v) := by
  unfold heapUR_ptsto_auth heapUR_ptsto heapUR_heap_inj
  rw [map_insert]
  refine Entails.trans ?_ (bupd_mono (bi_own_op O _ _).mp)
  refine bi_own_bupd O _ _ (Update.prod _ ?_ ?_)
  · exact HeapView.update_one_alloc (by rw [get?_map, hl]; rfl) DFrac.valid_own_one Agree.toAgree_valid
  · change (UORA.unit : HeapView Prov (Agree (GSet Int)) (GMap Prov)) ~~> UORA.unit • UORA.unit
    rw [unit_left_id]

@[rocq_alias dimsum.examples.heapUR.heapUR_ptsto_auth_alloc_big]
theorem heapUR_ptsto_auth_alloc_big (h' h : GMap Loc RecVal) (hd : h' ##ₘ h) :
    ⊢ heapUR_ptsto_auth O h ==∗
      heapUR_ptsto_auth O (h' ∪ₘ h) ∗ [∗map] l ↦ v ∈ h', l ↦[O] v := by
  iintro hh
  iinduction h' using LawfulFiniteMap.induction_on generalizing %hd hh with
  | hemp =>
    rw [map_empty_union]
    imodintro
    iframe
    iapply bigSepM_empty.mpr
    itrivial
  | hins l v h' hl ih =>
    obtain ⟨hl', hd'⟩ := (disjoint_insert_left_iff hl).mp hd
    imod ih $$ %hd' hh with ⟨hh,hb⟩
    rw [← insert_union_l]
    imod heapUR_ptsto_auth_alloc O _ l v ((lookup_union_None _ _ _).mpr ⟨hl,hl'⟩) $$ hh with ⟨hh,hv⟩
    imodintro
    iframe
    iapply (bigSepM_insert hl).mpr
    iframe

@[rocq_alias dimsum.examples.heapUR.heapUR_ptsto_auth_lookup]
theorem heapUR_ptsto_auth_lookup (h : GMap Loc RecVal) (l : Loc) (dq : DFrac) (v : RecVal) :
    ⊢ heapUR_ptsto_auth O h -∗ l ↦[O]{dq} v -∗ ⌜h !! l = some v⌝ := by
  unfold heapUR_ptsto_auth heapUR_ptsto heapUR_heap_inj
  refine wand_intro (wand_intro ((sep_mono emp_sep.mp .rfl).trans
    ((bi_own_op O _ _).mpr.trans ((bi_own_valid O _).trans (pure_mono ?_)))))
  intro hv
  obtain ⟨w,_,_,hw,_,hi⟩ := HeapView.auth_op_frag_valid_total_discrete_iff hv.1
  rw [get?_map,Option.map_eq_some_iff] at hw
  obtain ⟨v',hv',rfl⟩ := hw
  exact (Agree.toAgree_included.mp hi).symm ▸ hv'

@[rocq_alias dimsum.examples.heapUR.heapUR_ptsto_auth_lookup_big]
theorem heapUR_ptsto_auth_lookup_big (h h' : GMap Loc RecVal) (dq : DFrac) :
    ⊢ heapUR_ptsto_auth O h -∗ ([∗map] l ↦ v ∈ h', l ↦[O]{dq} v) -∗
      ⌜PartialMap.submap h' h⌝ := by
  iintro hh hb
  iinduction h' using LawfulFiniteMap.induction_on generalizing hh hb with
  | hemp =>
    ipureintro
    exact map_empty_subseteq _
  | hins l v h' hl ih =>
    icases (bigSepM_insert hl).mp $$ hb with ⟨hv,hb⟩
    ihave %hs := ih $$ hh hb
    ihave %hlv := heapUR_ptsto_auth_lookup O h l dq v $$ hh hv
    ipureintro
    exact insert_subseteq_l _ _ _ _ hlv hs

@[rocq_alias dimsum.examples.heapUR.heapUR_ptsto_auth_update]
theorem heapUR_ptsto_auth_update (v' : RecVal) (h : GMap Loc RecVal) (l : Loc) (v : RecVal) :
    heapUR_ptsto_auth O h ∗ l ↦[O] v ⊢ |==>
      (heapUR_ptsto_auth O (<[l := v']>h) ∗ l ↦[O] v') := by
  unfold heapUR_ptsto_auth heapUR_ptsto heapUR_heap_inj
  rw [map_insert]
  refine (bi_own_op O _ _).mpr.trans (Entails.trans ?_ (bupd_mono (bi_own_op O _ _).mp))
  exact bi_own_bupd O _ _ (Update.prod _ (HeapView.update_replace Agree.toAgree_valid) Update.id)

@[rocq_alias dimsum.examples.heapUR.heapUR_ptsto_auth_update_big]
theorem heapUR_ptsto_auth_update_big (m' h m : GMap Loc RecVal)
    (hd : (FiniteMap.dom_set m' : GSet Loc) = FiniteMap.dom_set m) :
    ⊢ heapUR_ptsto_auth O h -∗ ([∗map] l ↦ v ∈ m, l ↦[O] v) ==∗
      heapUR_ptsto_auth O (map_union_weak m' h) ∗ ([∗map] l ↦ v ∈ m', l ↦[O] v) := by
  iintro hh hb
  iinduction m using LawfulFiniteMap.induction_on generalizing %m' %h %hd hh hb with
  | hemp =>
    rw [dom_empty_L] at hd
    rw [dom_empty_inv_L _ hd,map_union_weak_empty]
    imodintro
    iframe
  | hins l v m hl ih =>
    have hd' : (FiniteMap.dom_set (delete m' l) : GSet Loc) = FiniteMap.dom_set m := by
      rw [dom_delete_L,hd,← dom_delete_L,delete_insert_cancel hl]
    obtain ⟨v',hl'⟩ : ∃ v', m' !! l = some v' := by
      rw [← Option.isSome_iff_exists,← mem_dom_set (S := GSet Loc),hd,mem_dom_set,get?_insert_eq rfl]
      rfl
    icases (bigSepM_insert hl).mp $$ hb with ⟨hv,hb⟩
    ihave %hv' := heapUR_ptsto_auth_lookup O h l _ v $$ hh hv
    imod ih $$ %(delete m' l) %h %hd' hh hb with ⟨hh,hb⟩
    imod heapUR_ptsto_auth_update O v' _ l v $$ [$hh $hv] with ⟨hh,hv⟩
    have eq : map_union_weak m' h = <[l := v']>(map_union_weak (delete m' l) h) := by
      apply equiv_iff_eq.mp
      intro j
      unfold map_union_weak
      by_cases e : l = j
      · subst j
        rw [get?_insert_eq rfl,get?_bindAlter,hv',hl']
        rfl
      · rw [get?_insert_ne e,get?_bindAlter,get?_bindAlter,get?_delete_ne e]
    rw [eq]
    imodintro
    iframe
    iapply (bigSepM_delete hl').mpr
    iframe

@[rocq_alias dimsum.examples.heapUR.heapUR_ptsto_auth_free]
theorem heapUR_ptsto_auth_free (h : GMap Loc RecVal) (l : Loc) (v : RecVal) :
    heapUR_ptsto_auth O h ∗ l ↦[O] v ⊢ |==> heapUR_ptsto_auth O (delete h l) := by
  unfold heapUR_ptsto_auth heapUR_ptsto heapUR_heap_inj
  rw [map_delete]
  refine (bi_own_op O _ _).mpr.trans (bi_own_bupd O _ _ (Update.prod _ HeapView.update_one_delete ?_))
  change (UORA.unit : HeapView Prov (Agree (GSet Int)) (GMap Prov)) • UORA.unit ~~> UORA.unit
  rw [unit_left_id]

@[rocq_alias dimsum.examples.heapUR.heapUR_ptsto_auth_free_big]
theorem heapUR_ptsto_auth_free_big (h' h : GMap Loc RecVal) :
    ⊢ heapUR_ptsto_auth O h -∗ ([∗map] l ↦ v ∈ h', l ↦[O] v) ==∗
      heapUR_ptsto_auth O (PartialMap.difference h h') := by
  iintro hh hb
  iinduction h' using LawfulFiniteMap.induction_on generalizing hh hb with
  | hemp =>
    rw [show PartialMap.difference h ∅ = h from map_difference_empty h]
    icases bigSepM_empty.mp $$ hb with -
    imodintro
    iframe
  | hins l v h' hl ih =>
    rw [show PartialMap.difference h (<[l := v]>h') = delete (PartialMap.difference h h') l from
      (delete_difference h h' l v).symm]
    icases (bigSepM_insert hl).mp $$ hb with ⟨hv,hb⟩
    imod ih $$ hh hb with hh
    iapply heapUR_ptsto_auth_free O _ l v $$ [$hh $hv]

@[rocq_alias dimsum.examples.heapUR.heapUR_dom_auth_alloc]
theorem heapUR_dom_auth_alloc (d : GMap Prov (GSet Int)) (p : Prov) (s : GSet Int)
    (hp : d !! p = none) :
    heapUR_dom_auth O d ⊢ |==> (heapUR_dom_auth O (<[p := s]>d) ∗ p ⤚[O] s) := by
  unfold heapUR_dom_auth heapUR_dom heapUR_dom_inj
  rw [map_insert]
  refine Entails.trans ?_ (bupd_mono (bi_own_op O _ _).mp)
  refine bi_own_bupd O _ _ (Update.prod _ ?_ ?_)
  · change (UORA.unit : HeapView Loc (Agree RecVal) (GMap Loc)) ~~> UORA.unit • UORA.unit
    rw [unit_left_id]
  · exact HeapView.update_one_alloc (by rw [get?_map, hp]; rfl) DFrac.valid_own_one Agree.toAgree_valid

@[rocq_alias dimsum.examples.heapUR.heapUR_dom_auth_lookup]
theorem heapUR_dom_auth_lookup (d : GMap Prov (GSet Int)) (p : Prov) (dq : DFrac) (s : GSet Int) :
    ⊢ heapUR_dom_auth O d -∗ p ⤚[O]{dq} s -∗ ⌜d !! p = some s⌝ := by
  unfold heapUR_dom_auth heapUR_dom heapUR_dom_inj
  refine wand_intro (wand_intro ((sep_mono emp_sep.mp .rfl).trans
    ((bi_own_op O _ _).mpr.trans ((bi_own_valid O _).trans (pure_mono ?_)))))
  intro hs
  obtain ⟨w,_,_,hw,_,hi⟩ := HeapView.auth_op_frag_valid_total_discrete_iff hs.2
  rw [get?_map,Option.map_eq_some_iff] at hw
  obtain ⟨s',hs',rfl⟩ := hw
  exact (Agree.toAgree_included.mp hi).symm ▸ hs'

@[rocq_alias dimsum.examples.heapUR.heapUR_dom_auth_update]
theorem heapUR_dom_auth_update (s' : GSet Int) (d : GMap Prov (GSet Int)) (p : Prov) (s : GSet Int) :
    heapUR_dom_auth O d ∗ p ⤚[O] s ⊢ |==>
      (heapUR_dom_auth O (<[p := s']>d) ∗ p ⤚[O] s') := by
  unfold heapUR_dom_auth heapUR_dom heapUR_dom_inj
  rw [map_insert]
  refine (bi_own_op O _ _).mpr.trans (Entails.trans ?_ (bupd_mono (bi_own_op O _ _).mp))
  exact bi_own_bupd O _ _ (Update.prod _ Update.id (HeapView.update_replace Agree.toAgree_valid))

@[rocq_alias dimsum.examples.heapUR.heapUR_dom_auth_free]
theorem heapUR_dom_auth_free (d : GMap Prov (GSet Int)) (p : Prov) (s : GSet Int) :
    heapUR_dom_auth O d ∗ p ⤚[O] s ⊢ |==> heapUR_dom_auth O (delete d p) := by
  unfold heapUR_dom_auth heapUR_dom heapUR_dom_inj
  rw [map_delete]
  refine (bi_own_op O _ _).mpr.trans (bi_own_bupd O _ _ (Update.prod _ ?_ HeapView.update_one_delete))
  change (UORA.unit : HeapView Loc (Agree RecVal) (GMap Loc)) • UORA.unit ~~> UORA.unit
  rw [unit_left_id]

end Authority

section Blocks
variable {PROP : Type _} [BI PROP] [BIUpdate PROP] (O : BiOwn PROP heapUR)
local bi PROP

/-! ## Blocks and allocation (237–372) -/

@[rocq_alias dimsum.examples.heapUR.heapUR_uninit_block_eq]
theorem heapUR_uninit_block_eq (p : Prov) (dq : DFrac) (d : GSet Int) [BIAffine PROP] :
    p ↦?[O]{dq} d ⊣⊢ ∃ b : GMap Int RecVal,
      ⌜d = FiniteMap.dom_set b⌝ ∗ p ↦∗[O]{dq} b := by
  let Φ (l : Loc) := iprop(∃ v, l ↦[O]{dq} v)
  have hs (s : GSet Int) := big_sepS_map (T := GSet Loc) (Prod.mk p) Φ s inferInstance
  have hm (b : GMap Int RecVal) := big_sepM_kmap_intro (N := GMap Loc) (Prod.mk p) b
    (fun l v => iprop(l ↦[O]{dq} v))
  unfold heapUR_uninit_block heapUR_block
  constructor
  · iintro ⟨hd,hb⟩
    ihave hb := (hs d).mp $$ hb
    ihave ⟨%b,%he,hb⟩ := big_sepS_exist (M := GMap Int) (fun i v => iprop((p,i) ↦[O]{dq} v)) d $$ hb
    subst d
    iexists b
    isplit
    · ipureintro; rfl
    iframe
    iapply (hm b).mpr $$ hb
  · iintro ⟨%b,%he,hd,hb⟩
    subst d
    iframe
    iapply (hs _).mpr
    iapply (big_sepS_dom (S := GSet Int) (fun i => Φ (p,i)) b).mpr
    ihave hb := (hm b).mp $$ hb
    iapply (bigSepM_mono (fun {k v} _ => ?_)) $$ hb
    iintro h
    iexists v
    iframe

@[rocq_alias dimsum.examples.heapUR.heapUR_ptsto_uninit_block]
theorem heapUR_ptsto_uninit_block (l : Loc) (n : Int) (hl : l.2 = 0) :
    ⊢ l.1 ⤚[O] (FiniteMap.dom_set (zero_block n)) -∗
      ([∗list] o ∈ seqZ 0 n, ∃ v, (l +ₗ o) ↦[O] v) -∗
      l.1 ↦?[O] (FiniteMap.dom_set (zero_block n)) := by
  unfold heapUR_uninit_block
  simp only [offset_loc,hl,Int.zero_add]
  iintro hd hb
  iframe
  iapply (big_sepS_map (T := GSet Loc) (Prod.mk l.1)
    (fun x => iprop(∃ v, x ↦[O] v)) (FiniteMap.dom_set (zero_block n) : GSet Int) inferInstance).mpr
  rw [zero_block_list,dom_list_to_map_L,List.map_map]
  simp only [Function.comp_def,List.map_id_fun',id_eq]
  iapply (bigSepS_of_list (NoDup_seqZ 0 n)).mpr $$ hb

@[rocq_alias dimsum.examples.heapUR.heapUR_dom_excl]
theorem heapUR_dom_excl (p : Prov) (d₁ d₂ : GSet Int) :
    ⊢ p ⤚[O] d₁ -∗ p ⤚[O] d₂ -∗ False := by
  unfold heapUR_dom heapUR_dom_inj
  refine wand_intro (wand_intro ((sep_mono emp_sep.mp .rfl).trans
    ((bi_own_op O _ _).mpr.trans ((bi_own_valid O _).trans (pure_mono ?_)))))
  intro h
  exact DFrac.own_whole_exclusive.exclusive0_l _ (HeapView.frag_op_valid_iff.mp h.2).1.validN

@[rocq_alias dimsum.examples.heapUR.heapUR_ptsto_excl]
theorem heapUR_ptsto_excl (l : Loc) (v₁ v₂ : RecVal) :
    ⊢ l ↦[O] v₁ -∗ l ↦[O] v₂ -∗ False := by
  unfold heapUR_ptsto heapUR_heap_inj
  refine wand_intro (wand_intro ((sep_mono emp_sep.mp .rfl).trans
    ((bi_own_op O _ _).mpr.trans ((bi_own_valid O _).trans (pure_mono ?_)))))
  intro h
  exact DFrac.own_whole_exclusive.exclusive0_l _ (HeapView.frag_op_valid_iff.mp h.1).1.validN

@[rocq_alias dimsum.examples.heapUR.heapUR_block_excl]
theorem heapUR_block_excl (p : Prov) (d₁ d₂ : GMap Int RecVal) :
    ⊢ p ↦∗[O] d₁ -∗ p ↦∗[O] d₂ -∗ False := by
  unfold heapUR_block
  iintro ⟨hd₁,_⟩ ⟨hd₂,_⟩
  ihave %h := heapUR_dom_excl O p _ _ $$ hd₁ hd₂
  exact h.elim

private theorem block_disjoint_fresh (p : Prov) (b : GMap Int RecVal) (h : HeapState)
    (hp : p ∉ h.h_provs) : (FiniteMap.kmap (Prod.mk p) b : GMap Loc RecVal) ##ₘ h.h_heap := by
  intro l hl
  obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp hl.2
  have hne : p ≠ l.1 := fun e => hp (e.symm ▸ lookup_heap_Some_elem_of_h_provs l h x hx)
  rw [lookup_kmap_block,ite_eq_right hne] at hl
  exact Bool.false_ne_true hl.1

@[rocq_alias dimsum.examples.heapUR.heapUR_alloc]
theorem heapUR_alloc (h : HeapState) (l : Loc) (n : Int) (hf : heap_is_fresh h l) :
    ⊢ heapUR_inv O h ==∗ heapUR_inv O (heap_alloc h l n) ∗ l.1 ↦∗[O] (zero_block n) := by
  unfold heapUR_inv heapUR_block
  iintro ⟨hh,hd⟩
  imod heapUR_ptsto_auth_alloc_big O _ _ (block_disjoint_fresh l.1 (zero_block n) h hf.1)
    $$ hh with ⟨hh,hb⟩
  imod heapUR_dom_auth_alloc O _ l.1 (FiniteMap.dom_set (zero_block n))
    (by rw [get?_map,(h_blocks_lookup_None _ _).mpr hf.1]; rfl) $$ hd with ⟨hd,hp⟩
  imodintro
  iframe
  isplitl [hh]
  · simp only [heap_alloc,heap_alloc_h]
    iframe
  iapply heapUR_dom_auth_ext O _ _ (by rw [h_blocks_heap_alloc h l n hf,map_insert]) $$ hd

@[rocq_alias dimsum.examples.heapUR.heapUR_alloc_list]
theorem heapUR_alloc_list (h h' : HeapState) (xs : List Int) (ls : List Loc)
    (ha : heap_alloc_list xs ls h h') :
    ⊢ heapUR_inv O h ==∗ heapUR_inv O h' ∗
      [∗list] _i ↦ l;x ∈ ls;xs, l.1 ↦∗[O] (zero_block x) := by
  iintro hh
  iinduction xs generalizing %ls %h %ha hh with
  | nil =>
    obtain ⟨rfl,rfl⟩ := ha
    imodintro
    iframe
    iapply bigSepL2_nil.mpr
    itrivial
  | cons x xs ih =>
    obtain ⟨l,ls,rfl,hf,ha⟩ := ha
    rw [bigSepL2_cons.to_eq]
    imod heapUR_alloc O h l x hf $$ hh with ⟨hh,$⟩
    iapply ih $$ %ls %(heap_alloc h l x) %ha hh

@[rocq_alias dimsum.examples.heapUR.heapUR_alloc_loc]
theorem heapUR_alloc_loc (h : HeapState) (l : Loc) (v : RecVal) (s : GSet Int)
    (hp : l.1 ∈ h.h_provs) (hl : h.h_heap !! l = none) :
    ⊢ heapUR_inv O h -∗ l.1 ⤚[O] s ==∗
      heapUR_inv O (heap_alloc_loc h l v hp) ∗ l.1 ⤚[O] ({l.2} ∪ s) ∗ l ↦[O] v := by
  unfold heapUR_inv
  iintro ⟨hh,hd⟩ hs
  imod heapUR_ptsto_auth_alloc O _ l v hl $$ hh with ⟨hh,hv⟩
  ihave %he := heapUR_dom_auth_lookup O _ l.1 _ s $$ hd hs
  rw [get?_map,Option.map_eq_some_iff] at he
  obtain ⟨b,hb,rfl⟩ := he
  let s' : GSet Int := {l.2} ∪ FiniteMap.dom_set b
  imod heapUR_dom_auth_update O s' _ l.1 _ $$ [$hd $hs] with ⟨hd,hs⟩
  imodintro
  iframe
  isplitl [hh]
  · simp only [heap_alloc_loc]
    iframe
  iapply heapUR_dom_auth_ext O _ _ (by rw [h_blocks_heap_alloc_loc h l v b hp hb,map_insert,dom_insert_L]) $$ hd

@[rocq_alias dimsum.examples.heapUR.heapUR_alloc_block]
theorem heapUR_alloc_block (h : HeapState) (p : Prov) (b : GMap Int RecVal) (hp : p ∉ h.h_provs) :
    ⊢ heapUR_inv O h ==∗ heapUR_inv O (heap_merge (heap_from_blocks (<[p := b]>∅)) h) ∗ p ↦∗[O] b := by
  unfold heapUR_inv heapUR_block
  iintro ⟨hh,hd⟩
  imod heapUR_ptsto_auth_alloc_big O _ _ (block_disjoint_fresh p b h hp) $$ hh with ⟨hh,hb⟩
  imod heapUR_dom_auth_alloc O _ p (FiniteMap.dom_set b)
    (by rw [get?_map,(h_blocks_lookup_None _ _).mpr hp]; rfl) $$ hd with ⟨hd,hp'⟩
  imodintro
  iframe
  isplitl [hh]
  · iapply heapUR_ptsto_auth_ext O _ _ _ $$ hh
    dsimp only [heap_merge,heap_from_blocks]
    congr 1
    apply equiv_iff_eq.mp
    rintro ⟨q,z⟩
    rw [lookup_kmap_block,lookup_map_uncurry]
    dsimp only
    by_cases e : p = q
    · rw [ite_eq_left e,get?_insert_eq e]; rfl
    · rw [ite_eq_right e,get?_insert_ne e,get?_empty]; rfl
  iapply heapUR_dom_auth_ext O _ _ (by rw [h_blocks_heap_merge_block p b h hp,map_insert]) $$ hd

@[rocq_alias dimsum.examples.heapUR.heapUR_alloc_blocks]
theorem heapUR_alloc_blocks (bs : GMap Prov (GMap Int RecVal)) (h : HeapState)
    (hd : (FiniteMap.dom_set bs : GSet Prov) ## h.h_provs) :
    ⊢ heapUR_inv O h ==∗ heapUR_inv O (heap_merge (heap_from_blocks bs) h) ∗
      [∗map] p ↦ b ∈ bs, p ↦∗[O] b := by
  iintro hh
  iinduction bs using LawfulFiniteMap.induction_on generalizing %h %hd hh with
  | hemp =>
    rw [heap_from_blocks_empty,heap_merge_left_id.left_id]
    imodintro
    iframe
    iapply bigSepM_empty.mpr
    itrivial
  | hins p b bs hp ih =>
    rw [dom_insert_L] at hd
    rw [heap_from_blocks_insert p b bs hp,heap_merge_assoc.assoc]
    have hd' : (FiniteMap.dom_set bs : GSet Prov) ## h.h_provs :=
      fun i hi => hd i ⟨mem_union.mpr (.inr hi.1),hi.2⟩
    have hne : p ∉ (heap_merge (heap_from_blocks bs) h).h_provs := by
      rw [h_provs_heap_merge,h_provs_heap_from_blocks,mem_union,mem_dom_set,hp]
      exact fun e => e.elim Bool.false_ne_true
        (fun he => hd p ⟨mem_union.mpr (.inl (mem_singleton.mpr rfl)),he⟩)
    imod ih $$ %h %hd' hh with ⟨hh,hbs⟩
    imod heapUR_alloc_block O _ p b hne $$ hh with ⟨hh,hb⟩
    imodintro
    iframe
    iapply (bigSepM_insert hp).mpr
    iframe

/-! ## Observing a heap through its fragments (373–454) -/

@[rocq_alias dimsum.examples.heapUR.heapUR_lookup]
theorem heapUR_lookup (h : HeapState) (l : Loc) (dq : DFrac) (v : RecVal) :
    ⊢ heapUR_inv O h -∗ l ↦[O]{dq} v -∗ ⌜h.h_heap !! l = some v⌝ := by
  unfold heapUR_inv
  iintro ⟨hh,_⟩ hl
  ihave %he := heapUR_ptsto_auth_lookup O _ _ _ _ $$ hh hl
  ipureintro
  exact he

@[rocq_alias dimsum.examples.heapUR.heapUR_lookup_big]
theorem heapUR_lookup_big (h : HeapState) (m : GMap Loc RecVal) (dq : DFrac) :
    ⊢ heapUR_inv O h -∗ ([∗map] l ↦ v ∈ m, l ↦[O]{dq} v) -∗
      ⌜PartialMap.submap m h.h_heap⌝ := by
  unfold heapUR_inv
  iintro ⟨hh,_⟩ hm
  iapply heapUR_ptsto_auth_lookup_big O _ _ _ $$ hh hm

@[rocq_alias dimsum.examples.heapUR.heapUR_lookup_dom]
theorem heapUR_lookup_dom (h : HeapState) (p : Prov) (dq : DFrac) (d : GSet Int) :
    ⊢ heapUR_inv O h -∗ p ⤚[O]{dq} d -∗ ⌜FiniteMap.dom_set (h_block h p) = d⌝ := by
  unfold heapUR_inv
  iintro ⟨_,hd⟩ hp
  ihave %he := heapUR_dom_auth_lookup O _ _ _ _ $$ hd hp
  ipureintro
  rw [get?_map,Option.map_eq_some_iff] at he
  obtain ⟨b,hb,rfl⟩ := he
  rw [((h_blocks_lookup_Some _ _ _).mp hb).2]

@[rocq_alias dimsum.examples.heapUR.heapUR_lookup_dom_prov]
theorem heapUR_lookup_dom_prov (h : HeapState) (p : Prov) (dq : DFrac) (d : GSet Int) :
    ⊢ heapUR_inv O h -∗ p ⤚[O]{dq} d -∗ ⌜p ∈ h.h_provs⌝ := by
  unfold heapUR_inv
  iintro ⟨_,hd⟩ hp
  ihave %he := heapUR_dom_auth_lookup O _ _ _ _ $$ hd hp
  ipureintro
  rw [get?_map,Option.map_eq_some_iff] at he
  obtain ⟨b,hb,_⟩ := he
  exact ((h_blocks_lookup_Some _ _ _).mp hb).1

@[rocq_alias dimsum.examples.heapUR.heapUR_lookup_block]
theorem heapUR_lookup_block (h : HeapState) (p : Prov) (dq : DFrac) (b : GMap Int RecVal) :
    ⊢ heapUR_inv O h -∗ p ↦∗[O]{dq} b -∗ ⌜h_block h p = b⌝ := by
  unfold heapUR_inv heapUR_block
  iintro ⟨hh,hd⟩ ⟨hp,hb⟩
  ihave %hs := heapUR_ptsto_auth_lookup_big O _ _ _ $$ hh hb
  ihave %he := heapUR_dom_auth_lookup O _ _ _ _ $$ hd hp
  ipureintro
  rw [get?_map,Option.map_eq_some_iff] at he
  obtain ⟨b',hb',he⟩ := he
  rw [((h_blocks_lookup_Some _ _ _).mp hb').2] at he
  apply equiv_iff_eq.mp
  intro i
  cases hi : b !! i with
  | some v =>
    rw [h_block_lookup]
    exact hs (p,i) v (by rw [lookup_kmap_block,ite_eq_left rfl]; exact hi)
  | none =>
    have he' : i ∉ (FiniteMap.dom_set (h_block h p) : GSet Int) := by rw [he,mem_dom_set,hi]; simp
    simpa [mem_dom_set] using he'

@[rocq_alias dimsum.examples.heapUR.heapUR_lookup_block1]
theorem heapUR_lookup_block1 (h : HeapState) (dq : DFrac) (b : GMap Int RecVal) (l : Loc)
    (v : RecVal) (hl : h.h_heap !! l = some v) :
    ⊢ heapUR_inv O h -∗ l.1 ↦∗[O]{dq} b -∗ ⌜b !! l.2 = some v⌝ := by
  iintro hh hb
  ihave %he := heapUR_lookup_block O _ _ _ _ $$ hh hb
  ipureintro
  rw [← he,h_block_lookup,hl]

@[rocq_alias dimsum.examples.heapUR.heapUR_lookup_block_prov]
theorem heapUR_lookup_block_prov (h : HeapState) (p : Prov) (dq : DFrac) (b : GMap Int RecVal) :
    ⊢ heapUR_inv O h -∗ p ↦∗[O]{dq} b -∗ ⌜p ∈ h.h_provs⌝ := by
  unfold heapUR_block
  iintro hh ⟨hd,_⟩
  iapply heapUR_lookup_dom_prov O _ _ _ _ $$ hh hd

@[rocq_alias dimsum.examples.heapUR.heapUR_lookup_block_big]
theorem heapUR_lookup_block_big (h : HeapState) (m : GMap Prov (GMap Int RecVal)) (dq : DFrac) :
    ⊢ heapUR_inv O h -∗ ([∗map] p ↦ b ∈ m, p ↦∗[O]{dq} b) -∗
      ⌜PartialMap.submap m (h_blocks h)⌝ := by
  iintro hh hm
  unfold PartialMap.submap
  iintro %p %b %hb
  icases (bigSepM_lookup_acc hb).mp $$ hm with ⟨hp,_⟩
  ihave %he := heapUR_lookup_block_prov O _ _ _ _ $$ hh hp
  ihave %he' := heapUR_lookup_block O _ _ _ _ $$ hh hp
  ipureintro
  exact (h_blocks_lookup_Some _ _ _).mpr ⟨he,he'.symm⟩

/-! ## Updates (455–527) -/

@[rocq_alias dimsum.examples.heapUR.heapUR_update]
theorem heapUR_update (v' : RecVal) (h : HeapState) (l : Loc) (v : RecVal) :
    ⊢ heapUR_inv O h -∗ l ↦[O] v ==∗ heapUR_inv O (heap_update h l v') ∗ l ↦[O] v' := by
  unfold heapUR_inv
  iintro ⟨hh,hd⟩ hl
  ihave %he := heapUR_ptsto_auth_lookup O _ _ _ _ $$ hh hl
  imod heapUR_ptsto_auth_update O v' _ _ _ $$ [$hh $hl] with ⟨hh,hv⟩
  imodintro
  iframe
  isplitl [hh]
  · iapply heapUR_ptsto_auth_ext O _ _ _ $$ hh
    exact (alter_eq_insert_const _ _ _ (Option.isSome_of_eq_some he)).symm
  iapply heapUR_dom_auth_ext O _ _ _ $$ hd
  rw [h_blocks_heap_update]
  apply equiv_iff_eq.mp
  intro p
  rw [get?_map,get?_map]
  by_cases e : l.1 = p
  · subst p
    rw [lookup_alter_eq]
    cases h_blocks h !! l.1 <;> simp [dom_alter_L]
  rw [lookup_alter_ne _ _ e]

@[rocq_alias dimsum.examples.heapUR.heapUR_update_big]
theorem heapUR_update_big (m' : GMap Loc RecVal) (h : HeapState) (m : GMap Loc RecVal)
    (hd : (FiniteMap.dom_set m' : GSet Loc) = FiniteMap.dom_set m) :
    ⊢ heapUR_inv O h -∗ ([∗map] l ↦ v ∈ m, l ↦[O] v) ==∗
      heapUR_inv O (heap_update_big h m') ∗ [∗map] l ↦ v ∈ m', l ↦[O] v := by
  unfold heapUR_inv
  iintro ⟨hh,hdm⟩ hm
  ihave %_hs := heapUR_ptsto_auth_lookup_big O _ _ _ $$ hh hm
  imod heapUR_ptsto_auth_update_big O m' _ m hd $$ hh hm with ⟨hh,hm⟩
  imodintro
  iframe
  isplitl [hh]
  · simp only [heap_update_big]
    iframe
  iapply heapUR_dom_auth_ext O _ _ _ $$ hdm
  apply equiv_iff_eq.mp
  intro p
  apply Option.ext
  intro d
  simp only [get?_map,Option.map_eq_some_iff,h_blocks_lookup_Some]
  have he : (FiniteMap.dom_set (h_block h p) : GSet Int) =
      FiniteMap.dom_set (h_block (heap_update_big h m') p) := by
    apply h_block_dom_eq
    apply LawfulSet.ext
    intro l
    rw [mem_dom_set,mem_dom_set]
    exact (iff_of_eq (congrFun (map_union_weak_dom_eq m' h.h_heap) l)).symm
  constructor
  · rintro ⟨_,⟨hp,rfl⟩,rfl⟩
    exact ⟨_,⟨hp,rfl⟩,he.symm⟩
  rintro ⟨_,⟨hp,rfl⟩,rfl⟩
  exact ⟨_,⟨hp,rfl⟩,he⟩

@[rocq_alias dimsum.examples.heapUR.heapUR_update_in_block]
theorem heapUR_update_in_block (v' : RecVal) (h : HeapState) (l : Loc) (b : GMap Int RecVal)
    (hl : heap_alive h l) :
    ⊢ heapUR_inv O h -∗ l.1 ↦∗[O] b ==∗
      heapUR_inv O (heap_update h l v') ∗ l.1 ↦∗[O] (<[l.2 := v']>b) := by
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp hl
  iintro hh hb
  ihave %he := heapUR_lookup_block O _ _ _ _ $$ hh hb
  subst b
  unfold heapUR_block
  icases hb with ⟨hd,hb⟩
  have hlook : h_block h l.1 !! l.2 = some v := (h_block_lookup2 h l).symm.trans hv
  have hm : (FiniteMap.kmap (Prod.mk l.1) (h_block h l.1) : GMap Loc RecVal) !! l = some v := by
    rw [lookup_kmap_block,ite_eq_left rfl,hlook]
  icases bigSepM_insert_acc hm $$ hb with ⟨hv,hb⟩
  imod heapUR_update O v' _ _ _ $$ hh hv with ⟨hh,hv⟩
  rw [dom_insert_lookup_L _ _ _ (Option.isSome_of_eq_some hlook),kmap_insert]
  imodintro
  iframe
  iapply hb $$ %v' hv

@[rocq_alias dimsum.examples.heapUR.heapUR_update_block]
theorem heapUR_update_block (b' : GMap Int RecVal) (h : HeapState) (p : Prov) (b : GMap Int RecVal) :
    ⊢ heapUR_inv O h -∗ p ↦∗[O] b ==∗
      heapUR_inv O (heap_update_block h p b') ∗ p ↦∗[O] b' := by
  iintro hh hb
  ihave %he := heapUR_lookup_block O _ _ _ _ $$ hh hb
  subst b
  unfold heapUR_inv heapUR_block
  icases hh with ⟨hh,hd⟩
  icases hb with ⟨hp,hb⟩
  imod heapUR_ptsto_auth_free_big O _ _ $$ hh hb with hh
  rw [h_heap_difference_block]
  imod heapUR_dom_auth_update O (FiniteMap.dom_set b') _ _ _ $$ [$hd $hp] with ⟨hd,hp⟩
  have hdis : (FiniteMap.kmap (Prod.mk p) b' : GMap Loc RecVal) ##ₘ
      PartialMap.filter (fun l _ => decide (l.1 ≠ p)) h.h_heap := by
    intro l hl
    rw [lookup_kmap_block,heap_filter_lookup _ (· ≠ p)] at hl
    by_cases e : p = l.1 <;> simp [e] at hl
  imod heapUR_ptsto_auth_alloc_big O _ _ hdis $$ hh with ⟨hh,hb⟩
  imodintro
  rw [h_blocks_heap_update_block,map_insert]
  simp only [heap_update_block]
  iframe

/-! ## Freeing locations and blocks (528–639) -/

@[rocq_alias dimsum.examples.heapUR.heapUR_free]
theorem heapUR_free (l : Loc) (h : HeapState) (b : GMap Int RecVal) :
    ⊢ heapUR_inv O h -∗ l.1 ↦∗[O] b ==∗
      heapUR_inv O (heap_free h l) ∗ l.1 ↦∗[O] ∅ := by
  iintro hh hb
  ihave %he := heapUR_lookup_block O _ _ _ _ $$ hh hb
  ihave %hp := heapUR_lookup_block_prov O _ _ _ _ $$ hh hb
  subst b
  unfold heapUR_inv heapUR_block
  icases hh with ⟨hh,hd⟩
  icases hb with ⟨hdom,hb⟩
  imod heapUR_ptsto_auth_free_big O _ _ $$ hh hb with hh
  imod heapUR_dom_auth_update O (FiniteMap.dom_set (∅ : GMap Int RecVal)) _ _ _
    $$ [$hd $hdom] with ⟨hd,hdom⟩
  imodintro
  iframe
  isplitl [hh hd]
  · isplitl [hh]
    · iapply heapUR_ptsto_auth_ext O _ _ _ $$ hh
      apply equiv_iff_eq.mp
      intro k
      apply Option.ext
      intro v
      dsimp only [heap_free]
      rw [lookup_difference_Some,map_lookup_filter_Some,lookup_kmap_None,decide_eq_true_iff]
      constructor
      · rintro ⟨hv,hn⟩
        refine ⟨hv,fun he => ?_⟩
        rw [h_block_lookup2,he,hn k.2 (Prod.ext he rfl)] at hv
        contradiction
      · rintro ⟨hv,hn⟩
        exact ⟨hv,fun _ e => (hn (Prod.mk.inj e).1).elim⟩
    iapply heapUR_dom_auth_ext O _ _ _ $$ hd
    rw [h_blocks_free,alter_eq_insert_const _ _ _ ((h_blocks_lookup_is_Some _ _).mpr hp),map_insert]
  have he : (FiniteMap.kmap (Prod.mk l.1) (∅ : GMap Int RecVal) : GMap Loc RecVal) = ∅ := by
    apply equiv_iff_eq.mp
    intro i
    simp [lookup_kmap_block,get?_empty]
  rw [he]
  iapply bigSepM_empty.mpr
  itrivial

@[rocq_alias dimsum.examples.heapUR.heapUR_free_uninit]
theorem heapUR_free_uninit (l : Loc) (h : HeapState) (b : GSet Int) [BIAffine PROP] :
    ⊢ heapUR_inv O h -∗ l.1 ↦?[O] b ==∗
      heapUR_inv O (heap_free h l) ∗ l.1 ↦∗[O] ∅ := by
  iintro hh hb
  icases (heapUR_uninit_block_eq O _ _ _).mp $$ hb with ⟨%m,%_,hm⟩
  iapply heapUR_free O l h m $$ hh hm

@[rocq_alias dimsum.examples.heapUR.heapUR_free_list]
theorem heapUR_free_list (h : HeapState) (ls : List Loc) (szs : List Int) [BIAffine PROP]
    (hls : ∀ l ∈ ls, is_ProvBlock l.1 ∧ l.2 = 0) :
    ⊢ heapUR_inv O h -∗
      ([∗list] _i ↦ l;sz ∈ ls;szs, l.1 ↦?[O] (FiniteMap.dom_set (zero_block sz))) ==∗
      ∃ h', ⌜heap_free_list (ls.zip szs) h h'⌝ ∗ heapUR_inv O h' ∗
        [∗list] l ∈ ls, l.1 ↦∗[O] ∅ := by
  iintro hh hs
  iinduction szs generalizing %h %ls %hls hh hs with
  | nil =>
    ihave %he := bigSepL2_nil_inv_right $$ hs
    subst ls
    imodintro
    iexists h
    iframe
    isplit
    · ipureintro; rfl
    iapply bigSepL_nil.mpr
    itrivial
  | cons sz szs ih =>
    icases bigSepL2_cons_inv_right.mp $$ hs with ⟨%l,%ls',%he,hb,hs⟩
    subst ls
    obtain ⟨hp,ho⟩ := hls l (by simp)
    icases (heapUR_uninit_block_eq O _ _ _).mp $$ hb with ⟨%b,%hd,hb⟩
    ihave %he := heapUR_lookup_block O _ _ _ _ $$ hh hb
    subst b
    imod heapUR_free O l h _ $$ hh hb with ⟨hh,hb⟩
    imod ih $$ %(heap_free h l) %ls' %(fun k hk => hls k (.tail _ hk)) hh hs with ⟨%h',%hf,hh,hs⟩
    imodintro
    iexists h'
    iframe
    ipureintro
    exact ⟨hp,(heap_range_dom_h_block h l sz ho).mpr hd.symm,hf⟩

@[rocq_alias dimsum.examples.heapUR.heapUR_free_heap_free_list]
theorem heapUR_free_heap_free_list (h h' : HeapState) (ls : List (Loc × Int))
    (bs : List (GMap Int RecVal)) [BIAffine PROP] (hls : ∀ l ∈ ls.map Prod.fst, l.2 = 0)
    (hf : heap_free_list ls h h') :
    ⊢ heapUR_inv O h -∗ ([∗list] _i ↦ l;b ∈ ls.map Prod.fst;bs, l.1 ↦∗[O] b) ==∗
      ⌜List.Forall₂ (fun b n => (FiniteMap.dom_set b : GSet Int) = FiniteMap.dom_set (zero_block n))
        bs (ls.map Prod.snd)⌝ ∗ heapUR_inv O h' ∗
      ([∗list] l ∈ ls.map Prod.fst, l.1 ↦∗[O] ∅) := by
  iintro hh hs
  iinduction ls generalizing %h %hf %hls %bs hh hs with
  | nil =>
    change h' = h at hf
    subst h'
    simp only [List.map_nil]
    ihave %he := bigSepL2_nil_inv_left $$ hs
    subst bs
    imodintro
    iframe
    isplit
    · ipureintro; exact .nil
    iapply bigSepL_nil.mpr
    itrivial
  | cons x xs ih =>
    obtain ⟨_,hr,hf⟩ := hf
    simp only [List.map_cons] at hls ⊢
    icases bigSepL2_cons_inv_left.mp $$ hs with ⟨%b,%bs',%he,hb,hs⟩
    subst bs
    ihave %he := heapUR_lookup_block O _ _ _ _ $$ hh hb
    imod heapUR_free O x.1 h _ $$ hh hb with ⟨hh,hb⟩
    imod ih $$ %(heap_free h x.1) %hf %(fun k hk => hls k (.tail _ hk)) %bs' hh hs with ⟨%hd,hh,hs⟩
    imodintro
    iframe
    ipureintro
    subst b
    exact .cons (heap_range_dom_h_block1 h x.1 x.2 (hls x.1 (.head _)) hr) hd

@[rocq_alias dimsum.examples.heapUR.heapUR_remove_prov]
theorem heapUR_remove_prov (p : Prov) (h : HeapState) (b : GMap Int RecVal) :
    ⊢ heapUR_inv O h -∗ p ↦∗[O] b ==∗ heapUR_inv O (heap_remove_prov h p) := by
  iintro hh hb
  ihave %he := heapUR_lookup_block O _ _ _ _ $$ hh hb
  ihave %_hp := heapUR_lookup_block_prov O _ _ _ _ $$ hh hb
  subst b
  unfold heapUR_inv heapUR_block
  icases hh with ⟨hh,hd⟩
  icases hb with ⟨hdom,hb⟩
  imod heapUR_ptsto_auth_free_big O _ _ $$ hh hb with hh
  imod heapUR_dom_auth_free O _ _ _ $$ [$hd $hdom] with hd
  imodintro
  isplitl [hh]
  · iapply heapUR_ptsto_auth_ext O _ _ _ $$ hh
    exact h_heap_difference_block h p
  iapply heapUR_dom_auth_ext O _ _ (by rw [h_blocks_heap_remove_prov,map_delete]) $$ hd

@[rocq_alias dimsum.examples.heapUR.heapUR_remove_loc]
theorem heapUR_remove_loc (h : HeapState) (l : Loc) (v : RecVal) (s : GSet Int) :
    ⊢ heapUR_inv O h -∗ l ↦[O] v -∗ l.1 ⤚[O] s ==∗
      heapUR_inv O (heap_remove_loc h l) ∗ l.1 ⤚[O] (s \ {l.2}) := by
  unfold heapUR_inv
  iintro ⟨hh,hd⟩ hl hs
  imod heapUR_ptsto_auth_free O _ _ _ $$ [$hh $hl] with hh
  ihave %he := heapUR_dom_auth_lookup O _ _ _ _ $$ hd hs
  rw [get?_map,Option.map_eq_some_iff] at he
  obtain ⟨b,hb,rfl⟩ := he
  let s' : GSet Int := FiniteMap.dom_set b \ {l.2}
  imod heapUR_dom_auth_update O s' _ _ _ $$ [$hd $hs] with ⟨hd,hs⟩
  imodintro
  iframe
  isplitl [hh]
  · simp only [heap_remove_loc]
    iframe
  iapply heapUR_dom_auth_ext O _ _ _ $$ hd
  rw [h_blocks_heap_remove_loc h l b hb,map_insert,dom_delete_L]

/-! ## Initialization (640–661) -/

@[rocq_alias dimsum.examples.heapUR.heapUR_init]
def heapUR_init : heapUR :=
  (HeapView.Auth (.own 1) ∅,
    HeapView.Auth (.own 1) (PartialMap.map toAgree (∅ : GMap Prov (GSet Int))))

@[rocq_alias dimsum.examples.heapUR.heapUR_init_valid]
theorem heapUR_init_valid : ✓ heapUR_init :=
  ⟨HeapView.auth_one_valid,HeapView.auth_one_valid⟩

@[rocq_alias dimsum.examples.heapUR.heapUR_init_own]
theorem heapUR_init_own :
    bi_own O heapUR_init ⊢ heapUR_inv O ∅ := by
  unfold heapUR_init heapUR_inv
  rw [Prod.mk_split]
  refine (bi_own_op O _ _).mp.trans (sep_mono .rfl (heapUR_dom_auth_ext O ∅ _ ?_))
  rw [h_blocks_empty,map_empty]

end Blocks

attribute [irreducible] heapUR_ptsto heapUR_dom heapUR_inv

section Trader
open Iris.ProofMode
variable {PROP₁ : Type _} {PROP₂ : Type _} {PROP : Type _}
  [BI PROP₁] [BI PROP₂] [BI PROP] [BIUpdate PROP₁] [BIUpdate PROP₂]
  (W₁ : BiWeakEmbed PROP₁ PROP) (W₂ : BiWeakEmbed PROP₂ PROP)
  (O₁ : BiOwn PROP₁ heapUR) (O₂ : BiOwn PROP₂ heapUR)
local bi PROP

/-! ## Trading ownership between weak embeddings (663–745) -/

@[rocq_alias dimsum.examples.heapUR.heapUR_ptsto_trader]
def heapUR_ptsto_trader (l : Loc) (v : RecVal) : PROP :=
  iprop(⌈l ↦[O₁] v @ᵂ W₁⌉ ∨ ⌈l ↦[O₂] v @ᵂ W₂⌉)

@[rocq_alias dimsum.examples.heapUR.heapUR_dom_trader]
def heapUR_dom_trader (p : Prov) (d : GSet Int) : PROP :=
  iprop(⌈p ⤚[O₁] d @ᵂ W₁⌉ ∨ ⌈p ⤚[O₂] d @ᵂ W₂⌉)

@[rocq_alias dimsum.examples.heapUR.heapUR_block_trader]
def heapUR_block_trader (p : Prov) (b : GMap Int RecVal) : PROP :=
  iprop(heapUR_dom_trader W₁ W₂ O₁ O₂ p (FiniteMap.dom_set b) ∗
    [∗map] l ↦ v ∈ (FiniteMap.kmap (Prod.mk p) b : GMap Loc RecVal),
      heapUR_ptsto_trader W₁ W₂ O₁ O₂ l v)

@[rocq_alias dimsum.examples.heapUR.heapUR_heap_trader]
def heapUR_heap_trader (h : HeapState) : PROP :=
  iprop(⌈heapUR_inv O₁ h @ᵂ W₁⌉ ∗
    [∗map] p ↦ b ∈ h_blocks h, heapUR_block_trader W₁ W₂ O₁ O₂ p b)

@[rocq_alias dimsum.examples.heapUR.heapUR_trader]
def heapUR_trader : PROP := iprop(∃ h, heapUR_heap_trader W₁ W₂ O₁ O₂ h)

@[rocq_alias dimsum.examples.heapUR.heapUR_block_trader_or]
theorem heapUR_block_trader_or [BIAffine PROP] (p : Prov) (b : GMap Int RecVal) :
    ⌈p ↦∗[O₁] b @ᵂ W₁⌉ ∨ ⌈p ↦∗[O₂] b @ᵂ W₂⌉ ⊢ heapUR_block_trader W₁ W₂ O₁ O₂ p b := by
  unfold heapUR_block_trader heapUR_block
  iintro (⟨hd,hb⟩|⟨hd,hb⟩)
  · isplitl [hd]
    · unfold heapUR_dom_trader
      ileft
      iframe
    ihave hb := (weak_embed_big_sepM W₁ _ _).mp $$ hb
    iapply (bigSepM_mono (fun _ => ?_)) $$ hb
    unfold heapUR_ptsto_trader
    exact or_intro_l
  · isplitl [hd]
    · unfold heapUR_dom_trader
      iright
      iframe
    ihave hb := (weak_embed_big_sepM W₂ _ _).mp $$ hb
    iapply (bigSepM_mono (fun _ => ?_)) $$ hb
    unfold heapUR_ptsto_trader
    exact or_intro_r

@[rocq_alias dimsum.examples.heapUR.from_or_heapUR_block_trader]
instance from_or_heapUR_block_trader [BIAffine PROP] (p : Prov) (b : GMap Int RecVal) :
    FromOr (heapUR_block_trader W₁ W₂ O₁ O₂ p b) ⌈p ↦∗[O₁] b @ᵂ W₁⌉ ⌈p ↦∗[O₂] b @ᵂ W₂⌉ where
  from_or := heapUR_block_trader_or W₁ W₂ O₁ O₂ p b

@[rocq_alias dimsum.examples.heapUR.heapUR_ptsto_trader_in_1]
theorem heapUR_ptsto_trader_in_1 [BIAffine PROP] (h₂ : HeapState) (l : Loc) (v : RecVal)
    (hl : h₂.h_heap !! l = none) :
    ⊢ ⌈heapUR_inv O₂ h₂ @ᵂ W₂⌉ -∗ heapUR_ptsto_trader W₁ W₂ O₁ O₂ l v -∗
      ⌈l ↦[O₁] v @ᵂ W₁⌉ ∗ ⌈heapUR_inv O₂ h₂ @ᵂ W₂⌉ := by
  unfold heapUR_ptsto_trader
  iintro hh (hv|hv)
  · iframe
  ihave %he := heapUR_lookup O₂ h₂ l _ v $$ hh hv
  rw [hl] at he
  contradiction

@[rocq_alias dimsum.examples.heapUR.heapUR_dom_trader_in_1]
theorem heapUR_dom_trader_in_1 [BIAffine PROP] (h₂ : HeapState) (p : Prov) (d : GSet Int)
    (hp : p ∉ h₂.h_provs ∨ d ≠ FiniteMap.dom_set (h_block h₂ p)) :
    ⊢ ⌈heapUR_inv O₂ h₂ @ᵂ W₂⌉ -∗ heapUR_dom_trader W₁ W₂ O₁ O₂ p d -∗
      ⌈p ⤚[O₁] d @ᵂ W₁⌉ ∗ ⌈heapUR_inv O₂ h₂ @ᵂ W₂⌉ := by
  unfold heapUR_dom_trader
  iintro hh (hd|hd)
  · iframe
  ihave %he := heapUR_lookup_dom O₂ _ _ _ _ $$ hh hd
  ihave %hm := heapUR_lookup_dom_prov O₂ _ _ _ _ $$ hh hd
  exact (hp.elim (· hm) (· he.symm)).elim

@[rocq_alias dimsum.examples.heapUR.heapUR_block_trader_in_1]
theorem heapUR_block_trader_in_1 [BIAffine PROP] (h₂ : HeapState) (p : Prov)
    (bs : GMap Int RecVal) (hp : p ∉ h₂.h_provs) :
    ⊢ ⌈heapUR_inv O₂ h₂ @ᵂ W₂⌉ -∗ heapUR_block_trader W₁ W₂ O₁ O₂ p bs -∗
      ⌈p ↦∗[O₁] bs @ᵂ W₁⌉ ∗ ⌈heapUR_inv O₂ h₂ @ᵂ W₂⌉ := by
  unfold heapUR_block_trader heapUR_block
  iintro hh ⟨hd,hb⟩
  ihave ⟨$,hh⟩ := heapUR_dom_trader_in_1 W₁ W₂ O₁ O₂ h₂ p _ (.inl hp) $$ hh hd
  rw [(weak_embed_big_sepM W₁ _ _).to_eq]
  iapply big_sepM_impl_frame (heapUR_ptsto_trader W₁ W₂ O₁ O₂)
    (fun l v => iprop(⌈l ↦[O₁] v @ᵂ W₁⌉)) _ _ $$ hb [] hh
  iintro !> %l %v %hl hh hv
  have he : p = l.1 := by
    rw [lookup_kmap_block] at hl
    split at hl
    · assumption
    contradiction
  have hn := not_elem_of_h_provs_lookup_heap l h₂ (he ▸ hp)
  ihave ⟨$,$⟩ := heapUR_ptsto_trader_in_1 W₁ W₂ O₁ O₂ h₂ l v hn $$ hh hv

/-! ## The two nested map inductions of heapUR_heap_trader_equalize (746–829) -/

section Equalize
variable [BIUpdate PROP] [BIAffine PROP] [BiWeakEmbedBUpd W₁]

private abbrev equalizeGoal (h₁ h₂ : HeapState) : Prop :=
  ⊢ heapUR_heap_trader W₁ W₂ O₁ O₂ h₁ -∗ ⌈heapUR_inv O₂ h₂ @ᵂ W₂⌉ ==∗⌈W₁⌉
    heapUR_heap_trader W₁ W₂ O₁ O₂ h₂ ∗ ⌈heapUR_inv O₂ h₂ @ᵂ W₂⌉

private abbrev equalizeBlock (h₂ : HeapState) (p : Prov) (b₂ b : GMap Int RecVal) : Prop :=
  ∀ h₁ : HeapState, h_blocks h₁ !! p = some b →
    (∀ h, h_blocks h = <[p := b₂]>(h_blocks h₁) → equalizeGoal W₁ W₂ O₁ O₂ h h₂) →
    equalizeGoal W₁ W₂ O₁ O₂ h₁ h₂

private theorem equalizeAddCell (h₂ : HeapState) (p : Prov) (b₂ : GMap Int RecVal)
    (hp₂ : h_blocks h₂ !! p = some b₂) (i : Int) (v : RecVal) (b : GMap Int RecVal)
    (hi : b !! i = none) (hi₂ : b₂ !! i = some v)
    (ih : equalizeBlock W₁ W₂ O₁ O₂ h₂ p b₂ (<[i := v]>b)) :
    equalizeBlock W₁ W₂ O₁ O₂ h₂ p b₂ b := by
  intro h₁ hp₁ next
  have hd : (FiniteMap.dom_set b : GSet Int) ≠ FiniteMap.dom_set (h_block h₂ p) := by
    rw [← ((h_blocks_lookup_Some _ _ _).mp hp₂).2]
    intro e
    have hm : i ∈ (FiniteMap.dom_set b : GSet Int) := by rw [e,mem_dom_set,hi₂]; rfl
    rw [mem_dom_set,hi] at hm
    contradiction
  have hl : h₁.h_heap !! (p,i) = none := by
    rw [← h_block_lookup,← ((h_blocks_lookup_Some _ _ _).mp hp₁).2,hi]
  unfold equalizeGoal heapUR_heap_trader
  iintro ⟨hh,hbs⟩ hh₂
  icases bigSepM_insert_acc hp₁ $$ hbs with ⟨hb,hc⟩
  unfold heapUR_block_trader
  icases hb with ⟨hd,hls⟩
  ihave ⟨hd,hh₂⟩ := heapUR_dom_trader_in_1 W₁ W₂ O₁ O₂ h₂ p _ (.inr hd) $$ hh₂ hd
  ihave %hp := heapUR_lookup_dom_prov O₁ _ _ _ _ $$ hh hd
  imod heapUR_alloc_loc O₁ h₁ (p,i) v _ hp hl $$ hh hd with ⟨hh,hd,hv⟩
  have he := h_blocks_heap_alloc_loc h₁ (p,i) v b hp hp₁
  have hlook : h_blocks (heap_alloc_loc h₁ (p,i) v hp) !! p = some (<[i := v]>b) := by
    rw [he,get?_insert_eq rfl]
  have step := ih _ hlook (fun h eh => next h (by rw [eh,he,insert_insert_same]))
  unfold equalizeGoal heapUR_heap_trader heapUR_block_trader at step
  iapply step $$ [$hh hc hd hv hls] hh₂
  rw [he]
  iapply hc $$ %(<[i := v]>b)
  rw [dom_insert_L,kmap_insert]
  isplitl [hd]
  · unfold heapUR_dom_trader
    ileft
    iexact hd
  iapply (bigSepM_insert ((lookup_kmap_at (N := GMap Loc) (Prod.mk p) b i).trans hi)).mpr
  iframe hls
  unfold heapUR_ptsto_trader
  ileft
  iexact hv

private theorem equalizeDeleteCell (h₂ : HeapState) (p : Prov) (b₂ : GMap Int RecVal)
    (hp₂ : h_blocks h₂ !! p = some b₂) (i : Int) (v : RecVal) (b : GMap Int RecVal)
    (hi : b !! i = some v) (hi₂ : b₂ !! i = none)
    (ih : equalizeBlock W₁ W₂ O₁ O₂ h₂ p b₂ (delete b i)) :
    equalizeBlock W₁ W₂ O₁ O₂ h₂ p b₂ b := by
  intro h₁ hp₁ next
  have hd : (FiniteMap.dom_set b : GSet Int) ≠ FiniteMap.dom_set (h_block h₂ p) := by
    rw [← ((h_blocks_lookup_Some _ _ _).mp hp₂).2]
    intro e
    have hm : i ∈ (FiniteMap.dom_set b : GSet Int) := mem_dom_set.mpr (Option.isSome_of_eq_some hi)
    rw [e,mem_dom_set,hi₂] at hm
    contradiction
  have hl : h₂.h_heap !! (p,i) = none := by
    rw [← h_block_lookup,← ((h_blocks_lookup_Some _ _ _).mp hp₂).2,hi₂]
  unfold equalizeGoal heapUR_heap_trader
  iintro ⟨hh,hbs⟩ hh₂
  icases bigSepM_insert_acc hp₁ $$ hbs with ⟨hb,hc⟩
  unfold heapUR_block_trader
  icases hb with ⟨hd,hls⟩
  ihave ⟨hd,hh₂⟩ := heapUR_dom_trader_in_1 W₁ W₂ O₁ O₂ h₂ p _ (.inr hd) $$ hh₂ hd
  icases (bigSepM_delete ((lookup_kmap_at (N := GMap Loc) (Prod.mk p) b i).trans hi)).mp
    $$ hls with ⟨hv,hls⟩
  ihave ⟨hv,hh₂⟩ := heapUR_ptsto_trader_in_1 W₁ W₂ O₁ O₂ h₂ (p,i) v hl $$ hh₂ hv
  imod heapUR_remove_loc O₁ h₁ (p,i) v _ $$ hh hv hd with ⟨hh,hd⟩
  have he := h_blocks_heap_remove_loc h₁ (p,i) b hp₁
  have hlook : h_blocks (heap_remove_loc h₁ (p,i)) !! p = some (delete b i) := by
    rw [he,get?_insert_eq rfl]
  have step := ih _ hlook (fun h eh => next h (by rw [eh,he,insert_insert_same]))
  unfold equalizeGoal heapUR_heap_trader heapUR_block_trader at step
  iapply step $$ [$hh hc hd hls] hh₂
  rw [he]
  iapply hc $$ %(delete b i)
  rw [dom_delete_L,kmap_delete]
  iframe hls
  unfold heapUR_dom_trader
  ileft
  iexact hd

private theorem equalizeReplaceCell (h₂ : HeapState) (p : Prov) (b₂ : GMap Int RecVal)
    (hp₂ : h_blocks h₂ !! p = some b₂) (i : Int) (v v' : RecVal) (b : GMap Int RecVal)
    (hi : b !! i = some v) (hi₂ : b₂ !! i = some v')
    (ih : equalizeBlock W₁ W₂ O₁ O₂ h₂ p b₂ (<[i := v']>b)) :
    equalizeBlock W₁ W₂ O₁ O₂ h₂ p b₂ b := by
  intro h₁ hp₁ next
  unfold equalizeGoal heapUR_heap_trader
  iintro ⟨hh,hbs⟩ hh₂
  icases bigSepM_insert_acc hp₁ $$ hbs with ⟨hb,hc⟩
  unfold heapUR_block_trader
  icases hb with ⟨hd,hls⟩
  icases bigSepM_insert_acc ((lookup_kmap_at (N := GMap Loc) (Prod.mk p) b i).trans hi)
    $$ hls with ⟨hv,hc'⟩
  icases (show heapUR_ptsto_trader W₁ W₂ O₁ O₂ (p,i) v ⊢
      ⌈(p,i) ↦[O₁] v @ᵂ W₁⌉ ∨ ⌈(p,i) ↦[O₂] v @ᵂ W₂⌉ from Entails.rfl) $$ hv with (hv|hv)
  · imod heapUR_update O₁ v' h₁ (p,i) v $$ hh hv with ⟨hh,hv⟩
    have he : h_blocks (heap_update h₁ (p,i) v') = <[p := <[i := v']>b]>(h_blocks h₁) := by
      rw [h_blocks_heap_update,alter_eq_insert _ _ _ _ hp₁,
        alter_eq_insert_const _ _ _ (Option.isSome_of_eq_some hi)]
    have hlook : h_blocks (heap_update h₁ (p,i) v') !! p = some (<[i := v']>b) := by
      rw [he,get?_insert_eq rfl]
    have step := ih _ hlook (fun h eh => next h (by rw [eh,h_blocks_heap_update,insert_alter]))
    unfold equalizeGoal heapUR_heap_trader heapUR_block_trader at step
    iapply step $$ [$hh hc hd hv hc'] hh₂
    rw [he]
    iapply hc $$ %(<[i := v']>b)
    rw [dom_insert_lookup_L _ _ _ (Option.isSome_of_eq_some hi),kmap_insert]
    iframe hd
    iapply hc' $$ %v'
    unfold heapUR_ptsto_trader
    ileft
    iexact hv
  · ihave %hl := heapUR_lookup O₂ h₂ (p,i) _ v $$ hh₂ hv
    rw [← h_block_lookup,← ((h_blocks_lookup_Some _ _ _).mp hp₂).2,hi₂] at hl
    have he := Option.some.inj hl
    subst v'
    rw [insert_id _ _ _ hi] at ih
    have step := ih h₁ hp₁ next
    unfold equalizeGoal heapUR_heap_trader heapUR_block_trader at step
    iapply step $$ [$hh hc hd hv hc'] hh₂
    ihave hls := hc' $$ %v [hv]
    · unfold heapUR_ptsto_trader
      iright
      iexact hv
    rw [← kmap_insert,insert_id _ _ _ hi]
    ihave hbs := hc $$ %b [$hd $hls]
    rw [insert_id _ _ _ hp₁]
    iexact hbs

private theorem equalizeCells (h₂ : HeapState) (p : Prov) (b₂ : GMap Int RecVal)
    (hp₂ : h_blocks h₂ !! p = some b₂) (b₁ : GMap Int RecVal) :
    equalizeBlock W₁ W₂ O₁ O₂ h₂ p b₂ b₁ := by
  refine map_equalize_ind (D := GSet Int) b₂ (equalizeBlock W₁ W₂ O₁ O₂ h₂ p b₂)
    (equalizeAddCell W₁ W₂ O₁ O₂ h₂ p b₂ hp₂)
    (equalizeDeleteCell W₁ W₂ O₁ O₂ h₂ p b₂ hp₂)
    (equalizeReplaceCell W₁ W₂ O₁ O₂ h₂ p b₂ hp₂) ?_ b₁
  intro h₁ hp₁ next
  exact next h₁ (insert_id _ _ _ hp₁).symm

@[rocq_alias dimsum.examples.heapUR.heapUR_heap_trader_equalize]
theorem heapUR_heap_trader_equalize [BiWeakEmbedBUpd W₂] (h₁ h₂ : HeapState) :
    ⊢ heapUR_heap_trader W₁ W₂ O₁ O₂ h₁ -∗
      ⌈heapUR_inv O₂ h₂ @ᵂ W₂⌉ ==∗⌈W₁⌉
      heapUR_heap_trader W₁ W₂ O₁ O₂ h₂ ∗ ⌈heapUR_inv O₂ h₂ @ᵂ W₂⌉ := by
  refine map_equalize_ind (D := GSet Prov) (h_blocks h₂)
    (fun bs => ∀ h, h_blocks h = bs → equalizeGoal W₁ W₂ O₁ O₂ h h₂)
    ?_ ?_ ?_ ?_ (h_blocks h₁) h₁ rfl
  · rintro p b bs hp₁ _ ih h rfl
    have hp := (h_blocks_lookup_None _ _).mp hp₁
    have hd : (heap_from_blocks (<[p := b]>∅)).h_provs ## h.h_provs := by
      intro q hq
      by_cases e : p = q
      · exact hp (e ▸ hq.2)
      rw [h_provs_heap_from_blocks,mem_dom_set,get?_insert_ne e,get?_empty] at hq
      exact Bool.false_ne_true hq.1
    have he : h_blocks (heap_merge (heap_from_blocks (<[p := b]>∅)) h) = <[p := b]>(h_blocks h) := by
      rw [h_blocks_heap_merge _ _ hd,h_blocks_heap_from_blocks,← insert_union_l,map_empty_union]
    have step := ih _ he
    unfold equalizeGoal heapUR_heap_trader at step ⊢
    iintro ⟨hh,hbs⟩ hh₂
    imod heapUR_alloc_block O₁ h p b hp $$ hh with ⟨hh,hb⟩
    iapply step $$ [$hh hb hbs] hh₂
    rw [he]
    iapply (bigSepM_insert hp₁).mpr
    iframe hbs
    ileft
    iexact hb
  · rintro p b bs hp₁ hp₂ ih h rfl
    have hp := (h_blocks_lookup_None _ _).mp hp₂
    have he := h_blocks_heap_remove_prov h p
    have step := ih _ he
    unfold equalizeGoal heapUR_heap_trader at step ⊢
    iintro ⟨hh,hbs⟩ hh₂
    icases (bigSepM_delete hp₁).mp $$ hbs with ⟨hb,hbs⟩
    ihave ⟨hb,hh₂⟩ := heapUR_block_trader_in_1 W₁ W₂ O₁ O₂ h₂ p b hp $$ hh₂ hb
    imod heapUR_remove_prov O₁ p h b $$ hh hb with hh
    rw [he] at step
    iapply step $$ [$hh $hbs] hh₂
  · rintro p b₁ b₂ bs hp₁ hp₂ ih h rfl
    exact equalizeCells W₁ W₂ O₁ O₂ h₂ p b₂ hp₂ b₁ h hp₁ ih
  · intro h he
    obtain rfl := (heap_state_blocks_eq _ _).mpr he
    unfold equalizeGoal
    iintro ht hh
    iframe
    itrivial

end Equalize

/-! ## Trading points, domains and blocks (831–949) -/

@[rocq_alias dimsum.examples.heapUR.heapUR_ptsto_trader_trade]
theorem heapUR_ptsto_trader_trade [BIAffine PROP] (l : Loc) (v : RecVal) :
    ⊢ ⌈l ↦[O₂] v @ᵂ W₂⌉ -∗ heapUR_ptsto_trader W₁ W₂ O₁ O₂ l v -∗
      heapUR_ptsto_trader W₁ W₂ O₁ O₂ l v ∗ ⌈l ↦[O₁] v @ᵂ W₁⌉ := by
  unfold heapUR_ptsto_trader
  iintro hl (hv|hv)
  · isplitr [hv]
    · iright; iexact hl
    iexact hv
  ihave %h := heapUR_ptsto_excl O₂ l v v $$ hl hv
  exact h.elim

@[rocq_alias dimsum.examples.heapUR.heapUR_dom_trader_trade]
theorem heapUR_dom_trader_trade [BIAffine PROP] (p : Prov) (d : GSet Int) :
    ⊢ ⌈p ⤚[O₂] d @ᵂ W₂⌉ -∗ heapUR_dom_trader W₁ W₂ O₁ O₂ p d -∗
      heapUR_dom_trader W₁ W₂ O₁ O₂ p d ∗ ⌈p ⤚[O₁] d @ᵂ W₁⌉ := by
  unfold heapUR_dom_trader
  iintro hp (hd|hd)
  · isplitr [hd]
    · iright; iexact hp
    iexact hd
  ihave %h := heapUR_dom_excl O₂ p d d $$ hp hd
  exact h.elim

@[rocq_alias dimsum.examples.heapUR.heapUR_trader_init_blocks]
theorem heapUR_trader_init_blocks [BIAffine PROP] (hinit : GMap Prov (GMap Int RecVal)) :
    ⊢ ⌈heapUR_inv O₁ (heap_from_blocks hinit) @ᵂ W₁⌉ -∗
      ⌈[∗map] p ↦ b ∈ hinit, p ↦∗[O₂] b @ᵂ W₂⌉ -∗ heapUR_trader W₁ W₂ O₁ O₂ := by
  unfold heapUR_trader heapUR_heap_trader
  iintro hh hb
  iexists (heap_from_blocks hinit)
  iframe hh
  rw [h_blocks_heap_from_blocks,(weak_embed_big_sepM W₂ _ _).to_eq]
  iapply bigSepM_impl $$ hb
  iintro !> %p %b %_ hb
  iright
  iexact hb

section Trade
variable [BIUpdate PROP] [BIAffine PROP] [BiWeakEmbedBUpd W₁] [BiWeakEmbedBUpd W₂]

@[rocq_alias dimsum.examples.heapUR.heapUR_trade_ptsto]
theorem heapUR_trade_ptsto (h : HeapState) (l : Loc) (v : RecVal) :
    ⊢ heapUR_trader W₁ W₂ O₁ O₂ -∗ ⌈heapUR_inv O₂ h @ᵂ W₂⌉ -∗
      ⌈l ↦[O₂] v @ᵂ W₂⌉ ==∗⌈W₁⌉
      heapUR_trader W₁ W₂ O₁ O₂ ∗ ⌈heapUR_inv O₂ h @ᵂ W₂⌉ ∗ ⌈l ↦[O₁] v @ᵂ W₁⌉ := by
  unfold heapUR_trader
  iintro ⟨%h₁,ht⟩ hh hl
  imod heapUR_heap_trader_equalize W₁ W₂ O₁ O₂ h₁ h $$ ht hh with ⟨ht,hh⟩
  unfold heapUR_heap_trader
  icases ht with ⟨hh₁,hbs⟩
  ihave %he := heapUR_lookup O₂ _ _ _ _ $$ hh hl
  have hp := (h_blocks_lookup_Some _ _ _).mpr ⟨lookup_heap_Some_elem_of_h_provs _ _ _ he,rfl⟩
  icases (bigSepM_lookup_acc hp).mp $$ hbs with ⟨hb,hc⟩
  unfold heapUR_block_trader
  icases hb with ⟨hd,hls⟩
  have hlook : (FiniteMap.kmap (Prod.mk l.1) (h_block h l.1) : GMap Loc RecVal) !! l = some v := by
    rw [lookup_kmap_block,ite_eq_left rfl,← h_block_lookup2,he]
  icases (bigSepM_lookup_acc hlook).mp $$ hls with ⟨hv,hc'⟩
  ihave ⟨hv,$⟩ := heapUR_ptsto_trader_trade W₁ W₂ O₁ O₂ l v $$ hl hv
  ihave hls := hc' $$ hv
  ihave hbs := hc $$ [$hd $hls]
  iframe
  itrivial

@[rocq_alias dimsum.examples.heapUR.heapUR_trade_dom]
theorem heapUR_trade_dom (h : HeapState) (p : Prov) (d : GSet Int) :
    ⊢ heapUR_trader W₁ W₂ O₁ O₂ -∗ ⌈heapUR_inv O₂ h @ᵂ W₂⌉ -∗
      ⌈p ⤚[O₂] d @ᵂ W₂⌉ ==∗⌈W₁⌉
      heapUR_trader W₁ W₂ O₁ O₂ ∗ ⌈heapUR_inv O₂ h @ᵂ W₂⌉ ∗ ⌈p ⤚[O₁] d @ᵂ W₁⌉ := by
  unfold heapUR_trader
  iintro ⟨%h₁,ht⟩ hh hd
  imod heapUR_heap_trader_equalize W₁ W₂ O₁ O₂ h₁ h $$ ht hh with ⟨ht,hh⟩
  unfold heapUR_heap_trader
  icases ht with ⟨hh₁,hbs⟩
  ihave %he := heapUR_lookup_dom O₂ _ _ _ _ $$ hh hd
  ihave %hp := heapUR_lookup_dom_prov O₂ _ _ _ _ $$ hh hd
  subst d
  have hb := (h_blocks_lookup_Some h p _).mpr ⟨hp,rfl⟩
  icases (bigSepM_lookup_acc hb).mp $$ hbs with ⟨hb,hc⟩
  unfold heapUR_block_trader
  icases hb with ⟨hp,hls⟩
  ihave ⟨hp,$⟩ := heapUR_dom_trader_trade W₁ W₂ O₁ O₂ p _ $$ hd hp
  ihave hbs := hc $$ [$hp $hls]
  iframe
  itrivial

@[rocq_alias dimsum.examples.heapUR.heapUR_trade_ptsto_big]
theorem heapUR_trade_ptsto_big (h : HeapState) (m : GMap Loc RecVal) :
    ⊢ heapUR_trader W₁ W₂ O₁ O₂ -∗ ⌈heapUR_inv O₂ h @ᵂ W₂⌉ -∗
      ⌈[∗map] l ↦ v ∈ m, l ↦[O₂] v @ᵂ W₂⌉ ==∗⌈W₁⌉
      heapUR_trader W₁ W₂ O₁ O₂ ∗ ⌈heapUR_inv O₂ h @ᵂ W₂⌉ ∗
      ⌈[∗map] l ↦ v ∈ m, l ↦[O₁] v @ᵂ W₁⌉ := by
  iintro ht hh hm
  iinduction m using LawfulFiniteMap.induction_on generalizing ht hh hm with
  | hemp =>
    iclear hm
    imodintro
    iframe
    imodintro @ᵂ
    rw [bigSepM_empty.to_eq]
    itrivial
  | hins l v m hl ih =>
    rw [(bigSepM_insert hl).to_eq,(bigSepM_insert hl).to_eq]
    icases hm with ⟨hv,hm⟩
    imod heapUR_trade_ptsto W₁ W₂ O₁ O₂ h l v $$ ht hh hv with ⟨ht,hh,$⟩
    iapply ih $$ ht hh hm

@[rocq_alias dimsum.examples.heapUR.heapUR_trade_block]
theorem heapUR_trade_block (h : HeapState) (p : Prov) (b : GMap Int RecVal) :
    ⊢ heapUR_trader W₁ W₂ O₁ O₂ -∗ ⌈heapUR_inv O₂ h @ᵂ W₂⌉ -∗
      ⌈p ↦∗[O₂] b @ᵂ W₂⌉ ==∗⌈W₁⌉
      heapUR_trader W₁ W₂ O₁ O₂ ∗ ⌈heapUR_inv O₂ h @ᵂ W₂⌉ ∗ ⌈p ↦∗[O₁] b @ᵂ W₁⌉ := by
  unfold heapUR_block
  iintro ht hh ⟨hd,hl⟩
  imod heapUR_trade_dom W₁ W₂ O₁ O₂ h p _ $$ ht hh hd with ⟨ht,hh,$⟩
  imod heapUR_trade_ptsto_big W₁ W₂ O₁ O₂ h _ $$ ht hh hl with $
  itrivial

@[rocq_alias dimsum.examples.heapUR.heapUR_trade_block_big]
theorem heapUR_trade_block_big (h : HeapState) (bs : GMap Prov (GMap Int RecVal)) :
    ⊢ heapUR_trader W₁ W₂ O₁ O₂ -∗ ⌈heapUR_inv O₂ h @ᵂ W₂⌉ -∗
      ⌈[∗map] p ↦ b ∈ bs, p ↦∗[O₂] b @ᵂ W₂⌉ ==∗⌈W₁⌉
      heapUR_trader W₁ W₂ O₁ O₂ ∗ ⌈heapUR_inv O₂ h @ᵂ W₂⌉ ∗
      ⌈[∗map] p ↦ b ∈ bs, p ↦∗[O₁] b @ᵂ W₁⌉ := by
  rw [(weak_embed_big_sepM W₂ _ _).to_eq,(weak_embed_big_sepM W₁ _ _).to_eq]
  iintro ht hh hbs
  imod big_sepM_impl_weak_bupd_frame W₁ _ (fun p b => iprop(⌈p ↦∗[O₁] b @ᵂ W₁⌉)) bs
    iprop(heapUR_trader W₁ W₂ O₁ O₂ ∗ ⌈heapUR_inv O₂ h @ᵂ W₂⌉)
    $$ hbs [] [$ht $hh] with ⟨$,hinv⟩
  · iintro !> %p %b %_ ⟨ht,hh⟩ hb
    imod heapUR_trade_block W₁ W₂ O₁ O₂ h p b $$ ht hh hb with ⟨$,$,$⟩
    itrivial
  imodintro
  iexact hinv

end Trade

/-! ## Switching direction (951–991) -/

@[rocq_alias dimsum.examples.heapUR.heapUR_ptsto_trader_switch]
theorem heapUR_ptsto_trader_switch [BIAffine PROP] (l : Loc) (v : RecVal) :
    ⊢ heapUR_ptsto_trader W₁ W₂ O₁ O₂ l v -∗ heapUR_ptsto_trader W₂ W₁ O₂ O₁ l v := by
  unfold heapUR_ptsto_trader
  iintro (hv|hv)
  · iright; iexact hv
  · ileft; iexact hv

@[rocq_alias dimsum.examples.heapUR.heapUR_dom_trader_switch]
theorem heapUR_dom_trader_switch [BIAffine PROP] (p : Prov) (d : GSet Int) :
    ⊢ heapUR_dom_trader W₁ W₂ O₁ O₂ p d -∗ heapUR_dom_trader W₂ W₁ O₂ O₁ p d := by
  unfold heapUR_dom_trader
  iintro (hd|hd)
  · iright; iexact hd
  · ileft; iexact hd

@[rocq_alias dimsum.examples.heapUR.heapUR_block_trader_switch]
theorem heapUR_block_trader_switch [BIAffine PROP] (p : Prov) (b : GMap Int RecVal) :
    ⊢ heapUR_block_trader W₁ W₂ O₁ O₂ p b -∗ heapUR_block_trader W₂ W₁ O₂ O₁ p b := by
  unfold heapUR_block_trader
  iintro ⟨hd,hls⟩
  isplitl [hd]
  · iapply heapUR_dom_trader_switch W₁ W₂ O₁ O₂ _ _ $$ hd
  iapply (bigSepM_mono (fun _ => ?_)) $$ hls
  iintro hv
  iapply heapUR_ptsto_trader_switch W₁ W₂ O₁ O₂ _ _ $$ hv

@[rocq_alias dimsum.examples.heapUR.heapUR_trader_switch]
theorem heapUR_trader_switch [BIUpdate PROP] [BIAffine PROP] [BiWeakEmbedBUpd W₁] [BiWeakEmbedBUpd W₂]
    (h : HeapState) :
    ⊢ heapUR_trader W₁ W₂ O₁ O₂ -∗
      ⌈heapUR_inv O₂ h @ᵂ W₂⌉ ==∗⌈W₁⌉
      heapUR_trader W₂ W₁ O₂ O₁ ∗ ⌈heapUR_inv O₁ h @ᵂ W₁⌉ := by
  unfold heapUR_trader
  iintro ⟨%h₁,ht⟩ hh₂
  imod heapUR_heap_trader_equalize W₁ W₂ O₁ O₂ h₁ h $$ ht hh₂ with ⟨ht,hh₂⟩
  unfold heapUR_heap_trader
  icases ht with ⟨hh₁,hbs⟩
  imodintro
  iframe hh₁
  iexists h
  iframe hh₂
  iapply (bigSepM_mono (fun _ => ?_)) $$ hbs
  iintro hb
  iapply heapUR_block_trader_switch W₁ W₂ O₁ O₂ _ _ $$ hb

end Trader

section Broker
open Iris.ProofMode
variable {PROP₁ : Type _} {PROP₂ : Type _} {PROP : Type _}
  [BI PROP₁] [BI PROP₂] [BI PROP] [BIUpdate PROP₁] [BIUpdate PROP₂]
  (W₁ : BiWeakEmbed PROP₁ PROP) (W₂ : BiWeakEmbed PROP₂ PROP)
  (O₁ : BiOwn PROP₁ heapUR) (O₂ : BiOwn PROP₂ heapUR)
local bi PROP

/-! ## Matching heaps and outstanding locations (1159–1308) -/

@[rocq_alias dimsum.examples.heapUR.heapUR_broker]
def heapUR_broker (ls : List Loc) : PROP :=
  iprop(∃ h, ⌈heapUR_inv O₁ h @ᵂ W₁⌉ ∗ ⌈heapUR_inv O₂ h @ᵂ W₂⌉ ∗
    ⌈[∗list] l ∈ ls, ∃ v, l ↦[O₁] v @ᵂ W₁⌉)

@[rocq_alias dimsum.examples.heapUR.heapUR_broker_open]
theorem heapUR_broker_open [BIAffine PROP] (h : HeapState) :
    ⊢ ⌈heapUR_inv O₁ h @ᵂ W₁⌉ -∗ ⌈heapUR_inv O₂ h @ᵂ W₂⌉ -∗ heapUR_broker W₁ W₂ O₁ O₂ [] := by
  unfold heapUR_broker
  iintro hh₁ hh₂
  iexists h
  iframe
  rw [bigSepL_nil.to_eq,(weak_embed_emp W₁).to_eq]
  itrivial

@[rocq_alias dimsum.examples.heapUR.heapUR_broker_pawn]
theorem heapUR_broker_pawn [BIUpdate PROP] [BIAffine PROP] [BIAffine PROP₁]
    (l : Loc) (v v' : RecVal) (ls : List Loc) :
    ⊢ heapUR_broker W₁ W₂ O₁ O₂ ls -∗ ⌈l ↦[O₁] v @ᵂ W₁⌉ -∗
      ⌈l ↦[O₂] v' @ᵂ W₂⌉ ==∗⌈W₂⌉
      ⌜v' = v⌝ ∗ heapUR_broker W₁ W₂ O₁ O₂ (l::ls) ∗ ⌈l ↦[O₂] v @ᵂ W₂⌉ := by
  unfold heapUR_broker
  iintro ⟨%h,hh₁,hh₂,hs⟩ hp₁ hp₂
  ihave %he := heapUR_lookup O₁ h l _ v $$ hh₁ hp₁
  ihave %he' := heapUR_lookup O₂ h l _ v' $$ hh₂ hp₂
  obtain rfl := Option.some.inj (he'.symm.trans he)
  imodintro
  isplit
  · ipureintro; rfl
  iframe hp₂
  iexists h
  iframe hh₁ hh₂
  rw [bigSepL_cons.to_eq]
  iframe hp₁ hs

@[rocq_alias dimsum.examples.heapUR.heapUR_broker_pawn_against_block]
theorem heapUR_broker_pawn_against_block [BIUpdate PROP] [BIAffine PROP] [BIAffine PROP₁]
    (l : Loc) (v : RecVal) (b : GMap Int RecVal) (ls : List Loc) :
    ⊢ heapUR_broker W₁ W₂ O₁ O₂ ls -∗ ⌈l ↦[O₁] v @ᵂ W₁⌉ -∗
      ⌈l.1 ↦∗[O₂] b @ᵂ W₂⌉ ==∗⌈W₂⌉
      ⌜b !! l.2 = some v⌝ ∗ heapUR_broker W₁ W₂ O₁ O₂ (l::ls) ∗ ⌈l.1 ↦∗[O₂] b @ᵂ W₂⌉ := by
  unfold heapUR_broker
  iintro ⟨%h,hh₁,hh₂,hs⟩ hp₁ hp₂
  ihave %hb := heapUR_lookup_block O₂ h l.1 _ b $$ hh₂ hp₂
  ihave %he := heapUR_lookup O₁ h l _ v $$ hh₁ hp₁
  imodintro
  isplit
  · ipureintro; rw [← hb,h_block_lookup,he]
  iframe hp₂
  iexists h
  iframe hh₁ hh₂
  rw [bigSepL_cons.to_eq]
  iframe hp₁ hs

section Update
variable [BIUpdate PROP] [BIAffine PROP] [BiWeakEmbedBUpd W₁] [BiWeakEmbedBUpd W₂]

@[rocq_alias dimsum.examples.heapUR.heapUR_broker_update]
theorem heapUR_broker_update [BIAffine PROP₁] (p : Loc) (b b' : RecVal) (ps : List Loc) (hp : p ∈ ps) :
    ⊢ ⌈{W₁}⌉ -∗ ⌈{W₂}⌉ -∗ heapUR_broker W₁ W₂ O₁ O₂ ps -∗ ⌈p ↦[O₂] b @ᵂ W₂⌉ ==∗
      heapUR_broker W₁ W₂ O₁ O₂ ps ∗ ⌈p ↦[O₂] b' @ᵂ W₂⌉ ∗ ⌈{W₁}⌉ ∗ ⌈{W₂}⌉ := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hp
  unfold heapUR_broker
  iintro ht₁ ht₂ ⟨%h,hh₁,hh₂,hs⟩ hp
  iapply weak_embed_bupd_elim W₂ $$ ht₂
  imod heapUR_update O₂ b' h p b $$ hh₂ hp with ⟨hh₂,hp₂⟩
  imodintro
  iintro ht₂
  icases (bigSepL_lookup_acc (PROP := PROP₁) hi).mp.trans (sep_mono_right (forall_elim p))
    $$ hs with ⟨⟨%v,hv⟩,hs⟩
  iapply weak_embed_bupd_elim W₁ $$ ht₁
  imod heapUR_update O₁ b' h p v $$ hh₁ hv with ⟨hh₁,hp₁⟩
  imodintro
  iintro ht₁
  imodintro
  iframe hp₂ ht₁ ht₂
  iexists (heap_update h p b')
  iframe hh₁ hh₂
  ihave hs := hs $$ [$hp₁]
  obtain ⟨hlt,he⟩ := List.getElem_of_getElem? hi
  rw [← he,List.set_getElem_self hlt]
  iexact hs

@[rocq_alias dimsum.examples.heapUR.heapUR_broker_update_in_block]
theorem heapUR_broker_update_in_block [BIAffine PROP₁] (v' : RecVal) (b : GMap Int RecVal)
    (l : Loc) (ls : List Loc) (hl : l ∈ ls) :
    ⊢ ⌈{W₁}⌉ -∗ ⌈{W₂}⌉ -∗ heapUR_broker W₁ W₂ O₁ O₂ ls -∗ ⌈l.1 ↦∗[O₂] b @ᵂ W₂⌉ ==∗
      heapUR_broker W₁ W₂ O₁ O₂ ls ∗ ⌈l.1 ↦∗[O₂] (<[l.2 := v']>b) @ᵂ W₂⌉ ∗ ⌈{W₁}⌉ ∗ ⌈{W₂}⌉ := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hl
  unfold heapUR_broker
  iintro ht₁ ht₂ ⟨%h,hh₁,hh₂,hs⟩ hp
  icases (bigSepL_lookup_acc_impl (PROP := PROP₁) hi).trans
    (sep_mono_right (forall_elim (fun (_ : Nat) (k : Loc) => iprop(∃ w, k ↦[O₁] w))))
    $$ hs with ⟨⟨%v,hv⟩,hs⟩
  ihave %he := heapUR_lookup O₁ h l _ v $$ hh₁ hv
  iapply weak_embed_bupd_elim W₂ $$ ht₂
  imod heapUR_update_in_block O₂ v' h l b (Option.isSome_of_eq_some he) $$ hh₂ hp with ⟨hh₂,hp₂⟩
  imodintro
  iintro ht₂
  iapply weak_embed_bupd_elim W₁ $$ ht₁
  imod heapUR_update O₁ v' h l v $$ hh₁ hv with ⟨hh₁,hp₁⟩
  imodintro
  iintro ht₁
  imodintro
  iframe hp₂ ht₁ ht₂
  iexists (heap_update h l v')
  iframe hh₁ hh₂
  iapply hs $$ [] [hp₁]
  · imodintro @ᵂ
    iintro !> %k %y %_ %_ hy
    iexact hy
  dsimp only
  iframe hp₁

end Update

@[rocq_alias dimsum.examples.heapUR.heapUR_broker_redeem]
theorem heapUR_broker_redeem [BIAffine PROP] (p : Loc) (b : RecVal) (ps : List Loc) :
    ⊢ heapUR_broker W₁ W₂ O₁ O₂ (p::ps) -∗ ⌈p ↦[O₂] b @ᵂ W₂⌉ -∗
      heapUR_broker W₁ W₂ O₁ O₂ ps ∗ ⌈p ↦[O₁] b @ᵂ W₁⌉ ∗ ⌈p ↦[O₂] b @ᵂ W₂⌉ := by
  unfold heapUR_broker
  rw [bigSepL_cons.to_eq]
  iintro ⟨%h,hh₁,hh₂,⟨%v,hp₁⟩,hs⟩ hp₂
  ihave %hv := heapUR_lookup O₁ h p _ v $$ hh₁ hp₁
  ihave %hb := heapUR_lookup O₂ h p _ b $$ hh₂ hp₂
  obtain rfl := Option.some.inj (hv.symm.trans hb)
  iframe hp₁ hp₂
  iexists h
  iframe

@[rocq_alias dimsum.examples.heapUR.heapUR_broker_redeem_against_block]
theorem heapUR_broker_redeem_against_block [BIAffine PROP] (l : Loc) (b : GMap Int RecVal)
    (ls : List Loc) (v : RecVal) (hb : b !! l.2 = some v) :
    ⊢ heapUR_broker W₁ W₂ O₁ O₂ (l::ls) -∗ ⌈l.1 ↦∗[O₂] b @ᵂ W₂⌉ -∗
      heapUR_broker W₁ W₂ O₁ O₂ ls ∗ ⌈l ↦[O₁] v @ᵂ W₁⌉ ∗ ⌈l.1 ↦∗[O₂] b @ᵂ W₂⌉ := by
  unfold heapUR_broker
  rw [bigSepL_cons.to_eq]
  iintro ⟨%h,hh₁,hh₂,⟨%v',hp₁⟩,hs⟩ hp₂
  ihave %hl := heapUR_lookup O₁ h l _ v' $$ hh₁ hp₁
  ihave %he := heapUR_lookup_block O₂ h l.1 _ b $$ hh₂ hp₂
  rw [h_block_lookup2,he,hb] at hl
  obtain rfl := Option.some.inj hl
  iframe hp₁ hp₂
  iexists h
  iframe

@[rocq_alias dimsum.examples.heapUR.heapUR_broker_close]
theorem heapUR_broker_close [BIAffine PROP] :
    ⊢ heapUR_broker W₁ W₂ O₁ O₂ [] -∗
      ∃ h, ⌈heapUR_inv O₁ h @ᵂ W₁⌉ ∗ ⌈heapUR_inv O₂ h @ᵂ W₂⌉ := by
  unfold heapUR_broker
  iintro ⟨%h,hh₁,hh₂,-⟩
  iexists h
  iframe

@[rocq_alias dimsum.examples.heapUR.heapUR_broker_NoDup]
theorem heapUR_broker_NoDup [BIAffine PROP] [BIAffine PROP₁] (ls : List Loc) :
    ⊢ heapUR_broker W₁ W₂ O₁ O₂ ls -∗ ⌜ls.Nodup⌝ := by
  unfold heapUR_broker
  iintro ⟨%h,-,-,hs⟩
  rw [List.nodup_iff_eq_of_getElem_eq]
  iintro %i %j %hi %hj %he
  by_cases e : j = i
  · ipureintro; exact e.symm
  have hi' := List.getElem?_eq_getElem hi
  have hj' := (List.getElem?_eq_getElem hj).trans (congrArg some he.symm)
  icases (bigSepL_delete (PROP := PROP₁) hi').mp $$ hs with ⟨⟨%v,hp⟩,hs⟩
  icases (bigSepL_delete (PROP := PROP₁) hj').mp $$ hs with ⟨hq,-⟩
  ihave ⟨%w,hq⟩ := hq $$ []
  · ipureintro; exact e
  ihave %hf := heapUR_ptsto_excl O₁ _ v w $$ hp hq
  exact hf.elim

@[rocq_alias dimsum.examples.heapUR.heapUR_broker_intro]
theorem heapUR_broker_intro [BIAffine PROP] (h : HeapState) (ls : List Loc) :
    ⊢ ⌈heapUR_inv O₁ h @ᵂ W₁⌉ -∗ ⌈heapUR_inv O₂ h @ᵂ W₂⌉ -∗
      ⌈[∗list] l ∈ ls, ∃ v, l ↦[O₁] v @ᵂ W₁⌉ -∗ heapUR_broker W₁ W₂ O₁ O₂ ls := by
  unfold heapUR_broker
  iintro hh₁ hh₂ hs
  iexists h
  iframe

@[rocq_alias dimsum.examples.heapUR.heapUR_broker_elim]
theorem heapUR_broker_elim [BIAffine PROP] (ls : List Loc) :
    ⊢ heapUR_broker W₁ W₂ O₁ O₂ ls -∗
      ∃ h, ⌈heapUR_inv O₁ h @ᵂ W₁⌉ ∗ ⌈heapUR_inv O₂ h @ᵂ W₂⌉ ∗
        ⌈[∗list] l ∈ ls, ∃ v, l ↦[O₁] v @ᵂ W₁⌉ := by
  unfold heapUR_broker
  iintro hb
  iexact hb

end Broker

attribute [irreducible] heapUR_broker

end DimSum.Examples
