/-
DimSum, dimsum_examples/heapUR.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import Iris.Algebra.HeapView
public import DimSum.Iris.BiOwn
public import DimSum.Iris.WeakEmbed
public import DimSum.Examples.Rec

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

instance : Shrink.{0,0} (HeapView Loc (Agree RecVal) (GMap Loc)) := by solve_shrink
instance : Shrink.{0,0} (HeapView Prov (Agree (GSet Int)) (GMap Prov)) := by solve_shrink

@[rocq_alias dimsum.examples.heapUR.heapUR_shrink]
instance heapUR_shrink : Shrink.{0,0} heapUR := by solve_shrink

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
  induction h' using LawfulFiniteMap.induction_on with
  | hemp =>
    rw [map_empty_union]
    iintro hh
    imodintro
    iframe
    iapply bigSepM_empty.mpr
    itrivial
  | hins l v h' hl ih =>
    obtain ⟨hl', hd'⟩ := (disjoint_insert_left_iff hl).mp hd
    rw [← insert_union_l]
    iintro hh
    imod ih hd' $$ hh with ⟨hh,hb⟩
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
  induction h' using LawfulFiniteMap.induction_on with
  | hemp =>
    iintro _ _
    ipureintro
    intro k v hk
    simp [get?_empty] at hk
  | hins l v h' hl ih =>
    iintro hh hb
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
  induction m using LawfulFiniteMap.induction_on generalizing m' h with
  | hemp =>
    rw [dom_empty_L] at hd
    rw [dom_empty_inv_L _ hd,map_union_weak_empty]
    iintro hh hb
    imodintro
    iframe
  | hins l v m hl ih =>
    have hd' : (FiniteMap.dom_set (delete m' l) : GSet Loc) = FiniteMap.dom_set m := by
      rw [dom_delete_L,hd,← dom_delete_L,delete_insert_cancel hl]
    obtain ⟨v',hl'⟩ : ∃ v', m' !! l = some v' := by
      rw [← Option.isSome_iff_exists,← mem_dom_set (S := GSet Loc),hd,mem_dom_set,get?_insert_eq rfl]
      rfl
    iintro hh hb
    icases (bigSepM_insert hl).mp $$ hb with ⟨hv,hb⟩
    ihave %hv' := heapUR_ptsto_auth_lookup O h l _ v $$ hh hv
    imod ih _ h hd' $$ hh hb with ⟨hh,hb⟩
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
  induction h' using LawfulFiniteMap.induction_on with
  | hemp =>
    rw [show PartialMap.difference h ∅ = h from map_difference_empty h]
    iintro hh hb
    icases bigSepM_empty.mp $$ hb with -
    imodintro
    iframe
  | hins l v h' hl ih =>
    rw [show PartialMap.difference h (<[l := v]>h') = delete (PartialMap.difference h h') l from
      (delete_difference h h' l v).symm]
    iintro hh hb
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

local instance pairProvInj (p : Prov) : Inj Eq Eq (Prod.mk p : Int → Loc) :=
  ⟨fun _ _ e => (Prod.mk.inj e).2⟩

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
  iapply (big_sepS_dom (S := GSet Int) (fun i => iprop(∃ v, (l.1,i) ↦[O] v)) (zero_block n)).mpr
  iapply (big_sepM_zero_block n (fun i _ => iprop(∃ v, (l.1,i) ↦[O] v))).mpr $$ hb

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
  have hne : p ≠ l.1 := fun e => hp (e.symm ▸ h.heap_wf l hl.2)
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
  induction xs generalizing ls h with
  | nil =>
    obtain ⟨rfl,rfl⟩ := ha
    iintro hh
    imodintro
    iframe
    iapply bigSepL2_nil.mpr
    itrivial
  | cons x xs ih =>
    obtain ⟨l,ls,rfl,hf,ha⟩ := ha
    iintro hh
    imod heapUR_alloc O h l x hf $$ hh with ⟨hh,hb⟩
    imod ih _ _ ha $$ hh with ⟨hh,hbs⟩
    imodintro
    iframe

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
  induction bs using LawfulFiniteMap.induction_on generalizing h with
  | hemp =>
    rw [heap_from_blocks_empty,heap_merge_left_id.left_id]
    iintro hh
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
    iintro hh
    imod ih h hd' $$ hh with ⟨hh,hbs⟩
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
  rw [← he,← h_block_lookup2,hl]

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
      exact h_heap_difference_block h l.1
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
  induction szs generalizing h ls with
  | nil =>
    iintro hh hs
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
    iintro hh hs
    icases bigSepL2_cons_inv_right.mp $$ hs with ⟨%l,%ls',%he,hb,hs⟩
    subst ls
    obtain ⟨hp,ho⟩ := hls l (by simp)
    icases (heapUR_uninit_block_eq O _ _ _).mp $$ hb with ⟨%b,%hd,hb⟩
    ihave %he := heapUR_lookup_block O _ _ _ _ $$ hh hb
    subst b
    imod heapUR_free O l h _ $$ hh hb with ⟨hh,hb⟩
    imod ih _ ls' (fun k hk => hls k (.tail _ hk)) $$ hh hs with ⟨%h',%hf,hh,hs⟩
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
  induction ls generalizing h bs with
  | nil =>
    change h' = h at hf
    subst h'
    simp only [List.map_nil]
    iintro hh hs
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
    iintro hh hs
    icases bigSepL2_cons_inv_left.mp $$ hs with ⟨%b,%bs',%he,hb,hs⟩
    subst bs
    ihave %he := heapUR_lookup_block O _ _ _ _ $$ hh hb
    imod heapUR_free O x.1 h _ $$ hh hb with ⟨hh,hb⟩
    imod ih _ bs' (fun k hk => hls k (.tail _ hk)) hf $$ hh hs with ⟨%hd,hh,hs⟩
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
  unfold heapUR_init heapUR_inv heapUR_ptsto_auth heapUR_dom_auth heapUR_heap_inj heapUR_dom_inj
  rw [Prod.mk_split,h_blocks_empty]
  change _ ⊢ bi_own O (HeapView.Auth (.own 1) (PartialMap.map toAgree (∅ : GMap Loc RecVal)),
    UORA.unit) ∗ _
  rw [map_empty,map_empty,map_empty]
  exact (bi_own_op O _ _).mp

end Blocks

attribute [irreducible] heapUR_ptsto heapUR_dom heapUR_inv

end DimSum.Examples
