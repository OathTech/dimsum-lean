/-
DimSum, dimsum_examples/memUR.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import Iris.Algebra.HeapView
public import DimSum.Iris.BiOwn
public import DimSum.Iris.WeakEmbed
public import DimSum.Examples.Asm
public import DimSum.Stdpp.Union
public import DimSum.Stdpp.KMap

/-! Assembly memory ownership and trading. -/

@[expose] public section

noncomputable section
namespace DimSum.Examples

open Iris Iris.Std Iris.ORA Iris.BI Iris.BI.BIBase Iris.Std.PartialMap
  Iris.Std.LawfulPartialMap Iris.Std.LawfulFiniteMap Iris.Std.LawfulFiniteSet
  BigSepL BigSepL2 BigSepM BigSepS
local stepindex Nat

/-! ## Authoritative memory and fragments (10–34) -/

instance : OFE Int := OFE.ofDiscrete _
instance : OFE.Discrete Int := ⟨fun h => h⟩

@[rocq_alias dimsum.examples.memUR.memUR]
abbrev memUR := HeapView Int (Agree (Option Int)) (GMap Int)

@[instance, rocq_alias dimsum.examples.memUR.memUR_shrink]
opaque memUR_shrink : Shrink.{0,0} memUR := by solve_shrink

section Memory
variable {PROP : Type _} [BI PROP] [BIUpdate PROP] (O : BiOwn PROP memUR)
local bi PROP

@[rocq_alias dimsum.examples.memUR.memUR_inj]
def memUR_inj (m : HeapView Int (Agree (Option Int)) (GMap Int)) : PROP :=
  bi_own O m

@[rocq_alias dimsum.examples.memUR.memUR_auth]
def memUR_auth (mem : GMap Int (Option Int)) : PROP :=
  memUR_inj O (HeapView.Auth (.own 1) (PartialMap.map toAgree mem))

@[rocq_alias dimsum.examples.memUR.memUR_ptsto]
def memUR_ptsto (a : Int) (dq : DFrac) (v : Option Int) : PROP :=
  memUR_inj O (HeapView.Frag a dq (toAgree v))

@[rocq_alias dimsum.examples.memUR.memUR_inv]
def memUR_inv (mem : GMap Int (Option Int)) : PROP :=
  memUR_auth O mem

scoped notation:65 a:66 " ↦[" O "]ₘ " v:66 => memUR_ptsto O a (DFrac.own 1) v
scoped notation:65 a:66 " ↦[" O "]ₘ{" dq "} " v:66 => memUR_ptsto O a dq v

/-! ## Internal authority lemmas (36–144) -/

@[rocq_alias dimsum.examples.memUR.memUR_auth_ext]
theorem memUR_auth_ext (mem mem' : GMap Int (Option Int)) (e : mem = mem') :
    memUR_auth O mem ⊢ memUR_auth O mem' := e ▸ .rfl

@[rocq_alias dimsum.examples.memUR.memUR_auth_alloc]
theorem memUR_auth_alloc (mem : GMap Int (Option Int)) (a : Int) (v : Option Int)
    (ha : mem !! a = none) :
    memUR_auth O mem ⊢ |==> (memUR_auth O (<[a := v]>mem) ∗ a ↦[O]ₘ v) := by
  unfold memUR_auth memUR_ptsto memUR_inj
  rw [map_insert]
  refine Entails.trans ?_ (bupd_mono (bi_own_op O _ _).mp)
  exact bi_own_bupd O _ _ (HeapView.update_one_alloc (by rw [get?_map, ha]; rfl)
    DFrac.valid_own_one Agree.toAgree_valid)

@[rocq_alias dimsum.examples.memUR.memUR_auth_alloc_big]
theorem memUR_auth_alloc_big (mem' mem : GMap Int (Option Int)) (hd : mem' ##ₘ mem) :
    ⊢ memUR_auth O mem ==∗
      memUR_auth O (mem' ∪ₘ mem) ∗ [∗map] a ↦ v ∈ mem', a ↦[O]ₘ v := by
  induction mem' using LawfulFiniteMap.induction_on with
  | hemp =>
    rw [map_empty_union]
    iintro hm
    imodintro
    iframe
    iapply bigSepM_empty.mpr
    itrivial
  | hins a v mem' ha ih =>
    obtain ⟨ha', hd'⟩ := (disjoint_insert_left_iff ha).mp hd
    rw [← insert_union_l]
    iintro hm
    imod ih hd' $$ hm with ⟨hm,hb⟩
    imod memUR_auth_alloc O _ a v ((lookup_union_None _ _ _).mpr ⟨ha,ha'⟩) $$ hm with ⟨hm,hv⟩
    imodintro
    iframe
    iapply (bigSepM_insert ha).mpr
    iframe

@[rocq_alias dimsum.examples.memUR.memUR_auth_lookup]
theorem memUR_auth_lookup (mem : GMap Int (Option Int)) (a : Int) (dq : DFrac) (v : Option Int) :
    ⊢ memUR_auth O mem -∗ a ↦[O]ₘ{dq} v -∗ ⌜mem !! a = some v⌝ := by
  unfold memUR_auth memUR_ptsto memUR_inj
  refine wand_intro (wand_intro ((sep_mono emp_sep.mp .rfl).trans
    ((bi_own_op O _ _).mpr.trans ((bi_own_valid O _).trans (pure_mono ?_)))))
  intro hv
  obtain ⟨w,_,_,hw,_,hi⟩ := HeapView.auth_op_frag_valid_total_discrete_iff hv
  rw [get?_map,Option.map_eq_some_iff] at hw
  obtain ⟨v',hv',rfl⟩ := hw
  exact (Agree.toAgree_included.mp hi).symm ▸ hv'

@[rocq_alias dimsum.examples.memUR.memUR_auth_lookup_big]
theorem memUR_auth_lookup_big (mem mem' : GMap Int (Option Int)) (dq : DFrac) :
    ⊢ memUR_auth O mem -∗ ([∗map] a ↦ v ∈ mem', a ↦[O]ₘ{dq} v) -∗
      ⌜PartialMap.submap mem' mem⌝ := by
  induction mem' using LawfulFiniteMap.induction_on with
  | hemp =>
    iintro _ _
    ipureintro
    intro k v hk
    simp [get?_empty] at hk
  | hins a v mem' ha ih =>
    iintro hm hb
    icases (bigSepM_insert ha).mp $$ hb with ⟨hv,hb⟩
    ihave %hs := ih $$ hm hb
    ihave %hav := memUR_auth_lookup O mem a dq v $$ hm hv
    ipureintro
    exact insert_subseteq_l _ _ _ _ hav hs

@[rocq_alias dimsum.examples.memUR.memUR_auth_update]
theorem memUR_auth_update (v' : Option Int) (mem : GMap Int (Option Int)) (a : Int) (v : Option Int) :
    memUR_auth O mem ∗ a ↦[O]ₘ v ⊢ |==>
      (memUR_auth O (<[a := v']>mem) ∗ a ↦[O]ₘ v') := by
  unfold memUR_auth memUR_ptsto memUR_inj
  rw [map_insert]
  refine (bi_own_op O _ _).mpr.trans (Entails.trans ?_ (bupd_mono (bi_own_op O _ _).mp))
  exact bi_own_bupd O _ _ (HeapView.update_replace Agree.toAgree_valid)

@[rocq_alias dimsum.examples.memUR.memUR_auth_update_big]
theorem memUR_auth_update_big (m' mem m : GMap Int (Option Int))
    (hd : (FiniteMap.dom_set m' : GSet Int) = FiniteMap.dom_set m) :
    ⊢ memUR_auth O mem -∗ ([∗map] a ↦ v ∈ m, a ↦[O]ₘ v) ==∗
      memUR_auth O (m' ∪ₘ mem) ∗ ([∗map] a ↦ v ∈ m', a ↦[O]ₘ v) := by
  induction m using LawfulFiniteMap.induction_on generalizing m' mem with
  | hemp =>
    rw [dom_empty_L] at hd
    rw [dom_empty_inv_L _ hd,map_empty_union]
    iintro hm hb
    imodintro
    iframe
  | hins a v m ha ih =>
    have hd' : (FiniteMap.dom_set (delete m' a) : GSet Int) = FiniteMap.dom_set m := by
      rw [dom_delete_L,hd,← dom_delete_L,delete_insert_cancel ha]
    obtain ⟨v',ha'⟩ : ∃ v', m' !! a = some v' := by
      rw [← Option.isSome_iff_exists,← mem_dom_set (S := GSet Int),hd,mem_dom_set,get?_insert_eq rfl]
      rfl
    iintro hm hb
    icases bigSepM_insert_delete.mp $$ hb with ⟨hv,hb⟩
    rw [delete_of_get? ha]
    imod ih _ mem hd' $$ hm hb with ⟨hm,hb⟩
    imod memUR_auth_update O v' _ a v $$ [$hm $hv] with ⟨hm,hv⟩
    rw [insert_union_l,insert_delete,insert_id _ _ _ ha']
    imodintro
    iframe
    iapply (bigSepM_delete ha').mpr
    iframe

@[rocq_alias dimsum.examples.memUR.memUR_auth_free]
theorem memUR_auth_free (mem : GMap Int (Option Int)) (a : Int) (v : Option Int) :
    memUR_auth O mem ∗ a ↦[O]ₘ v ⊢ |==> memUR_auth O (delete mem a) := by
  unfold memUR_auth memUR_ptsto memUR_inj
  rw [map_delete]
  exact (bi_own_op O _ _).mpr.trans (bi_own_bupd O _ _ HeapView.update_one_delete)

@[rocq_alias dimsum.examples.memUR.memUR_ptsto_auth_free_big]
theorem memUR_ptsto_auth_free_big (mem' mem : GMap Int (Option Int)) :
    ⊢ memUR_auth O mem -∗ ([∗map] a ↦ v ∈ mem', a ↦[O]ₘ v) ==∗
      memUR_auth O (PartialMap.difference mem mem') := by
  induction mem' using LawfulFiniteMap.induction_on with
  | hemp =>
    rw [show PartialMap.difference mem ∅ = mem from map_difference_empty mem]
    iintro hm hb
    icases bigSepM_empty.mp $$ hb with -
    imodintro
    iframe
  | hins a v mem' ha ih =>
    rw [show PartialMap.difference mem (<[a := v]>mem') = delete (PartialMap.difference mem mem') a from
      (delete_difference mem mem' a v).symm]
    iintro hm hb
    icases (bigSepM_insert ha).mp $$ hb with ⟨hv,hb⟩
    imod ih $$ hm hb with hm
    iapply memUR_auth_free O _ a v $$ [$hm $hv]

/-! ## Client rules and initialization (146–221) -/

@[rocq_alias dimsum.examples.memUR.memUR_ptsto_excl]
theorem memUR_ptsto_excl (a : Int) (v₁ v₂ : Option Int) :
    ⊢ a ↦[O]ₘ v₁ -∗ a ↦[O]ₘ v₂ -∗ False := by
  unfold memUR_ptsto memUR_inj
  refine wand_intro (wand_intro ((sep_mono emp_sep.mp .rfl).trans
    ((bi_own_op O _ _).mpr.trans ((bi_own_valid O _).trans (pure_mono ?_)))))
  intro h
  exact DFrac.own_whole_exclusive.exclusive0_l _ (HeapView.frag_op_valid_iff.mp h).1.validN

@[rocq_alias dimsum.examples.memUR.memUR_alloc]
theorem memUR_alloc (mem : GMap Int (Option Int)) (a : Int) (v : Option Int) (ha : mem !! a = none) :
    ⊢ memUR_inv O mem ==∗ memUR_inv O (<[a := v]>mem) ∗ a ↦[O]ₘ v :=
  entails_wand (memUR_auth_alloc O mem a v ha)

@[rocq_alias dimsum.examples.memUR.memUR_alloc_big]
theorem memUR_alloc_big (mem' mem : GMap Int (Option Int)) (hd : mem' ##ₘ mem) :
    ⊢ memUR_inv O mem ==∗ memUR_inv O (mem' ∪ₘ mem) ∗ [∗map] a ↦ v ∈ mem', a ↦[O]ₘ v :=
  memUR_auth_alloc_big O mem' mem hd

@[rocq_alias dimsum.examples.memUR.memUR_lookup]
theorem memUR_lookup (mem : GMap Int (Option Int)) (a : Int) (dq : DFrac) (v : Option Int) :
    ⊢ memUR_inv O mem -∗ a ↦[O]ₘ{dq} v -∗ ⌜mem !! a = some v⌝ :=
  memUR_auth_lookup O mem a dq v

@[rocq_alias dimsum.examples.memUR.memUR_lookup_big]
theorem memUR_lookup_big (mem m : GMap Int (Option Int)) (dq : DFrac) :
    ⊢ memUR_inv O mem -∗ ([∗map] a ↦ v ∈ m, a ↦[O]ₘ{dq} v) -∗ ⌜PartialMap.submap m mem⌝ :=
  memUR_auth_lookup_big O mem m dq

@[rocq_alias dimsum.examples.memUR.memUR_update]
theorem memUR_update (v' : Option Int) (mem : GMap Int (Option Int)) (a : Int) (v : Option Int) :
    ⊢ memUR_inv O mem -∗ a ↦[O]ₘ v ==∗ memUR_inv O (<[a := v']>mem) ∗ a ↦[O]ₘ v' :=
  entails_wand (wand_intro (memUR_auth_update O v' mem a v))

@[rocq_alias dimsum.examples.memUR.memUR_update_big]
theorem memUR_update_big (m' mem m : GMap Int (Option Int))
    (hd : (FiniteMap.dom_set m' : GSet Int) = FiniteMap.dom_set m) :
    ⊢ memUR_inv O mem -∗ ([∗map] a ↦ v ∈ m, a ↦[O]ₘ v) ==∗
      memUR_inv O (m' ∪ₘ mem) ∗ [∗map] a ↦ v ∈ m', a ↦[O]ₘ v :=
  memUR_auth_update_big O m' mem m hd

@[rocq_alias dimsum.examples.memUR.memUR_free]
theorem memUR_free (a : Int) (mem : GMap Int (Option Int)) (v : Option Int) :
    ⊢ memUR_inv O mem -∗ a ↦[O]ₘ v ==∗ memUR_inv O (delete mem a) :=
  entails_wand (wand_intro (memUR_auth_free O mem a v))

@[rocq_alias dimsum.examples.memUR.memUR_free_big]
theorem memUR_free_big (mem' mem : GMap Int (Option Int)) :
    ⊢ memUR_inv O mem -∗ ([∗map] a ↦ v ∈ mem', a ↦[O]ₘ v) ==∗
      memUR_inv O (PartialMap.difference mem mem') :=
  memUR_ptsto_auth_free_big O mem' mem

@[rocq_alias dimsum.examples.memUR.memUR_init]
def memUR_init : memUR :=
  HeapView.Auth (.own 1) (PartialMap.map toAgree (∅ : GMap Int (Option Int)))

@[rocq_alias dimsum.examples.memUR.memUR_init_valid]
theorem memUR_init_valid : ✓ memUR_init := HeapView.auth_one_valid

@[rocq_alias dimsum.examples.memUR.memUR_init_own]
theorem memUR_init_own : bi_own O memUR_init ⊢ memUR_inv O ∅ := .rfl

end Memory

attribute [irreducible] memUR_ptsto memUR_inv

section Trader
variable {PROP₁ : Type _} {PROP₂ : Type _} {PROP : Type _}
  [BI PROP₁] [BI PROP₂] [BI PROP] [BIUpdate PROP₁] [BIUpdate PROP₂]
  (W₁ : BiWeakEmbed PROP₁ PROP) (W₂ : BiWeakEmbed PROP₂ PROP)
  (O₁ : BiOwn PROP₁ memUR) (O₂ : BiOwn PROP₂ memUR)
local bi PROP

/-! ## Trading ownership between two memories (223–348) -/

@[rocq_alias dimsum.examples.memUR.memUR_ptsto_trader]
def memUR_ptsto_trader (a : Int) (v : Option Int) : PROP :=
  iprop(⌈a ↦[O₁]ₘ v @ᵂ W₁⌉ ∨ ⌈a ↦[O₂]ₘ v @ᵂ W₂⌉)

@[rocq_alias dimsum.examples.memUR.memUR_mem_trader]
def memUR_mem_trader (mem : GMap Int (Option Int)) : PROP :=
  iprop(⌈memUR_inv O₁ mem @ᵂ W₁⌉ ∗ [∗map] a ↦ v ∈ mem, memUR_ptsto_trader W₁ W₂ O₁ O₂ a v)

@[rocq_alias dimsum.examples.memUR.memUR_trader]
def memUR_trader : PROP := iprop(∃ mem, memUR_mem_trader W₁ W₂ O₁ O₂ mem)

@[rocq_alias dimsum.examples.memUR.memUR_ptsto_trader_in_1]
theorem memUR_ptsto_trader_in_1 [BIAffine PROP] (mem₂ : GMap Int (Option Int)) (a : Int)
    (v : Option Int) (ha : mem₂ !! a = none) :
    ⊢ ⌈memUR_inv O₂ mem₂ @ᵂ W₂⌉ -∗ memUR_ptsto_trader W₁ W₂ O₁ O₂ a v -∗
      ⌈a ↦[O₁]ₘ v @ᵂ W₁⌉ ∗ ⌈memUR_inv O₂ mem₂ @ᵂ W₂⌉ := by
  unfold memUR_ptsto_trader
  iintro hm (hv|hv)
  · iframe
  ihave %he := memUR_lookup O₂ mem₂ a _ v $$ hm hv
  rw [ha] at he
  contradiction

@[rocq_alias dimsum.examples.memUR.memUR_mem_trader_equalize]
theorem memUR_mem_trader_equalize [BIUpdate PROP] [BIAffine PROP]
    [BiWeakEmbedBUpd W₁] [BiWeakEmbedBUpd W₂] (mem₁ mem₂ : GMap Int (Option Int)) :
    ⊢ memUR_mem_trader W₁ W₂ O₁ O₂ mem₁ -∗ ⌈memUR_inv O₂ mem₂ @ᵂ W₂⌉ ==∗⌈W₁⌉
      memUR_mem_trader W₁ W₂ O₁ O₂ mem₂ ∗ ⌈memUR_inv O₂ mem₂ @ᵂ W₂⌉ := by
  unfold memUR_mem_trader
  refine map_equalize_ind (D := GSet Int) mem₂ (fun mem =>
    ⊢ (⌈memUR_inv O₁ mem @ᵂ W₁⌉ ∗ [∗map] a ↦ v ∈ mem, memUR_ptsto_trader W₁ W₂ O₁ O₂ a v) -∗
      ⌈memUR_inv O₂ mem₂ @ᵂ W₂⌉ ==∗⌈W₁⌉
      (⌈memUR_inv O₁ mem₂ @ᵂ W₁⌉ ∗ [∗map] a ↦ v ∈ mem₂, memUR_ptsto_trader W₁ W₂ O₁ O₂ a v) ∗
      ⌈memUR_inv O₂ mem₂ @ᵂ W₂⌉) ?_ ?_ ?_ ?_ mem₁
  · intro a v m ha _ ih
    iintro ⟨hm,hb⟩ hm₂
    imod memUR_alloc O₁ m a v ha $$ hm with ⟨hm,hv⟩
    iapply ih $$ [$hm hb hv] hm₂
    iapply (bigSepM_insert ha).mpr
    iframe hb
    unfold memUR_ptsto_trader
    ileft
    iexact hv
  · intro a v m ha ha₂ ih
    iintro ⟨hm,hb⟩ hm₂
    icases (bigSepM_delete ha).mp $$ hb with ⟨hv,hb⟩
    ihave ⟨hv,hm₂⟩ := memUR_ptsto_trader_in_1 W₁ W₂ O₁ O₂ mem₂ a v ha₂ $$ hm₂ hv
    imod memUR_free O₁ a m v $$ hm hv with hm
    iapply ih $$ [$hm $hb] hm₂
  · intro a v v' m ha ha₂ ih
    unfold memUR_ptsto_trader at ih ⊢
    iintro ⟨hm,hb⟩ hm₂
    icases bigSepM_insert_acc ha $$ hb with ⟨(hv|hv),hc⟩
    · imod memUR_update O₁ v' m a v $$ hm hv with ⟨hm,hv⟩
      iapply ih $$ [$hm hc hv] hm₂
      iapply hc $$ %v'
      ileft
      iexact hv
    · ihave %he := memUR_lookup O₂ _ _ _ _ $$ hm₂ hv
      obtain rfl := Option.some.inj (ha₂.symm.trans he)
      ihave hb := hc $$ %v' [hv]
      · iright; iexact hv
      rw [insert_id _ _ _ ha] at ih
      rw [insert_id _ _ _ ha]
      iapply ih $$ [$hm $hb] hm₂
  · iintro ht hm₂
    imodintro
    iframe

@[rocq_alias dimsum.examples.memUR.memUR_ptsto_trader_trade]
theorem memUR_ptsto_trader_trade [BIAffine PROP] (a : Int) (v : Option Int) :
    ⊢ ⌈a ↦[O₂]ₘ v @ᵂ W₂⌉ -∗ memUR_ptsto_trader W₁ W₂ O₁ O₂ a v -∗
      memUR_ptsto_trader W₁ W₂ O₁ O₂ a v ∗ ⌈a ↦[O₁]ₘ v @ᵂ W₁⌉ := by
  unfold memUR_ptsto_trader
  iintro ha (hv|hv)
  · isplitr [hv]
    · iright; iexact ha
    iexact hv
  ihave %hf := memUR_ptsto_excl O₂ a v v $$ ha hv
  exact hf.elim

@[rocq_alias dimsum.examples.memUR.memUR_trader_init]
theorem memUR_trader_init [BIAffine PROP] (mem : GMap Int (Option Int)) :
    ⊢ ⌈memUR_inv O₁ mem @ᵂ W₁⌉ -∗
      ⌈[∗map] a ↦ v ∈ mem, a ↦[O₂]ₘ v @ᵂ W₂⌉ -∗ memUR_trader W₁ W₂ O₁ O₂ := by
  unfold memUR_trader memUR_mem_trader
  iintro hm hb
  iexists mem
  iframe hm
  rw [(weak_embed_big_sepM W₂ _ _).to_eq]
  iapply (bigSepM_mono (fun _ => ?_)) $$ hb
  unfold memUR_ptsto_trader
  exact or_intro_r

section Trade
variable [BIUpdate PROP] [BIAffine PROP] [BiWeakEmbedBUpd W₁] [BiWeakEmbedBUpd W₂]

@[rocq_alias dimsum.examples.memUR.memUR_trade_ptsto]
theorem memUR_trade_ptsto (mem : GMap Int (Option Int)) (a : Int) (v : Option Int) :
    ⊢ memUR_trader W₁ W₂ O₁ O₂ -∗ ⌈memUR_inv O₂ mem @ᵂ W₂⌉ -∗
      ⌈a ↦[O₂]ₘ v @ᵂ W₂⌉ ==∗⌈W₁⌉
      memUR_trader W₁ W₂ O₁ O₂ ∗ ⌈memUR_inv O₂ mem @ᵂ W₂⌉ ∗ ⌈a ↦[O₁]ₘ v @ᵂ W₁⌉ := by
  unfold memUR_trader
  iintro ⟨%mem₁,ht⟩ hm ha
  imod memUR_mem_trader_equalize W₁ W₂ O₁ O₂ mem₁ mem $$ ht hm with ⟨ht,hm⟩
  unfold memUR_mem_trader
  icases ht with ⟨hm₁,hbs⟩
  ihave %he := memUR_lookup O₂ _ _ _ _ $$ hm ha
  icases (bigSepM_lookup_acc he).mp $$ hbs with ⟨hv,hc⟩
  ihave ⟨hv,ha⟩ := memUR_ptsto_trader_trade W₁ W₂ O₁ O₂ a v $$ ha hv
  ihave hbs := hc $$ hv
  imodintro
  iframe hm ha
  iexists mem
  iframe

@[rocq_alias dimsum.examples.memUR.memUR_trade_ptsto_big]
theorem memUR_trade_ptsto_big (mem : GMap Int (Option Int)) (m : GMap Int (Option Int)) :
    ⊢ memUR_trader W₁ W₂ O₁ O₂ -∗ ⌈memUR_inv O₂ mem @ᵂ W₂⌉ -∗
      ⌈[∗map] a ↦ v ∈ m, a ↦[O₂]ₘ v @ᵂ W₂⌉ ==∗⌈W₁⌉
      memUR_trader W₁ W₂ O₁ O₂ ∗ ⌈memUR_inv O₂ mem @ᵂ W₂⌉ ∗
      ⌈[∗map] a ↦ v ∈ m, a ↦[O₁]ₘ v @ᵂ W₁⌉ := by
  induction m using LawfulFiniteMap.induction_on with
  | hemp =>
    iintro ht hm _
    imodintro
    iframe
    rw [bigSepM_empty.to_eq,bigSepM_empty.to_eq,(weak_embed_emp W₁).to_eq]
    itrivial
  | hins a v m ha ih =>
    rw [(bigSepM_insert ha).to_eq,(bigSepM_insert ha).to_eq]
    iintro ht hm ⟨hv,hms⟩
    imod memUR_trade_ptsto W₁ W₂ O₁ O₂ mem a v $$ ht hm hv with ⟨ht,hm,hv⟩
    imod ih $$ ht hm hms with ⟨ht,hm,hms⟩
    imodintro
    iframe

@[rocq_alias dimsum.examples.memUR.r2a_memUR_trade_uninit]
theorem r2a_memUR_trade_uninit (mem : GMap Int (Option Int)) (l : List Int) :
    ⊢ memUR_trader W₁ W₂ O₁ O₂ -∗ ⌈memUR_inv O₂ mem @ᵂ W₂⌉ -∗
      ⌈[∗list] a ∈ l, ∃ v, a ↦[O₂]ₘ (some v) @ᵂ W₂⌉ ==∗⌈W₁⌉
      memUR_trader W₁ W₂ O₁ O₂ ∗ ⌈memUR_inv O₂ mem @ᵂ W₂⌉ ∗
      ⌈[∗list] a ∈ l, ∃ v, a ↦[O₁]ₘ (some v) @ᵂ W₁⌉ := by
  induction l with
  | nil =>
    iintro ht hm -
    imodintro
    iframe
    rw [bigSepL_nil.to_eq,(weak_embed_emp W₁).to_eq]
    itrivial
  | cons a l ih =>
    rw [bigSepL_cons.to_eq,bigSepL_cons.to_eq]
    iintro ht hm ⟨⟨%v,ha⟩,hl⟩
    imod memUR_trade_ptsto W₁ W₂ O₁ O₂ mem a (some v) $$ ht hm ha with ⟨ht,hm,ha⟩
    imod ih $$ ht hm hl with ⟨ht,hm,hl⟩
    imodintro
    iframe ht hm hl
    iexists v
    iexact ha

end Trade

/-! ## Switching direction (350–377) -/

@[rocq_alias dimsum.examples.memUR.memUR_ptsto_trader_switch]
theorem memUR_ptsto_trader_switch [BIAffine PROP] (a : Int) (v : Option Int) :
    ⊢ memUR_ptsto_trader W₁ W₂ O₁ O₂ a v -∗ memUR_ptsto_trader W₂ W₁ O₂ O₁ a v := by
  unfold memUR_ptsto_trader
  iintro (hv|hv)
  · iright; iexact hv
  · ileft; iexact hv

@[rocq_alias dimsum.examples.memUR.memUR_trader_switch]
theorem memUR_trader_switch [BIUpdate PROP] [BIAffine PROP] [BiWeakEmbedBUpd W₁] [BiWeakEmbedBUpd W₂]
    (mem : GMap Int (Option Int)) :
    ⊢ memUR_trader W₁ W₂ O₁ O₂ -∗
      ⌈memUR_inv O₂ mem @ᵂ W₂⌉ ==∗⌈W₁⌉
      memUR_trader W₂ W₁ O₂ O₁ ∗ ⌈memUR_inv O₁ mem @ᵂ W₁⌉ := by
  unfold memUR_trader
  iintro ⟨%mem₁,ht⟩ hm₂
  imod memUR_mem_trader_equalize W₁ W₂ O₁ O₂ mem₁ mem $$ ht hm₂ with ⟨ht,hm₂⟩
  unfold memUR_mem_trader
  icases ht with ⟨hm₁,hbs⟩
  imodintro
  iframe hm₁
  iexists mem
  iframe hm₂
  iapply (bigSepM_mono (fun _ => ?_)) $$ hbs
  iintro hv
  iapply memUR_ptsto_trader_switch W₁ W₂ O₁ O₂ _ _ $$ hv

end Trader

attribute [irreducible] memUR_trader

end DimSum.Examples
