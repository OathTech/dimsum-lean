/-
DimSum, dimsum_examples/iris/rec_to_asm.v at be5a4cc.
Copyright: developers and contributors. See LICENSE.
-/
module

public import DimSum.Examples.Iris.Rec
public import DimSum.Examples.Iris.Asm
public import DimSum.Examples.RecToAsm2
import DimSum.Iris.Adapter.BigOp

/-! Cell exchange, calling convention and stack rules for Hotpot's Rec-to-Asm wrapper. -/

@[expose] public section

namespace DimSum.Examples

noncomputable section HotpotR2A
open Iris Iris.Std Iris.ORA Iris.BI Iris.BI.BIBase Iris.Std.PartialMap
  Iris.Std.LawfulPartialMap Iris.Std.LawfulFiniteMap Iris.Std.LawfulFiniteSet
  BigSepL BigSepL2 BigSepM BigSepM2 BigSepS DimSum.IrisAdapter
open scoped DimSum.Hotpot
local stepindex Nat
universe s v u
attribute [local instance] default_rec_label_params

section exchange

section Inner
local bi (UPred rec_to_asmUR)

@[reducible] def exchange_cells (ls : List Loc) (p : Prov) (z : Int) (bi : GMap Int Int) : UPred rec_to_asmUR :=
  iprop([∗map] k ↦ y ∈ bi, ⌜(p,k) ∉ ls⌝ -∗ (z + k) ↦m some y)

@[reducible] def exchange_block (ls : List Loc) (p : Prov) : UPred rec_to_asmUR :=
  iprop(∃ (bs : GMap Int RecVal) (bi : GMap Int Int) (z : Int),
    r2a_shared p z ∗ p ↦∗h bs ∗
    ([∗map] _k ↦ av;v ∈ bi;bs, r2a_val_rel v av) ∗ exchange_cells ls p z bi)

private theorem exchange_others (ls ls' : List Loc) (rem : List Prov) (i : Nat)
    (h : ∀ (j : Nat) p k, rem[j]? = some p → j ≠ i → (p,k) ∉ ls' → (p,k) ∉ ls) :
    ([∗list] j ↦ p ∈ rem, ⌜j ≠ i⌝ → exchange_block ls p) ⊢
      [∗list] j ↦ p ∈ rem, ⌜j ≠ i⌝ → exchange_block ls' p := by
  apply bigSepL_mono
  intro j p hj
  iintro hx %hne
  unfold exchange_block exchange_cells
  icases hx $$ %hne with ⟨%bs,%bi,%z,hs,hb,hv,hm⟩
  iexists bs,bi,z
  iframe hs hb hv
  iapply (bigSepM_mono (fun _ => ?_)) $$ hm
  iintro hcell %hk
  iapply hcell $$ %(h j p _ hj hne hk)

private theorem exchange_redeem_cells (ls : List Loc) (l : Loc) (z : Int)
    (bi : GMap Int Int) (v : Int) :
    ⊢ (z + l.2) ↦m some v -∗ exchange_cells (l :: ls) l.1 z bi -∗
      exchange_cells ls l.1 z (<[l.2 := v]>bi) := by
  unfold exchange_cells
  iintro hv hm
  iapply bigSepM_insert_delete.mpr
  isplitl [hv]
  · iintro _; iexact hv
  iapply big_sepM_impl_strong' $$ hm
  iintro !> %k %y hd %hy %hk
  obtain ⟨hne,hy⟩ := get?_delete_some_iff.mp hy
  simp only [hy,Option.elim]
  iapply hd $$ []
  ipureintro
  exact fun he => (List.mem_cons.mp he).elim (fun h => hne (congrArg Prod.snd h.symm)) hk

private theorem cells_full (ls : List Loc) (p : Prov) (z : Int) (bi : GMap Int Int)
    (hl : ∀ l ∈ ls, l.1 ≠ p) :
    exchange_cells ls p z bi ⊢ r2a_mem_map (PartialMap.map some (FiniteMap.kmap (z + ·) bi)) := by
  unfold exchange_cells r2a_mem_map
  rw [IrisAdapter.bigSepM_fmap,(big_sepM_kmap_intro (z + ·) _ _).to_eq]
  apply bigSepM_mono
  intro k v _
  iintro h
  iapply h $$ []
  ipureintro
  exact fun hm => hl _ hm rfl

end Inner

variable {GF : BundledGFunctors.{v,v,v}} [SatG GF rec_to_asmUR] [AsmGS GF] [RecGS GF]
local bi (IProp GF)

@[rocq_alias dimsum.examples.iris.rec_to_asm.r2a_exchange_rem]
def r2a_exchange_rem (γ : SatName rec_to_asmUR) (ls : List Loc) (rem : List Prov) : IProp GF :=
  iprop(⌜ls.map Prod.fst ⊆ rem⌝ ∗ ⌜rem.Nodup⌝ ∗
    heapUR_broker weak_embed_id (sat γ) rec_heap_own r2a_heap ls ∗
    ⌈r2a_in_inj rem @ᵂ sat γ⌉ ∗
    memUR_trader (sat γ) weak_embed_id r2a_mem asm_mem_own ∗
    ⌈{sat γ}⌉ ∗ ⌈[∗list] p ∈ rem, exchange_block ls p @ᵂ sat γ⌉)

@[rocq_alias dimsum.examples.iris.rec_to_asm.r2a_exchange]
def r2a_exchange (γ : SatName rec_to_asmUR) (ls : List Loc) : IProp GF :=
  iprop(∃ rem, r2a_exchange_rem γ ls rem)

@[rocq_alias dimsum.examples.iris.rec_to_asm.r2a_closed]
def r2a_closed (γ : SatName rec_to_asmUR) (x : UPred rec_to_asmUR) (rs : GMap Ident Int) : IProp GF :=
  iprop(asm_reg_auth rs ∗ memUR_trader weak_embed_id (sat γ) asm_mem_own r2a_mem ∗
    sat_closed γ false x ∗ reg_col touched_registers rs)

@[rocq_alias dimsum.examples.iris.rec_to_asm.r2a_exchange_rem_include]
theorem r2a_exchange_rem_include {γ : SatName rec_to_asmUR} (z : Int) (p : Prov) (ls : List Loc) :
    ⊢ ⌈r2a_shared p z @ᵂ sat γ⌉ -∗ r2a_exchange γ ls -∗
      ∃ rem, ⌜p ∈ rem⌝ ∗ r2a_exchange_rem γ ls rem := by
  unfold r2a_exchange r2a_exchange_rem
  iintro #hs ⟨%rem,%hsub,%hn,hbr,hi,ht,hγ,hl⟩
  by_cases hp : p ∈ rem
  · iexists rem
    iframe
    ipureintro
    exact ⟨hp,hsub,hn⟩
  ihave ⟨%bi,%bs,hi,hb,hm,hv⟩ := r2a_in_inj_borrow p z rem hp $$ hi hs
  iexists p :: rem
  rw [bigSepL_cons.to_eq]
  iframe
  isplitr
  · ipureintro; simp
  isplitr
  · ipureintro; exact fun _ h => List.mem_cons_of_mem p (hsub h)
  isplitr
  · ipureintro; exact List.nodup_cons.mpr ⟨hp,hn⟩
  unfold exchange_block
  iexists bs,bi,z
  iframe hs
  imodintro @ᵂ
  iframe
  unfold r2a_mem_map exchange_cells
  rw [IrisAdapter.bigSepM_fmap,(big_sepM_kmap_intro (z + ·) _ _).to_eq]
  iapply (bigSepM_mono (fun _ => ?_)) $$ hm
  iintro h _
  iexact h

@[rocq_alias dimsum.examples.iris.rec_to_asm.r2a_exchange_heap_ptsto]
theorem r2a_exchange_heap_ptsto {γ : SatName rec_to_asmUR} (l : Loc) (ls : List Loc) (z : Int) (v : RecVal)
    (mem : GMap Int (Option Int)) (hl : l ∉ ls) :
    ⊢ ⌈r2a_shared l.1 z @ᵂ sat γ⌉ -∗ r2a_exchange γ ls -∗ asm_mem_inv mem -∗ l ↦ v ==∗
      ∃ v', r2a_exchange γ (l :: ls) ∗ (z + l.2) ↦ₐ v' ∗ ⌈r2a_val_rel v v' @ᵂ sat γ⌉ ∗ asm_mem_inv mem := by
  iintro #hs hex hm hl
  ihave ⟨%rem,%hin,he⟩ := r2a_exchange_rem_include z l.1 ls $$ hs hex
  unfold r2a_exchange_rem
  icases he with ⟨%hsub,%hn,hbr,hinj,ht,hγ,hblocks⟩
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hin
  ihave ⟨hblock,hblocks⟩ := weak_embed_mono (sat γ) (bigSepL_delete (PROP := UPred rec_to_asmUR) hi).mp $$ hblocks
  ieval (unfold exchange_block) at hblock
  icases hblock with ⟨%bs,%bi,%z',#hs',hb,hv,hcells⟩
  ihave %he := r2a_shared_agree _ _ _ $$ hs hs'
  subst z'
  iapply weak_embed_bupd_elim (sat γ) $$ hγ
  imod heapUR_broker_pawn_against_block weak_embed_id (sat γ) rec_heap_own r2a_heap l v bs ls
    $$ hbr [hl] hb with ⟨%hbs,hbr,hb⟩
  · simp only [weak_embed_id,weak_embed_id_embed,id_eq]
    iexact hl
  imodintro
  iintro hγ
  ihave %hdom := weak_embed_mono (sat γ) (bigSepM2_dom _ _ _) $$ hv
  obtain ⟨a,ha⟩ : ∃ a, bi !! l.2 = some a := by
    have hd : dom bi l.2 := hdom.symm ▸ Option.isSome_of_eq_some hbs
    exact Option.isSome_iff_exists.mp hd
  ieval (unfold exchange_cells) at hcells
  icases (bigSepM_delete (PROP := UPred rec_to_asmUR) ha).mp $$ hcells with ⟨ha,hcells⟩
  ihave ha := ha $$ []
  · ipureintro
    exact hl
  iapply weak_embed_bupd_elim (sat γ) $$ hγ
  imod memUR_trader_switch (sat γ) weak_embed_id r2a_mem asm_mem_own mem $$ ht [hm] with ⟨ht,hm⟩
  · simp only [weak_embed_id,weak_embed_id_embed,id_eq]
    iexact hm
  imodintro
  iintro hγ
  iapply weak_embed_bupd_elim weak_embed_id $$ []
  · simp only [weak_embed_id,weak_embed_id_embed]
    itrivial
  imod memUR_trade_ptsto weak_embed_id (sat γ) asm_mem_own r2a_mem mem (z+l.2) (some a)
    $$ ht hm ha with ⟨ht,hm,ha⟩
  imod memUR_trader_switch weak_embed_id (sat γ) asm_mem_own r2a_mem mem $$ ht hm with ⟨ht,hm⟩
  iintro !> _ !>
  ihave #hrel := weak_embed_mono (sat γ) (bigSepM2_lookup ha hbs) $$ hv
  iexists a
  ieval (simp only [weak_embed_id,weak_embed_id_embed,id_eq]) at ha
  ieval (simp only [weak_embed_id,weak_embed_id_embed,id_eq]) at hm
  iframe ha hm hrel
  unfold r2a_exchange r2a_exchange_rem
  iexists rem
  iframe hbr hinj ht hγ
  isplitr
  · ipureintro
    exact List.cons_subset.mpr ⟨hin,hsub⟩
  isplitr
  · ipureintro; exact hn
  iapply weak_embed_mono (sat γ) (bigSepL_delete (Φ := fun _ => exchange_block (l::ls)) hi).mpr
  isplitl [hb hv hcells]
  · unfold exchange_block
    iexists bs,bi,z
    iframe hs hb hv
    unfold exchange_cells
    iapply big_sepM_impl_strong' (PROP := UPred rec_to_asmUR) $$ hcells
    imodintro @ᵂ
    iintro !> %k %y hd %hy %hk
    have hne : l.2 ≠ k := by
      rintro rfl
      exact hk (List.mem_cons_self ..)
    simp only [get?_delete_ne hne,hy,Option.elim]
    iapply hd $$ %(fun h => hk (List.mem_cons_of_mem l h))
  iapply weak_embed_mono (sat γ) (exchange_others ls (l::ls) rem i ?_) $$ hblocks
  exact fun _ _ _ _ _ h hp => h (.tail _ hp)

@[rocq_alias dimsum.examples.iris.rec_to_asm.r2a_exchange_mem_ptsto]
theorem r2a_exchange_mem_ptsto {γ : SatName rec_to_asmUR} (z : Int) (v' : RecVal) (l : Loc) (ls : List Loc)
    (v : Int) (mem : GMap Int (Option Int)) :
    ⊢ ⌈r2a_shared l.1 z @ᵂ sat γ⌉ -∗ ⌈r2a_val_rel v' v @ᵂ sat γ⌉ -∗
      r2a_exchange γ (l :: ls) -∗ asm_mem_inv mem -∗ (z + l.2) ↦ₐ v ==∗
      r2a_exchange γ ls ∗ l ↦ v' ∗ asm_mem_inv mem := by
  unfold r2a_exchange r2a_exchange_rem
  iintro #hs #hrel ⟨%rem,%hsub,%hn,hbr,hinj,ht,hγ,hblocks⟩ hm ha
  obtain ⟨hin,hsub⟩ := List.cons_subset.mp hsub
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hin
  ihave ⟨hblock,hblocks⟩ := weak_embed_mono (sat γ) (bigSepL_delete (PROP := UPred rec_to_asmUR) hi).mp $$ hblocks
  ieval (unfold exchange_block) at hblock
  icases hblock with ⟨%bs,%bi,%z',#hs',hb,hv,hcells⟩
  ihave %he := r2a_shared_agree _ _ _ $$ hs hs'
  subst z'
  iapply weak_embed_bupd_elim (sat γ) $$ hγ
  imod memUR_trade_ptsto (sat γ) weak_embed_id r2a_mem asm_mem_own mem (z+l.2) (some v)
    $$ ht [hm] [ha] with ⟨ht,hm,ha⟩
  · simp only [weak_embed_id,weak_embed_id_embed,id_eq]; iexact hm
  · simp only [weak_embed_id,weak_embed_id_embed,id_eq]; iexact ha
  imodintro
  iintro hγ
  imod heapUR_broker_update_in_block weak_embed_id (sat γ) rec_heap_own r2a_heap v' bs l (l :: ls)
    (.head _) $$ [] hγ hbr hb with ⟨hbr,hb,-,hγ⟩
  · simp only [weak_embed_id,weak_embed_id_embed]; itrivial
  ihave ⟨hbr,hl,hb⟩ := heapUR_broker_redeem_against_block weak_embed_id (sat γ) rec_heap_own r2a_heap
    l _ ls v' (get?_insert_eq rfl) $$ hbr hb
  imodintro
  ieval (simp only [weak_embed_id,weak_embed_id_embed,id_eq]) at hl
  ieval (simp only [weak_embed_id,weak_embed_id_embed,id_eq]) at hm
  iframe hl hm
  iexists rem
  iframe hbr hinj ht hγ
  isplitr
  · ipureintro; exact hsub
  isplitr
  · ipureintro; exact hn
  iapply weak_embed_mono (sat γ) (bigSepL_delete (Φ := fun _ => exchange_block ls) hi).mpr
  isplitl [hb hv ha hcells]
  · unfold exchange_block
    iexists <[l.2 := v']>bs,<[l.2 := v]>bi,z
    iframe hs
    imodintro @ᵂ
    iframe hb
    isplitl [hv]
    · iapply bigSepM2_insert_elim (Φ := fun _ av v => r2a_val_rel v av) $$ hrel hv
    iapply exchange_redeem_cells ls l z bi v $$ ha hcells
  iapply weak_embed_mono (sat γ) (exchange_others (l::ls) ls rem i ?_) $$ hblocks
  intro j p k hj hne hk h
  rcases List.mem_cons.mp h with he | ht
  · have ht := congrArg Prod.fst he
    have hj' : rem[j]? = rem[i]? := hj.trans ((congrArg some ht).trans hi.symm)
    exact hne ((List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hj).choose hn).mp hj')
  exact hk ht

@[rocq_alias dimsum.examples.iris.rec_to_asm.r2a_exchange_alloc]
theorem r2a_exchange_alloc {γ : SatName rec_to_asmUR} (z : Int) (bi : GMap Int Int) (bs : GMap Int RecVal)
    (ls : List Loc) (mem : GMap Int (Option Int)) :
    ⊢ r2a_exchange γ ls -∗ asm_mem_inv mem -∗
      ⌈[∗map] _k ↦ av;v ∈ bi;bs, r2a_val_rel v av @ᵂ sat γ⌉ -∗
      ([∗map] k ↦ y ∈ bi, (z + k) ↦ₐ y) ==∗
      ∃ p, ⌈r2a_shared p z @ᵂ sat γ⌉ ∗ r2a_exchange γ ls ∗ p ↦∗ bs ∗ asm_mem_inv mem := by
  unfold r2a_exchange r2a_exchange_rem
  iintro ⟨%rem,%hsub,%hn,hbr,hi,ht,hγ,hl⟩ hm #hv ha
  ihave ⟨%h,hh,hhw,hps⟩ := heapUR_broker_elim weak_embed_id (sat γ) rec_heap_own r2a_heap ls $$ hbr
  ieval (simp only [weak_embed_id,weak_embed_id_embed,id_eq]) at hh
  let blocks : GSet block_id := LawfulSet.ofList (rem.filterMap prov_to_block)
  let p := (heap_fresh blocks h).1
  have hf : p ∉ h.h_provs := (heap_fresh_is_fresh blocks h).1
  have hp : p ∉ rem := by
    intro hin
    apply heap_fresh_not_in blocks h (set_fresh (blocks ∪ h_used_blocks h)) (by rw [heap_fresh])
    exact LawfulSet.mem_ofList.mp (List.mem_filterMap.mpr ⟨p,hin,by simp only [p,heap_fresh,prov_to_block]⟩)
  imod heapUR_alloc_block rec_heap_own h p bs hf $$ hh with ⟨hh,hb⟩
  iapply weak_embed_bupd_elim (sat γ) $$ hγ
  imod heapUR_alloc_block r2a_heap h p bs hf $$ hhw with ⟨hhw,hbw⟩
  imod memUR_trade_ptsto_big (sat γ) weak_embed_id r2a_mem asm_mem_own mem
    (PartialMap.map some (FiniteMap.kmap (z + ·) bi)) $$ ht [hm] [ha] with ⟨ht,hm,ha⟩
  · simp only [weak_embed_id,weak_embed_id_embed,id_eq]; iexact hm
  · simp only [weak_embed_id,weak_embed_id_embed,id_eq]
    rw [IrisAdapter.bigSepM_fmap,(big_sepM_kmap_intro (z + ·) _ _).to_eq]
    iexact ha
  imod r2a_in_inj_share p z rem bi bs hp $$ hi hbw ha hv with ⟨hi,hs⟩
  iintro !> hγ !>
  ieval (simp only [weak_embed_id,weak_embed_id_embed,id_eq]) at hm
  iexists p
  iframe hs hb hm
  iexists rem
  iframe hi ht hγ hl
  isplitr
  · ipureintro; exact hsub
  isplitr
  · ipureintro; exact hn
  iapply heapUR_broker_intro weak_embed_id (sat γ) rec_heap_own r2a_heap _ ls $$ [hh] hhw hps
  simp only [weak_embed_id,weak_embed_id_embed,id_eq]
  iexact hh

@[rocq_alias dimsum.examples.iris.rec_to_asm.r2a_exchange_free]
theorem r2a_exchange_free {γ : SatName rec_to_asmUR} (z : Int) (bs : GMap Int RecVal) (p : Prov)
    (ls : List Loc) (mem : GMap Int (Option Int)) (hl : ∀ l ∈ ls, l.1 ≠ p) :
    ⊢ ⌈r2a_shared p z @ᵂ sat γ⌉ -∗ r2a_exchange γ ls -∗ asm_mem_inv mem -∗ p ↦∗ bs ==∗
      ∃ bi, ⌈[∗map] _k ↦ av;v ∈ bi;bs, r2a_val_rel v av @ᵂ sat γ⌉ ∗
        ([∗map] k ↦ y ∈ bi, (z + k) ↦ₐ y) ∗ r2a_exchange γ ls ∗ p ↦∗ ∅ ∗ asm_mem_inv mem := by
  iintro #hs hex hm hp
  ihave ⟨%rem,%hin,he⟩ := r2a_exchange_rem_include z p ls $$ hs hex
  unfold r2a_exchange_rem
  icases he with ⟨%hsub,%hn,hbr,hinj,ht,hγ,hblocks⟩
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hin
  ihave ⟨hblock,hblocks⟩ := weak_embed_mono (sat γ) (bigSepL_delete (PROP := UPred rec_to_asmUR) hi).mp $$ hblocks
  ieval (unfold exchange_block) at hblock
  icases hblock with ⟨%bs',%bi,%z',#hs',hb,hv,hcells⟩
  ihave %he := r2a_shared_agree _ _ _ $$ hs hs'
  subst z'
  ihave ⟨%h,hh,hhw,hps⟩ := heapUR_broker_elim weak_embed_id (sat γ) rec_heap_own r2a_heap ls $$ hbr
  ieval (simp only [weak_embed_id,weak_embed_id_embed,id_eq]) at hh
  ihave %he := heapUR_lookup_block rec_heap_own h p _ bs $$ hh hp
  imod heapUR_free rec_heap_own (p,0) h bs $$ hh hp with ⟨hh,hp⟩
  iapply weak_embed_bupd_elim (sat γ) $$ hγ
  ihave %he' := heapUR_lookup_block r2a_heap h p _ bs' $$ hhw hb
  obtain rfl := he'.symm.trans he
  imod heapUR_free r2a_heap (p,0) h _ $$ hhw hb with ⟨hhw,hb⟩
  imod memUR_trader_switch (sat γ) weak_embed_id r2a_mem asm_mem_own mem $$ ht [hm] with ⟨ht,hm⟩
  · simp only [weak_embed_id,weak_embed_id_embed,id_eq]; iexact hm
  imodintro
  iintro hγ
  iapply weak_embed_bupd_elim weak_embed_id $$ []
  · simp only [weak_embed_id,weak_embed_id_embed]
    itrivial
  ihave ha := weak_embed_mono (sat γ) (cells_full ls p z bi hl) $$ hcells
  imod memUR_trade_ptsto_big weak_embed_id (sat γ) asm_mem_own r2a_mem mem
    (PartialMap.map some (FiniteMap.kmap (z + ·) bi)) $$ ht hm ha with ⟨ht,hm,ha⟩
  imod memUR_trader_switch weak_embed_id (sat γ) asm_mem_own r2a_mem mem $$ ht hm with ⟨ht,hm⟩
  iintro !> _ !>
  ieval (simp only [weak_embed_id,weak_embed_id_embed,id_eq]) at hm
  ieval (simp only [weak_embed_id,weak_embed_id_embed,id_eq]) at ha
  rw [IrisAdapter.bigSepM_fmap,(big_sepM_kmap_intro (z + ·) _ _).to_eq]
  iexists bi
  iframe hv ha hp hm
  unfold r2a_exchange r2a_exchange_rem
  iexists rem
  iframe hinj ht hγ
  isplitr
  · ipureintro; exact hsub
  isplitr
  · ipureintro; exact hn
  isplitl [hh hhw hps]
  · iapply heapUR_broker_intro weak_embed_id (sat γ) rec_heap_own r2a_heap _ ls $$ [hh] hhw hps
    simp only [weak_embed_id,weak_embed_id_embed,id_eq]
    iexact hh
  iapply weak_embed_mono (sat γ) (bigSepL_delete (Φ := fun _ => exchange_block ls) hi).mpr
  isplitl [hb]
  · unfold exchange_block exchange_cells
    iexists ∅,∅,z
    iframe hs hb
    imodintro @ᵂ
    rw [(bigSepM2_empty _).to_eq,bigSepM_empty.to_eq]
    isplit <;> itrivial
  iexact hblocks

@[rocq_alias dimsum.examples.iris.rec_to_asm.r2a_exchange_open]
theorem r2a_exchange_open (γ : SatName rec_to_asmUR) :
    ⊢ heapUR_broker weak_embed_id (sat γ) rec_heap_own r2a_heap [] -∗ ⌈r2a_in_inj [] @ᵂ sat γ⌉ -∗
      ⌈{sat γ}⌉ -∗ memUR_trader (sat γ) weak_embed_id r2a_mem asm_mem_own -∗ r2a_exchange γ [] := by
  iintro hbr hi hγ ht
  unfold r2a_exchange r2a_exchange_rem
  iexists []
  iframe
  rw [bigSepL_nil.to_eq]
  isplitr
  · ipureintro; simp
  isplitr
  · ipureintro; simp
  itrivial

@[rocq_alias dimsum.examples.iris.rec_to_asm.r2a_exchange_close]
theorem r2a_exchange_close (γ : SatName rec_to_asmUR) :
    ⊢ r2a_exchange γ [] -∗
      heapUR_broker weak_embed_id (sat γ) rec_heap_own r2a_heap [] ∗ ⌈r2a_in_inj [] @ᵂ sat γ⌉ ∗
      memUR_trader (sat γ) weak_embed_id r2a_mem asm_mem_own ∗ ⌈{sat γ}⌉ := by
  unfold r2a_exchange r2a_exchange_rem
  iintro ⟨%rem,-,%hn,hbr,hi,ht,hγ,hl⟩
  iframe hbr ht hγ
  iinduction rem generalizing %hn hi hl with
  | nil => iexact hi
  | cons p rem ih =>
    obtain ⟨_,hn⟩ := List.nodup_cons.mp hn
    rw [bigSepL_cons.to_eq]
    unfold exchange_block
    icases hl with ⟨⟨%bs,%bi,%z,hs,hb,hv,hm⟩,hl⟩
    iapply ih $$ %hn [hi hs hb hv hm] hl
    iapply r2a_in_inj_return0 p bi bs z rem $$ hi hs hb [hm] hv
    iapply cells_full [] p z bi (by simp) $$ hm

@[rocq_alias dimsum.examples.iris.rec_to_asm.r2a_exchange_init]
theorem r2a_exchange_init (γ : SatName rec_to_asmUR) (mem : GMap Int (Option Int)) :
    ⊢ rec_inv ∅ -∗ asm_mem_inv ∅ -∗ ⌈{sat γ}⌉ -∗ ⌈r2a_in_inj [] @ᵂ sat γ⌉ -∗
      ⌈r2a_heapUR_inv ∅ @ᵂ sat γ⌉ -∗ ⌈r2a_memUR_inv mem @ᵂ sat γ⌉ ==∗
      asm_mem_inv mem ∗ r2a_exchange γ [] := by
  iintro hh hm hγ hi hhw hmw
  ihave ht := memUR_trader_init weak_embed_id (sat γ) asm_mem_own r2a_mem ∅ $$ [hm] []
  · simp only [weak_embed_id,weak_embed_id_embed,id_eq]; iexact hm
  · rw [bigSepM_empty.to_eq]
    itrivial
  ihave hbr := heapUR_broker_open weak_embed_id (sat γ) rec_heap_own r2a_heap ∅ $$ [hh] hhw
  · simp only [weak_embed_id,weak_embed_id_embed,id_eq]; iexact hh
  iapply weak_embed_bupd_elim weak_embed_id $$ []
  · simp only [weak_embed_id,weak_embed_id_embed]
    itrivial
  imod memUR_trader_switch weak_embed_id (sat γ) asm_mem_own r2a_mem mem $$ ht hmw with ⟨ht,hm⟩
  iintro !> _ !>
  ieval (simp only [weak_embed_id,weak_embed_id_embed,id_eq]) at hm
  iframe hm
  iapply r2a_exchange_open γ $$ hbr hi hγ ht

end exchange

local notation "PC" => Ident.ofString "PC"
local notation "SP" => Ident.ofString "SP"
local notation "RZero" => Ident.ofString "R0"
local notation "RNine" => Ident.ofString "R9"
local notation "LR" => Ident.ofString "R30"

section prologue_epilogue

/-- Probe before reserving the stack frame. -/
@[rocq_alias dimsum.examples.iris.rec_to_asm.asm_fn_prologue]
def asm_fn_prologue (addr : Int) (n : Nat) : GMap Int asm_instr :=
  deep_to_asm_instrs addr [Aload RNine SP (-(n : Int)), Aadd SP SP (ImmediateOp (-(n : Int)))]

variable {GF : BundledGFunctors.{s+1,s+1,s+1}} [DimsumGS GF]
  [SatG GF rec_to_asmUR] [AsmGS GF] [RecGS GF]
local bi (IProp GF)
local notation "AsmLang" => asm_mod_lang (GF := GF)
local notation "RecLang" => rec_mod_lang (GF := GF)

omit [DimsumGS GF] in
private theorem probe_stack (γ : SatName rec_to_asmUR) (n sp : Int) (ssz : Nat) (ls : List Loc)
    (mem : GMap Int (Option Int)) (hn : 0 < n ∧ n ≤ GUARD_PAGE_SIZE) :
    ⊢ r2a_exchange γ ls -∗ ⌈r2a_mem_stack sp ssz @ᵂ sat γ⌉ -∗ asm_mem_inv mem ==∗
      ⌜mem !! (sp - n) = some none⌝ ∨
      (⌜∃ z, mem !! (sp - n) = some (some z)⌝ ∗ ⌜n ≤ (ssz : Int)⌝ ∗ r2a_exchange γ ls ∗
        ⌈r2a_mem_stack (sp - n) (ssz - n.toNat) @ᵂ sat γ⌉ ∗ asm_mem_inv mem ∗
        [∗list] a ∈ seqZ (sp - n) n, ∃ z, a ↦ₐ z) := by
  unfold r2a_exchange r2a_exchange_rem
  iintro ⟨%rem,%hsub,%hnodup,hbr,hi,ht,hγ,hl⟩ hstk hm
  iapply weak_embed_bupd_elim (sat γ) $$ hγ
  imod memUR_trader_switch (sat γ) weak_embed_id r2a_mem asm_mem_own mem $$ ht [hm] with ⟨ht,hm⟩
  · simp only [weak_embed_id,weak_embed_id_embed,id_eq]; iexact hm
  ihave %hv := r2a_mem_exists n sp ssz mem hn $$ [hstk hm]
  · unfold r2a_mem_inv
    iframe
  obtain ⟨_ | v,hv⟩ := hv
  · iintro !> _ !>
    ileft
    ipureintro; exact hv
  imod r2a_mem_alloc n sp ssz mem v hv ⟨by omega,hn.2⟩ $$ [hstk hm] with ⟨%hsize,hst,ha⟩
  · unfold r2a_mem_inv
    iframe
  unfold r2a_mem_inv
  icases hst with ⟨hstk,hm⟩
  imodintro
  iintro hγ
  iapply weak_embed_bupd_elim weak_embed_id $$ []
  · simp only [weak_embed_id,weak_embed_id_embed]
    itrivial
  unfold r2a_mem_uninit
  imod r2a_memUR_trade_uninit weak_embed_id (sat γ) asm_mem_own r2a_mem mem (seqZ (sp - n) n)
    $$ ht hm ha with ⟨ht,hm,ha⟩
  imod memUR_trader_switch weak_embed_id (sat γ) asm_mem_own r2a_mem mem $$ ht hm with ⟨ht,hm⟩
  iintro !> _ !>
  iright
  ieval (simp only [weak_embed_id,weak_embed_id_embed,id_eq]) at hm
  ieval (simp only [weak_embed_id,weak_embed_id_embed,id_eq]) at ha
  iframe hm ha hstk
  isplitr
  · ipureintro; exact ⟨v,hv⟩
  isplitr
  · ipureintro; exact hsize
  iexists rem
  iframe hbr hi ht hγ hl
  ipureintro
  exact ⟨hsub,hnodup⟩

@[rocq_alias dimsum.examples.iris.rec_to_asm.tgt_asm_fn_prologue]
theorem tgt_asm_fn_prologue (π : DSHandler (GF := GF) true Tgt (mtrans AsmLang)) (γ : SatName rec_to_asmUR)
    (v₁ addr : Int) (n : Nat) (sp : Int) (ssz : Nat) (ls : List Loc)
    (hn : 0 < (n : Int) ∧ (n : Int) ≤ GUARD_PAGE_SIZE) :
    ⊢ (↪ₐ∗ (asm_fn_prologue addr n)) -∗ r2a_exchange γ ls -∗
      ⌈r2a_mem_stack sp ssz @ᵂ sat γ⌉ -∗ RNine ↦ᵣ v₁ -∗ SP ↦ᵣ sp -∗ PC ↦ᵣ addr -∗
      (∀ z, ⌜n ≤ ssz⌝ -∗ r2a_exchange γ ls -∗
        ⌈r2a_mem_stack (sp - n) (ssz - n) @ᵂ sat γ⌉ -∗
        RNine ↦ᵣ z -∗ SP ↦ᵣ (sp - n) -∗ PC ↦ᵣ (addr + 2) -∗
          ([∗list] a ∈ seqZ (sp - n) n, ∃ z, a ↦ₐ z) -∗ TGT [] @ π {{ - }}) -∗
      TGT [] @ π {{ - }} := by
  unfold asm_fn_prologue
  iintro #hcode hex hstk hr hsp hpc hend
  iapply sim_gen_asm_Jump_internal π _ _ $$ hpc []
  · iapply asm_instrs_big_lookup_deep 0 addr _ (Aload RNine SP (-(n : Int))) [Aload RNine SP (-(n : Int)), Aadd SP SP (ImmediateOp (-(n : Int)))] (by omega) rfl $$ hcode
  iintro !> hpc
  simp only [deep_to_asm_instr]
  iapply sim_gen_expr_steps_None
  iintro %σ %ctx %he hs'
  rcases σ with ⟨x,regs,mem,instrs⟩
  cases ctx
  simp only [asm_mod_lang] at he
  subst x
  ieval (simp only [asm_mod_lang,asm_state_interp]) at hs'
  icases hs' with ⟨#hi,hm,ha⟩
  iapply bupd_sim_gen
  ihave %hr := asm_reg_mapsto_lookup _ _ _ $$ ha hr
  subst v₁
  ihave %hsp := asm_reg_mapsto_lookup _ _ _ $$ ha hsp
  imod probe_stack γ n sp ssz ls mem hn $$ hex hstk hm with (hf|hs)
  · icases hf with %hf
    imodintro
    iapply sim_gen_bind
    iapply sim_tgt_step_end
    iintro %κ %p %h
    cases h
    imodintro
    iexists AsmState.mk AHalted regs mem instrs
    isplit
    · ipureintro
      exact ⟨none,by simpa only [hsp,← Int.sub_eq_add_neg] using hf,rfl⟩
    iintro !> !>
    simp only [ds_handler_lift]
    iright
    isplit
    · ipureintro; trivial
    iapply sim_tgt_step_end
    iintro %κ %p %h
    cases h
  icases hs with ⟨%hv,%hsize,hex,hstk,hm,hmem⟩
  obtain ⟨z,hv⟩ := hv
  have hmem : sp - (n : Int) ∈ seqZ (sp - n) n :=
    List.mem_iff_getElem?.mpr ⟨0,(lookup_seqZ _ _ _ _).mpr (by omega)⟩
  ihave ⟨⟨%w,hw⟩,hacc⟩ := bigSepL_mem_acc hmem $$ hmem
  imodintro
  iapply sim_gen_step_end
  have hl : mem !! (regs !!! SP + -(n : Int)) = some (some z) := by
    rwa [hsp,← Int.sub_eq_add_neg]
  let es : asm_instr := [WriteReg PC (fun rs => rs !!! PC + 1)]
  iapply ts_step_det Tgt asm_trans _ none ⟨ARunning es,<[RNine := z]>regs,mem,instrs⟩ _ _
    (SReadMem (r₁ := RNine) (r₂ := SP) (f := fun x => x + -(n : Int)))
    (by
      rintro _ ⟨u,hu,he⟩
      rw [hl] at hu
      cases hu
      exact he)
    (by intro κ p hp; cases hp; exact ⟨rfl,some z,hl,rfl⟩)
  imodintro
  imod asm_reg_mapsto_update regs RNine _ z $$ ha hr with ⟨ha,hr⟩
  imodintro
  simp only [ds_handler_lift]
  iexists es
  isplitr
  · ipureintro; trivial
  isplitr
  · ipureintro; rfl
  isplitl [hm ha]
  · simp only [asm_mod_lang,asm_state_interp]
    iframe
    iexact hi
  unfold es
  iapply sim_gen_asm_WriteReg
  isplit
  · iapply learn_regs_reg PC $$ hpc
    iapply learn_regs_done
  iframe hpc
  iintro !> %rs1 %hp1 hpc
  rw [hp1.1]
  iapply sim_gen_asm_Jump_internal π _ _ $$ hpc []
  · iapply asm_instrs_big_lookup_deep 1 addr _ (Aadd SP SP (ImmediateOp (-(n : Int)))) [Aload RNine SP (-(n : Int)), Aadd SP SP (ImmediateOp (-(n : Int)))] (by omega) rfl $$ hcode
  iintro !> hpc
  simp only [deep_to_asm_instr,op_lookup]
  iapply sim_gen_asm_WriteReg
  isplit
  · iapply learn_regs_reg SP $$ hsp
    iapply learn_regs_done
  iframe hsp
  iintro !> %rs2 %hp2 hsp
  rw [hp2.1]
  iapply sim_gen_asm_WriteReg
  isplit
  · iapply learn_regs_reg PC $$ hpc
    iapply learn_regs_done
  iframe hpc
  iintro !> %rs3 %hp3 hpc
  rw [hp3.1]
  rw [show addr + 1 + 1 = addr + 2 by omega,← Int.sub_eq_add_neg,Int.toNat_natCast]
  iapply hend $$ %z %(by omega) hex hstk hr hsp hpc
  iapply hacc
  iexists w
  iexact hw

@[rocq_alias dimsum.examples.iris.rec_to_asm.asm_fn_epilogue]
def asm_fn_epilogue (addr : Int) (n : Nat) : GMap Int asm_instr :=
  deep_to_asm_instrs addr [Aadd SP SP (n : Int), Aret]

omit [DimsumGS GF] in
private theorem release_stack (γ : SatName rec_to_asmUR) (n sp : Int) (ssz : Nat)
    (ls : List Loc) (mem : GMap Int (Option Int)) (hn : 0 ≤ n) :
    ⊢ r2a_exchange γ ls -∗ ⌈r2a_mem_stack sp ssz @ᵂ sat γ⌉ -∗ asm_mem_inv mem -∗
      ([∗list] a ∈ seqZ sp n, ∃ z, a ↦ₐ z) ==∗ r2a_exchange γ ls ∗
      ⌈r2a_mem_stack (sp + n) (ssz + n.toNat) @ᵂ sat γ⌉ ∗ asm_mem_inv mem := by
  unfold r2a_exchange r2a_exchange_rem
  iintro ⟨%rem,%hsub,%hnodup,hbr,hi,ht,hγ,hl⟩ hstk hm hmem
  iapply weak_embed_bupd_elim (sat γ) $$ hγ
  imod r2a_memUR_trade_uninit (sat γ) weak_embed_id r2a_mem asm_mem_own mem (seqZ sp n)
    $$ ht [hm] [hmem] with ⟨ht,hm,hmem⟩
  · simp only [weak_embed_id,weak_embed_id_embed,id_eq]; iexact hm
  · simp only [weak_embed_id,weak_embed_id_embed,id_eq]; iexact hmem
  imod memUR_trader_switch (sat γ) weak_embed_id r2a_mem asm_mem_own mem $$ ht hm with ⟨ht,hm⟩
  imod r2a_mem_delete n mem sp ssz hn $$ [hstk hm] [hmem] with hs
  · unfold r2a_mem_inv
    iframe
  · unfold r2a_mem_uninit
    iexact hmem
  unfold r2a_mem_inv
  icases hs with ⟨hstk,hm⟩
  imodintro
  iintro hγ
  iapply weak_embed_bupd_elim weak_embed_id $$ []
  · simp only [weak_embed_id,weak_embed_id_embed]
    itrivial
  imod memUR_trader_switch weak_embed_id (sat γ) asm_mem_own r2a_mem mem $$ ht hm with ⟨ht,hm⟩
  iintro !> _ !>
  ieval (simp only [weak_embed_id,weak_embed_id_embed,id_eq]) at hm
  iframe hm hstk
  iexists rem
  iframe hbr hi ht hγ hl
  ipureintro
  exact ⟨hsub,hnodup⟩

@[rocq_alias dimsum.examples.iris.rec_to_asm.tgt_asm_fn_epilogue]
theorem tgt_asm_fn_epilogue (π : DSHandler (GF := GF) true Tgt (mtrans AsmLang)) (γ : SatName rec_to_asmUR)
    (n : Nat) (sp : Int) (ssz : Nat) (ret addr : Int) (ls : List Loc) (hn : 0 ≤ (n : Int)) :
    ⊢ (↪ₐ∗ (asm_fn_epilogue addr n)) -∗ r2a_exchange γ ls -∗
      ⌈r2a_mem_stack sp ssz @ᵂ sat γ⌉ -∗ ([∗list] a ∈ seqZ sp n, ∃ z, a ↦ₐ z) -∗
      PC ↦ᵣ addr -∗ SP ↦ᵣ sp -∗ LR ↦ᵣ ret -∗
      (r2a_exchange γ ls -∗ ⌈r2a_mem_stack (sp + n) (ssz + n) @ᵂ sat γ⌉ -∗
        PC ↦ᵣ ret -∗ LR ↦ᵣ ret -∗ SP ↦ᵣ (sp + n) -∗ TGT [] @ π {{ - }}) -∗
      TGT [] @ π {{ - }} := by
  unfold asm_fn_epilogue
  iintro #hcode hex hstk hmem hpc hsp hlr hend
  iapply sim_gen_asm_Jump_internal π _ _ $$ hpc []
  · iapply asm_instrs_big_lookup_deep 0 addr _ (Aadd SP SP (n : Int)) [Aadd SP SP (n : Int), Aret] (by omega) rfl $$ hcode
  iintro !> hpc
  simp only [deep_to_asm_instr,op_lookup]
  iapply sim_gen_asm_WriteReg
  isplit
  · iapply learn_regs_reg SP $$ hsp
    iapply learn_regs_done
  iframe hsp
  iintro !> %rs1 %hp1 hsp
  rw [hp1.1]
  iapply sim_gen_asm_WriteReg
  isplit
  · iapply learn_regs_reg PC $$ hpc
    iapply learn_regs_done
  iframe hpc
  iintro !> %rs2 %hp2 hpc
  rw [hp2.1]
  iapply sim_gen_expr_steps_None
  iintro %σ %ctx %he hs'
  rcases σ with ⟨x,regs,mem,instrs⟩
  cases ctx
  simp only [asm_mod_lang] at he
  subst x
  ieval (simp only [asm_mod_lang,asm_state_interp]) at hs'
  icases hs' with ⟨#hi,hm,ha⟩
  iapply bupd_sim_gen
  imod release_stack γ n sp ssz ls mem hn $$ hex hstk hm hmem with ⟨hex,hstk,hm⟩
  imodintro
  iapply sim_gen_stop
  simp only [ds_handler_lift]
  iexists ([] : asm_instr)
  isplitr
  · ipureintro; trivial
  isplitr
  · ipureintro; rfl
  isplitl [hm ha]
  · simp only [asm_mod_lang,asm_state_interp]
    iframe
    iexact hi
  iapply sim_gen_asm_Jump_internal π _ _ $$ hpc []
  · iapply asm_instrs_big_lookup_deep 1 addr _ (Aret) [Aadd SP SP (n : Int), Aret] (by omega) rfl $$ hcode
  iintro !> hpc
  simp only [deep_to_asm_instr]
  iapply sim_gen_asm_WriteReg
  isplit
  · iapply learn_regs_reg LR $$ hlr
    iapply learn_regs_done
  iframe hpc
  iintro !> %rs3 %hp3 hpc
  rw [hp3.1]
  rw [Int.toNat_natCast]
  iapply hend $$ hex hstk hpc hlr hsp

@[rocq_alias dimsum.examples.iris.rec_to_asm.asm_fn]
def asm_fn (addr : Int) (num_locals : Nat) (body : List DeepAsmInstr) : GMap Int asm_instr :=
  (asm_fn_prologue addr num_locals ∪ₘ deep_to_asm_instrs (addr + 2) body) ∪ₘ
    asm_fn_epilogue (addr + 2 + body.length) num_locals

@[rocq_alias dimsum.examples.iris.rec_to_asm.asm_fn_prologue_subseteq_asm_fn]
theorem asm_fn_prologue_subseteq_asm_fn (a : Int) (n : Nat) (b : List DeepAsmInstr) :
    asm_fn_prologue a n ⊆ asm_fn a n b :=
  PartialMap.subset_trans (map_union_subseteq_l _ _) (map_union_subseteq_l _ _)

@[rocq_alias dimsum.examples.iris.rec_to_asm.asm_fn_epilogue_subseteq_asm_fn]
theorem asm_fn_epilogue_subseteq_asm_fn (a : Int) (n : Nat) (b : List DeepAsmInstr) :
    asm_fn_epilogue (a + 2 + b.length) n ⊆ asm_fn a n b := by
  rw [asm_fn,← map_union_assoc]
  refine PartialMap.subset_trans (map_union_subseteq_r _ _ ?_) (map_union_subseteq_r _ _ ?_)
  · intro k hk
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp hk.1
    obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp hk.2
    have hi := deep_to_asm_instrs_Some _ _ _ _ hx
    have hj := deep_to_asm_instrs_Some _ _ _ _ hy
    simp only [List.length_cons,List.length_nil] at hj
    omega
  intro k hk
  obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp hk.1
  have hi := deep_to_asm_instrs_Some _ _ _ _ hx
  simp only [List.length_cons,List.length_nil] at hi
  rcases (lookup_union_is_Some _ _ _).mp hk.2 with hy|hy
  · rw [deep_to_asm_instrs_is_Some] at hy
    omega
  obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp hy
  have hj := deep_to_asm_instrs_Some _ _ _ _ hy
  omega

@[rocq_alias dimsum.examples.iris.rec_to_asm.fn_body_subseteq_asm_fn]
theorem fn_body_subseteq_asm_fn (a : Int) (n : Nat) (b : List DeepAsmInstr) :
    deep_to_asm_instrs (a + 2) b ⊆ asm_fn a n b := by
  refine PartialMap.subset_trans (map_union_subseteq_r _ _ ?_) (map_union_subseteq_l _ _)
  intro k hk
  obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp hk.1
  obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp hk.2
  have hi := deep_to_asm_instrs_Some _ _ _ _ hx
  have hj := deep_to_asm_instrs_Some _ _ _ _ hy
  simp only [List.length_cons,List.length_nil] at hi
  omega

@[rocq_alias dimsum.examples.iris.rec_to_asm.asm_fn_lookup_is_Some]
theorem asm_fn_lookup_is_Some (n : Nat) (a : Int) (b : List DeepAsmInstr) (a' : Int) :
    (asm_fn a n b !! a').isSome ↔ a ≤ a' ∧ a' < a + b.length + 4 := by
  unfold asm_fn
  simp only [asm_fn_prologue,asm_fn_epilogue,lookup_union_is_Some,deep_to_asm_instrs_is_Some,
    List.length_cons,List.length_nil]
  omega

@[rocq_alias dimsum.examples.iris.rec_to_asm.asm_fn_lookup_Some]
theorem asm_fn_lookup_Some (n : Nat) (a : Int) (b : List DeepAsmInstr) (a' : Int) (i : asm_instr)
    (h : asm_fn a n b !! a' = some i) : a ≤ a' ∧ a' < a + b.length + 4 :=
  (asm_fn_lookup_is_Some n a b a').mp (Option.isSome_of_eq_some h)

@[rocq_alias dimsum.examples.iris.rec_to_asm.in_dom_asm_fn]
theorem in_dom_asm_fn (addr' addr : Int) (n : Nat) (body : List DeepAsmInstr) :
    addr' ∈ (FiniteMap.dom_set (asm_fn addr n body) : GSet Int) ↔
      addr ≤ addr' ∧ addr' < addr + body.length + 4 :=
  mem_dom_set.trans (asm_fn_lookup_is_Some n addr body addr')

@[rocq_alias dimsum.examples.iris.rec_to_asm.asm_fn_lookup_None]
theorem asm_fn_lookup_None (n : Nat) (a : Int) (b : List DeepAsmInstr) (a' : Int) :
    asm_fn a n b !! a' = none ↔ a' < a ∨ a + b.length + 4 ≤ a' := by
  rw [← Option.not_isSome_iff_eq_none,← mem_dom_set (S := GSet Int),in_dom_asm_fn]
  omega

end prologue_epilogue

-- The pin's prologue section also generalizes the ambient Hotpot instance.
@[rocq_alias dimsum.examples.iris.rec_to_asm.asm_fn_asm_instrs_auth]
theorem asm_fn_asm_instrs_auth {GF : BundledGFunctors.{s+1,s+1,s+1}} [DimsumGS GF]
    [AsmGS GF] (n : Nat) (a : Int) (b : List DeepAsmInstr) (instrs : GMap Int asm_instr)
    (hs : asm_fn a n b ⊆ instrs) :
    ⊢ asm_instrs_auth (GF := GF) instrs -∗ (↪ₐ∗ (asm_fn_prologue a n)) ∗
      (↪ₐ∗ (deep_to_asm_instrs (a + 2) b)) ∗ (↪ₐ∗ (asm_fn_epilogue (a + 2 + b.length) n)) := by
  iintro #ha
  isplit
  · iapply asm_subseteq_instrs_big_intro _ _ (PartialMap.subset_trans (asm_fn_prologue_subseteq_asm_fn a n b) hs) $$ ha
  isplit
  · iapply asm_subseteq_instrs_big_intro _ _ (PartialMap.subset_trans (fn_body_subseteq_asm_fn a n b) hs) $$ ha
  iapply asm_subseteq_instrs_big_intro _ _ (PartialMap.subset_trans (asm_fn_epilogue_subseteq_asm_fn a n b) hs) $$ ha

attribute [irreducible] asm_fn_prologue asm_fn_epilogue

@[rocq_alias dimsum.examples.iris.rec_to_asm.r2a_tmp_registers]
def r2a_tmp_registers : List Ident :=
  [Ident.ofString "R1", Ident.ofString "R2", Ident.ofString "R3", Ident.ofString "R4",
    Ident.ofString "R5", Ident.ofString "R6", Ident.ofString "R7", Ident.ofString "R8",
    Ident.ofString "R9", Ident.ofString "R10", Ident.ofString "R11", Ident.ofString "R12",
    Ident.ofString "R13", Ident.ofString "R14", Ident.ofString "R15", Ident.ofString "R16",
    Ident.ofString "R17"]

section r2a_lifting

instance rec_to_asmUR_core_cancelable (x : rec_to_asmUR) : CoreCancelable x := by
  refine prod_total_core_cancelable x (h₂ := ?_)
  refine prod_total_core_cancelable x.2 (h₂ := ?_)
  exact prod_total_core_cancelable x.2.2

variable {GF : BundledGFunctors.{s+1,s+1,s+1}} [DimsumGS GF] [SatG GF rec_to_asmUR]
  {m : ModTrans.{s,0} rec_event} {addrs : GSet Int} [VisNoAng m] [Inhabited m.m_state]
  {γ : PrepostMNames m} {γs : SatName rec_to_asmUR} [RecGS GF] [AsmGS GF]
local bi (IProp GF)
local notation "Wrap" =>
  prepost_trans (rec_to_asm_pre addrs) (rec_to_asm_post addrs) m
local notation "Target" => DSHandler (GF := GF) true Tgt Wrap

omit [DimsumGS GF] [SatG GF rec_to_asmUR] [RecGS GF] in
private theorem split_touched (rs : GMap Ident Int) :
    ⊢ reg_col (GF := GF) touched_registers rs -∗
      RZero ↦ᵣ (rs !!! RZero) ∗ reg_col r2a_tmp_registers rs ∗ LR ↦ᵣ (rs !!! LR) ∗
      PC ↦ᵣ (rs !!! PC) ∗ reg_col saved_registers rs := by
  have hs : [RZero,LR,PC] ⊆+ tmp_registers :=
    Submseteq.iff_subperm.mpr (List.Sublist.subperm (by decide))
  have hd : list_difference tmp_registers [RZero,LR,PC] = r2a_tmp_registers := by decide
  rw [touched_registers,(reg_col_app _ _ _).to_eq]
  iintro ⟨ht,hs⟩
  ihave ⟨ht,hr⟩ := reg_col_split [RZero,LR,PC] rs tmp_registers hs $$ ht
  ieval (simp only [bigSepL_cons.to_eq]) at hr
  icases hr with ⟨h0,hlr,hpc,-⟩
  rw [← hd]
  iframe

omit [DimsumGS GF] [SatG GF rec_to_asmUR] [RecGS GF] in
private theorem forget_regs (rs : GMap Ident Int) (l : List Ident) :
    ([∗list] r ∈ l, r ↦ᵣ (rs !!! r)) ⊢@{IProp GF} [∗list] r ∈ l, r ↦ᵣ? := by
  apply bigSepL_mono
  intro i r _
  iintro hr
  iexists (rs !!! r)
  iexact hr

omit [DimsumGS GF] in
private theorem close_exchange (γs : SatName rec_to_asmUR) (mem : GMap Int (Option Int)) :
    ⊢ r2a_exchange γs [] -∗ asm_mem_inv mem ==∗
      ∃ h, rec_inv h ∗ ⌈r2a_heap_inv h @ᵂ sat γs⌉ ∗ ⌈r2a_memUR_inv mem @ᵂ sat γs⌉ ∗
        memUR_trader weak_embed_id (sat γs) asm_mem_own r2a_mem ∗ ⌈{sat γs}⌉ := by
  iintro hex hm
  ihave ⟨hbr,hi,ht,hγ⟩ := r2a_exchange_close γs $$ hex
  iapply weak_embed_bupd_elim (sat γs) $$ hγ
  imod memUR_trader_switch (sat γs) weak_embed_id r2a_mem asm_mem_own mem $$ ht [hm] with ⟨ht,hm⟩
  · simp only [weak_embed_id,weak_embed_id_embed,id_eq]; iexact hm
  ihave ⟨%h,hh,hhw⟩ := heapUR_broker_close weak_embed_id (sat γs) rec_heap_own r2a_heap $$ hbr
  iintro !> hγ !>
  ieval (simp only [weak_embed_id,weak_embed_id_embed,id_eq]) at hh
  iexists h
  unfold r2a_heap_inv
  iframe

@[rocq_alias dimsum.examples.iris.rec_to_asm.r2a_waiting_tgt_intro_Return]
theorem r2a_waiting_tgt_intro_Return {π : Target} (r30 : Int) (rs rs' : GMap Ident Int)
    (cs : List RecToAsmStackItem) (x : UPred rec_to_asmUR) :
    ⊢ (∀ e, |~[(¿e) @ π]~>
        ∃ regs mem ssz ret retZ, ⌜e = EAJump regs mem⌝ ∗
          RZero ↦ᵣ retZ ∗ PC ↦ᵣ r30 ∗ LR ↦ᵣ r30 ∗ reg_col r2a_tmp_registers regs ∗
          reg_col saved_registers rs ∗ asm_mem_inv mem ∗ asm_reg_auth regs ∗
          ⌈r2a_mem_stack (rs !!! SP) ssz @ᵂ sat γs⌉ ∗ r2a_exchange γs [] ∗
          ⌈r2a_val_rel ret retZ @ᵂ sat γs⌉ ∗
          |==> (⌈x @ᵂ sat γs⌉ ∗ ∀ x' h' ς', r2a_closed γs x' regs -∗ rec_inv h' -∗
            |~[- @ π]~> prepost_recv_switch π γ γs (R2A cs regs) x' (ERReturn ret h' ς'))) -∗
      prepost_waiting π γ (R2A (R2AI true r30 rs :: cs) rs') x := by
  iintro hs
  iapply prepost_waiting_tgt_intro (γs := γs)
  iintro !> %e
  iapply switch_mod_bupd
  imod hs $$ %e with ⟨%regs,%mem,%ssz,%ret,%retZ,%he,h0,hpc,hlr,htmp,hsaved,hm,ha,hstk,hex,hrel,hs⟩
  subst e
  imod hs with ⟨hx,hs⟩
  imod close_exchange γs mem $$ hex hm with ⟨%h,hh,hhw,hmw,ht,hγ⟩
  ihave %hpc := asm_reg_mapsto_lookup _ _ _ $$ ha hpc
  ihave %hr0 := asm_reg_mapsto_lookup _ _ _ $$ ha h0
  ihave %hsp := reg_col_lookup SP regs rs saved_registers (by decide) $$ ha hsaved
  ihave %hlearn := learn_regs_elim (fun r => map_preserved saved_registers rs r ∧ True) regs $$ [hsaved] ha
  · iapply learn_regs_reg_col _ _ _ $$ hsaved
    iapply learn_regs_done
  obtain ⟨hpres,_⟩ := hlearn
  imodintro
  iexists (ERReturn ret h (),R2A cs regs),
    iprop((r2a_mem_inv (regs !!! SP) ssz mem ∗ r2a_heap_inv h ∗
      [∗list] _i ↦ v;av ∈ [ret];[retZ], r2a_val_rel v av) ∗ True)
  isplitr
  · ipureintro
    refine ⟨false,h,ssz,[ret],[retZ],ret,retZ,⟨rfl,rfl⟩,rs,cs,?_,⟨hr0,hpres⟩,rfl,rfl⟩
    simp only [hpc]
  imodintro
  iframe hγ hx
  isplitl [hstk hhw hmw hrel]
  · rw [hsp,bigSepL2_cons.to_eq,bigSepL2_nil.to_eq]
    unfold r2a_mem_inv
    iframe
  ihave ⟨hr,ha⟩ := reg_col_construct touched_registers regs $$ ha [htmp hsaved h0 hlr hpc]
  · ihave htmp := reg_col_big_sepL _ _ $$ htmp
    ihave hsaved := reg_col_big_sepL _ _ $$ hsaved
    rw [show touched_registers = RZero :: (r2a_tmp_registers ++ LR :: PC :: saved_registers) from rfl,
      bigSepL_cons.to_eq,bigSepL_append.to_eq,bigSepL_cons.to_eq,bigSepL_cons.to_eq]
    isplitl [h0]
    · iexists retZ; iexact h0
    isplitl [htmp]
    · iapply forget_regs regs _ $$ htmp
    isplitl [hlr]
    · iexists r30; iexact hlr
    isplitl [hpc]
    · iexists r30; iexact hpc
    iapply forget_regs rs _ $$ hsaved
  iintro %x' hc
  iapply hs $$ %x' %h %() [ha ht hc hr] hh
  unfold r2a_closed
  iframe

@[rocq_alias dimsum.examples.iris.rec_to_asm.r2a_waiting_tgt_intro_Call]
theorem r2a_waiting_tgt_intro_Call {π : Target} (s : RecToAsmState) (x : UPred rec_to_asmUR) :
    ⊢ (▷ₒ (∀ e, |~[(¿e) @ π]~>
        ∃ regs mem ssz f vs avs pc r30, ⌜e = EAJump regs mem⌝ ∗
          ⌜r2a_args_pure 0 avs regs⌝ ∗ ⌜pc ∈ addrs⌝ ∗ ⌜r30 ∉ addrs⌝ ∗
          PC ↦ᵣ pc ∗ RZero ↦ᵣ (regs !!! RZero) ∗ LR ↦ᵣ r30 ∗
          asm_mem_inv mem ∗ asm_reg_auth regs ∗ reg_col r2a_tmp_registers regs ∗
          reg_col saved_registers regs ∗ r2a_exchange γs [] ∗
          ⌈r2a_mem_stack (regs !!! SP) ssz @ᵂ sat γs⌉ ∗
          ⌈[∗list] _i ↦ v;av ∈ vs;avs, r2a_val_rel v av @ᵂ sat γs⌉ ∗
          ⌈r2a_f2i_incl (<[f := pc]>∅) ∅ @ᵂ sat γs⌉ ∗
          |==> (⌈x @ᵂ sat γs⌉ ∗ ∀ x' h' ς', r2a_closed γs x' regs -∗ rec_inv h' -∗
            |~[- @ π]~> prepost_recv_switch π γ γs (R2A (R2AI false r30 regs :: s.r2a_calls) regs) x'
              (ERCall f vs h' ς')))) -∗ prepost_waiting π γ s x := by
  iintro hs
  iapply prepost_waiting_tgt_intro (γs := γs)
  imod hs with hs
  iintro %e
  iapply switch_mod_bupd
  imod hs $$ %e with ⟨%regs,%mem,%ssz,%f,%vs,%avs,%pc,%r30,%he,%hargs,%hpin,%hlout,hpc,h0,hlr,
    hm,ha,htmp,hsaved,hex,hstk,hv,hf,hs⟩
  subst e
  imod hs with ⟨hx,hs⟩
  imod close_exchange γs mem $$ hex hm with ⟨%h,hh,hhw,hmw,ht,hγ⟩
  ihave %hpc := asm_reg_mapsto_lookup _ _ _ $$ ha hpc
  ihave %hlr := asm_reg_mapsto_lookup _ _ _ $$ ha hlr
  subst pc r30
  imodintro
  iexists (ERCall f vs h (),R2A (R2AI false (regs !!! LR) regs :: s.r2a_calls) regs),
    iprop((r2a_mem_inv (regs !!! SP) ssz mem ∗ r2a_heap_inv h ∗
      [∗list] _i ↦ v;av ∈ vs;avs, r2a_val_rel v av) ∗ r2a_f2i_incl (<[f := (regs !!! PC)]>∅) ∅ ∗ True)
  isplitr
  · ipureintro
    exact ⟨true,h,ssz,vs,avs,f,hargs,hpin,hlout,rfl,rfl⟩
  imodintro
  iframe hγ hx
  isplitl [hstk hhw hmw hv hf]
  · unfold r2a_mem_inv
    iframe
  iintro %x' hc
  iapply hs $$ %x' %h %() [ha ht hc h0 htmp hlr hpc hsaved] hh
  unfold r2a_closed
  iframe ha ht hc
  rw [show touched_registers = RZero :: (r2a_tmp_registers ++ LR :: PC :: saved_registers) from rfl,
    (reg_col_cons _ _ _).to_eq,(reg_col_app _ _ _).to_eq,(reg_col_cons _ _ _).to_eq,
    (reg_col_cons _ _ _).to_eq]
  iframe h0 hlr hpc hsaved
  ihave htmp := reg_col_big_sepL regs r2a_tmp_registers $$ htmp
  unfold reg_col
  iexact htmp

@[rocq_alias dimsum.examples.iris.rec_to_asm.r2a_tgt_out_Call]
theorem r2a_tgt_out_Call {π : Target} (s : RecToAsmState) (x : UPred rec_to_asmUR)
    (f : Ident) (vs : List RecVal) (h : HeapState) (ς : label_state) :
    ⊢ Γ_prepost_in π s x -∗ r2a_closed γs x s.r2a_last_regs -∗ rec_inv h -∗
      (∀ regs mem ssz x', ⌜regs !!! PC ∉ addrs⌝ -∗ ⌜regs !!! LR ∈ addrs⌝ -∗
        PC ↦ᵣ (regs !!! PC) -∗ RZero ↦ᵣ (regs !!! RZero) -∗ LR ↦ᵣ (regs !!! LR) -∗
        asm_mem_inv mem -∗ asm_reg_auth regs -∗ reg_col r2a_tmp_registers regs -∗
        reg_col saved_registers regs -∗ ⌈r2a_mem_stack (regs !!! SP) ssz @ᵂ sat γs⌉ -∗
        r2a_exchange γs [] -∗ ⌈[∗list] i ↦ v ∈ vs, r2a_val_rel v (regs !!! (args_registers[i]?.getD default)) @ᵂ sat γs⌉ -∗
        ⌈r2a_f2i_incl (<[f := (regs !!! PC)]>∅) ∅ @ᵂ sat γs⌉ -∗ ⌈x' @ᵂ sat γs⌉ -∗
        |~[(¡EAJump regs mem) @ π]~>
          prepost_waiting π γ (R2A (R2AI true (regs !!! LR) regs :: s.r2a_calls) s.r2a_last_regs) x') -∗
      |~[(¡ERCall f vs h ς) @ prepost_handler π γ γs] := by
  unfold r2a_closed
  iintro hin ⟨ha,ht,hc,hr⟩ hh hk
  iapply sim_tgt_prepost_out π _ _ _ $$ hin hc
  iintro %r %y %x' %hp hγ hy hx
  simp only [rec_to_asm_post,pp_to_ex,heap_of_event,vals_of_event] at hp
  obtain ⟨regs,mem,ssz,avs,hargs,hpc,hlr,hscr,rfl,rfl⟩ := hp
  unfold r2a_heap_inv r2a_mem_inv
  icases hy with ⟨⟨⟨hstk,hm⟩,⟨hhw,hi⟩,hv⟩,hf,-⟩
  ihave hbr := heapUR_broker_open weak_embed_id (sat γs) rec_heap_own r2a_heap h $$ [hh] hhw
  · simp only [weak_embed_id,weak_embed_id_embed,id_eq]; iexact hh
  imod asm_reg_auth_scramble_update _ _ _ hscr $$ hr ha with ⟨ha,hr⟩
  iapply weak_embed_bupd_elim weak_embed_id $$ []
  · simp only [weak_embed_id,weak_embed_id_embed]
    itrivial
  imod memUR_trader_switch weak_embed_id (sat γs) asm_mem_own r2a_mem mem $$ ht hm with ⟨ht,hm⟩
  iintro !> _ !>
  ieval (simp only [weak_embed_id,weak_embed_id_embed,id_eq]) at hm
  ihave hex := r2a_exchange_open γs $$ hbr hi hγ ht
  icases split_touched regs $$ hr with ⟨h0,htmp,hlr,hpc,hsaved⟩
  imod hk $$ %regs %mem %ssz %x' %hpc %hlr hpc h0 hlr hm ha htmp hsaved hstk hex [hv] hf hx with hk
  · imodintro @ᵂ
    iapply big_sepL2_const_sepL_l_1 _ vs avs
    iapply bigSepL2_impl $$ hv
    iintro !> %i %v %av %_ %h hrel
    obtain ⟨r,hr,he⟩ := hargs i av h
    rw [Nat.zero_add] at hr
    simp only [hr,Option.getD_some,he]
    iexact hrel
  iexact hk

@[rocq_alias dimsum.examples.iris.rec_to_asm.r2a_tgt_out_Return]
theorem r2a_tgt_out_Return {π : Target} (regs' old_regs : GMap Ident Int) (r30 : Int)
    (cs : List RecToAsmStackItem) (x : UPred rec_to_asmUR) (v : RecVal) (h : HeapState)
    (ς : label_state) :
    ⊢ Γ_prepost_in π (R2A (R2AI false r30 regs' :: cs) old_regs) x -∗
      r2a_closed γs x old_regs -∗ rec_inv h -∗
      (∀ regs mem ssz retZ x', PC ↦ᵣ r30 -∗ RZero ↦ᵣ retZ -∗ LR ↦ᵣ? -∗
        reg_col r2a_tmp_registers regs -∗ reg_col saved_registers regs' -∗
        asm_mem_inv mem -∗ asm_reg_auth regs -∗ ⌈r2a_mem_stack (regs !!! SP) ssz @ᵂ sat γs⌉ -∗
        r2a_exchange γs [] -∗ ⌈r2a_val_rel v retZ @ᵂ sat γs⌉ -∗ ⌈x' @ᵂ sat γs⌉ -∗
        |~[(¡EAJump regs mem) @ π]~> prepost_waiting π γ (R2A cs old_regs) x') -∗
      |~[(¡ERReturn v h ς) @ prepost_handler π γ γs] := by
  unfold r2a_closed
  iintro hin ⟨ha,ht,hc,hr⟩ hh hk
  iapply sim_tgt_prepost_out π _ _ _ $$ hin hc
  iintro %r %y %x' %hp hγ hy hx
  simp only [rec_to_asm_post,pp_to_ex,heap_of_event,vals_of_event] at hp
  obtain ⟨regs,mem,ssz,avs,rsold,cs',he,⟨hr0,hkeep⟩,hscr,rfl,rfl⟩ := hp
  cases he
  unfold r2a_heap_inv r2a_mem_inv
  icases hy with ⟨⟨⟨hstk,hm⟩,⟨hhw,hi⟩,hv⟩,-⟩
  ihave hbr := heapUR_broker_open weak_embed_id (sat γs) rec_heap_own r2a_heap h $$ [hh] hhw
  · simp only [weak_embed_id,weak_embed_id_embed,id_eq]; iexact hh
  imod asm_reg_auth_scramble_update _ _ _ hscr $$ hr ha with ⟨ha,hr⟩
  iapply weak_embed_bupd_elim weak_embed_id $$ []
  · simp only [weak_embed_id,weak_embed_id_embed]
    itrivial
  imod memUR_trader_switch weak_embed_id (sat γs) asm_mem_own r2a_mem mem $$ ht hm with ⟨ht,hm⟩
  iintro !> _ !>
  ieval (simp only [weak_embed_id,weak_embed_id_embed,id_eq]) at hm
  ihave hex := r2a_exchange_open γs $$ hbr hi hγ ht
  icases split_touched regs $$ hr with ⟨h0,htmp,hlr,hpc,hsaved⟩
  icases weak_embed_mono (sat γs) bigSepL2_cons_inv_left.mp $$ hv with ⟨%av,%as',%he,#hv,-⟩
  subst avs
  simp only [List.getElem?_cons_zero,Option.getD_some] at hr0
  rw [hr0]
  iapply hk $$ %regs %mem %ssz %av %x' hpc h0 [hlr] htmp [hsaved] hm ha hstk hex hv hx
  · iexists (regs !!! LR); iexact hlr
  unfold reg_col
  iapply (bigSepL_mono (fun {k r} h => ?_)) $$ hsaved
  rw [map_preserved_elem_of_eq r _ _ _ (List.mem_iff_getElem?.mpr ⟨k,h⟩) hkeep]

attribute [irreducible] r2a_exchange r2a_closed

end r2a_lifting

section asm_stack
variable {GF : BundledGFunctors.{v,v,v}} [AsmGS GF]
local bi (IProp GF)

@[rocq_alias dimsum.examples.iris.rec_to_asm.asm_stack_guard]
def asm_stack_guard (sp : Int) (ssz : Nat) : IProp GF :=
  iprop([∗map] a ↦ v ∈ ((FiniteMap.map_seqZ (sp - ssz - GUARD_PAGE_SIZE)
      (List.replicate (locked Int.toNat GUARD_PAGE_SIZE) none)) : GMap Int (Option Int)), a ↦ₐ? v)

@[rocq_alias dimsum.examples.iris.rec_to_asm.asm_stack_live]
def asm_stack_live (sp : Int) (ssz : Nat) : IProp GF :=
  iprop([∗list] a ∈ seqZ (sp - ssz) ssz, ∃ v, a ↦ₐ v)

@[rocq_alias dimsum.examples.iris.rec_to_asm.asm_mem_stack]
def asm_mem_stack (sp : Int) (ssz : Nat) : IProp GF :=
  iprop(asm_stack_guard sp ssz ∗ asm_stack_live sp ssz)

@[rocq_alias dimsum.examples.iris.rec_to_asm.r2a_exchange_stack_to_asm]
theorem r2a_exchange_stack_to_asm [SatG GF rec_to_asmUR] [RecGS GF]
    (γ : SatName rec_to_asmUR) (sp : Int) (ssz : Nat) (mem : GMap Int (Option Int)) :
    ⊢ r2a_exchange γ [] -∗ asm_mem_inv mem -∗ ⌈r2a_mem_stack sp ssz @ᵂ sat γ⌉ ==∗
      r2a_exchange γ [] ∗ asm_mem_inv mem ∗ asm_mem_stack sp ssz := by
  iintro hex hm hstk
  ihave ⟨hbr,hi,ht,hγ⟩ := r2a_exchange_close γ $$ hex
  unfold asm_mem_stack asm_stack_guard asm_stack_live
  unfold r2a_mem_stack r2a_guard_page r2a_mem_map r2a_mem_uninit
  icases hstk with ⟨hg,hl⟩
  iapply weak_embed_bupd_elim (sat γ) $$ hγ
  imod memUR_trader_switch (sat γ) weak_embed_id r2a_mem asm_mem_own mem $$ ht [hm] with ⟨ht,hm⟩
  · simp only [weak_embed_id,weak_embed_id_embed,id_eq]; iexact hm
  imodintro
  iintro hγ
  iapply weak_embed_bupd_elim weak_embed_id $$ []
  · simp only [weak_embed_id,weak_embed_id_embed]
    itrivial
  imod memUR_trade_ptsto_big weak_embed_id (sat γ) asm_mem_own r2a_mem mem _ $$ ht hm hg with ⟨ht,hm,hg⟩
  imod r2a_memUR_trade_uninit weak_embed_id (sat γ) asm_mem_own r2a_mem mem _ $$ ht hm hl with ⟨ht,hm,hl⟩
  imod memUR_trader_switch weak_embed_id (sat γ) asm_mem_own r2a_mem mem $$ ht hm with ⟨ht,hm⟩
  iintro !> _ !>
  ieval (simp only [weak_embed_id,weak_embed_id_embed,id_eq]) at hm
  ieval (simp only [weak_embed_id,weak_embed_id_embed,id_eq]) at hg
  ieval (simp only [weak_embed_id,weak_embed_id_embed,id_eq]) at hl
  iframe hm hg hl
  iapply r2a_exchange_open γ $$ hbr hi hγ ht

@[rocq_alias dimsum.examples.iris.rec_to_asm.r2a_exchange_stack_from_asm]
theorem r2a_exchange_stack_from_asm [SatG GF rec_to_asmUR] [RecGS GF]
    (γ : SatName rec_to_asmUR) (sp : Int) (ssz : Nat) (mem : GMap Int (Option Int)) :
    ⊢ r2a_exchange γ [] -∗ asm_mem_inv mem -∗ asm_mem_stack sp ssz ==∗
      r2a_exchange γ [] ∗ asm_mem_inv mem ∗ ⌈r2a_mem_stack sp ssz @ᵂ sat γ⌉ := by
  iintro hex hm hstk
  ihave ⟨hbr,hi,ht,hγ⟩ := r2a_exchange_close γ $$ hex
  unfold asm_mem_stack asm_stack_guard asm_stack_live
  unfold r2a_mem_stack r2a_guard_page r2a_mem_map r2a_mem_uninit
  icases hstk with ⟨hg,hl⟩
  iapply weak_embed_bupd_elim (sat γ) $$ hγ
  imod memUR_trade_ptsto_big (sat γ) weak_embed_id r2a_mem asm_mem_own mem
    (FiniteMap.map_seqZ (sp - ssz - GUARD_PAGE_SIZE)
      (List.replicate (locked Int.toNat GUARD_PAGE_SIZE) none)) $$ ht [hm] [hg] with ⟨ht,hm,hg⟩
  · simp only [weak_embed_id,weak_embed_id_embed,id_eq]; iexact hm
  · simp only [weak_embed_id,weak_embed_id_embed,id_eq]; iexact hg
  imod r2a_memUR_trade_uninit (sat γ) weak_embed_id r2a_mem asm_mem_own mem (seqZ (sp - ssz) ssz)
    $$ ht hm [hl] with ⟨ht,hm,hl⟩
  · simp only [weak_embed_id,weak_embed_id_embed,id_eq]; iexact hl
  iintro !> hγ !>
  ieval (simp only [weak_embed_id,weak_embed_id_embed,id_eq]) at hm
  iframe hm hg hl
  iapply r2a_exchange_open γ $$ hbr hi hγ ht

@[rocq_alias dimsum.examples.iris.rec_to_asm.asm_guard_page_lookup]
theorem asm_guard_page_lookup (a sp : Int) (ssz : Nat) (mem : GMap Int (Option Int))
    (ha : sp - ssz - GUARD_PAGE_SIZE ≤ a ∧ a < sp - ssz) :
    ⊢ asm_mem_inv mem -∗ asm_mem_stack sp ssz -∗ ⌜mem !! a = some none⌝ := by
  unfold asm_mem_stack asm_stack_guard
  iintro hm ⟨hg,-⟩
  ihave %hs := memUR_lookup_big asm_mem_own _ _ _ $$ hm hg
  ipureintro
  refine lookup_weaken _ _ _ _ ?_ hs
  rw [lookup_map_seqZ_Some,List.getElem?_replicate,← lock Int.toNat]
  exact ⟨ha.1,ite_eq_left (by omega)⟩

@[rocq_alias dimsum.examples.iris.rec_to_asm.asm_mem_exists]
theorem asm_mem_exists (n sp : Int) (ssz : Nat) (mem : GMap Int (Option Int))
    (hn : 0 < n ∧ n ≤ GUARD_PAGE_SIZE) :
    ⊢ asm_mem_inv mem -∗ asm_mem_stack sp ssz -∗ ⌜∃ v, mem !! (sp - n) = some v⌝ := by
  iintro hm hs
  by_cases h : n ≤ ssz
  · unfold asm_mem_stack asm_stack_live
    icases hs with ⟨-,hs⟩
    have hl := (lookup_seqZ (sp - ssz) ssz ((ssz : Int) - n).toNat (sp - n)).mpr (by omega)
    ihave ⟨%v,ha⟩ := bigSepL_lookup hl $$ hs
    ihave %he := memUR_lookup asm_mem_own mem _ _ _ $$ hm ha
    ipureintro
    exact ⟨_,he⟩
  ihave %he := asm_guard_page_lookup (sp - n) sp ssz mem (by omega) $$ hm hs
  ipureintro
  exact ⟨_,he⟩

@[rocq_alias dimsum.examples.iris.rec_to_asm.asm_mem_stack_alloc]
theorem asm_mem_stack_alloc (n sp : Int) (ssz : Nat) (mem : GMap Int (Option Int)) (v : Int)
    (he : mem !! (sp - n) = some (some v)) (hn : 0 ≤ n ∧ n ≤ GUARD_PAGE_SIZE) :
    ⊢ asm_mem_inv mem -∗ asm_mem_stack sp ssz -∗ ⌜n ≤ (ssz : Int)⌝ ∗ asm_mem_inv mem ∗
      asm_mem_stack (sp - n) (ssz - n.toNat) ∗ ([∗list] a ∈ seqZ (sp - n) n, ∃ v, a ↦ₐ v) := by
  iintro hm hs
  by_cases h : n ≤ ssz
  · unfold asm_mem_stack asm_stack_guard asm_stack_live
    icases hs with ⟨hg,hl⟩
    have hs : seqZ (sp - ssz) ssz = seqZ (sp - ssz) (ssz - n) ++ seqZ (sp - n) n := by
      rw [← show sp - ssz + (ssz - n) = sp - n by omega,← seqZ_app _ _ _ (by omega) hn.1]
      rw [show (ssz : Int) - n + n = ssz by omega]
    rw [show sp - n - ((ssz - n.toNat : Nat) : Int) = sp - ssz by omega,
      show ((ssz - n.toNat : Nat) : Int) = ssz - n by omega,hs,bigSepL_append.to_eq]
    icases hl with ⟨hl,ha⟩
    iframe
    ipureintro; exact h
  iunfold asm_mem_stack at hs
  icases hs with ⟨hg,-⟩
  iunfold asm_stack_guard at hg
  have hl : (FiniteMap.map_seqZ (sp - ssz - GUARD_PAGE_SIZE)
      (List.replicate (locked Int.toNat GUARD_PAGE_SIZE) none) : GMap Int (Option Int)) !!
        (sp - n) = some none := by
    rw [lookup_map_seqZ_Some,List.getElem?_replicate,← lock Int.toNat]
    exact ⟨by omega,ite_eq_left (by omega)⟩
  icases (bigSepM_lookup_acc hl).mp $$ hg with ⟨ha,-⟩
  ihave %he' := memUR_lookup asm_mem_own _ _ _ _ $$ hm ha
  simp [he] at he'

@[rocq_alias dimsum.examples.iris.rec_to_asm.asm_mem_stack_delete]
theorem asm_mem_stack_delete (n sp : Int) (ssz : Nat) (hn : 0 ≤ n) :
    ⊢ asm_mem_stack sp ssz -∗ ([∗list] a ∈ seqZ sp n, ∃ v, a ↦ₐ v) -∗
      asm_mem_stack (sp + n) (ssz + n.toNat) := by
  unfold asm_mem_stack asm_stack_guard asm_stack_live
  iintro ⟨hg,hl⟩ hm
  rw [show sp + n - ((ssz + n.toNat : Nat) : Int) = sp - ssz by omega,
    show ((ssz + n.toNat : Nat) : Int) = ssz + n by omega,
    seqZ_app _ _ _ (by omega) hn,show sp - ssz + ssz = sp by omega,bigSepL_append.to_eq]
  iframe

end asm_stack

section stack_store
variable {GF : BundledGFunctors.{s+1,s+1,s+1}} [AsmGS GF] [DimsumGS GF]
local bi (IProp GF)
local notation "AsmLang" => asm_mod_lang (GF := GF)

@[rocq_alias dimsum.examples.iris.rec_to_asm.asm_mem_stack_store_below_sp]
theorem asm_mem_stack_store_below_sp (R : Ident) (π : DSHandler (GF := GF) true Tgt (mtrans AsmLang))
    (v sp : Int) (ssz : Nat) (es : asm_instr) :
    ⊢ asm_mem_stack sp ssz -∗ R ↦ᵣ v -∗ SP ↦ᵣ sp -∗
      (⌜1 ≤ ssz⌝ -∗ asm_mem_stack (sp - 1) (ssz - 1) -∗ R ↦ᵣ v -∗ SP ↦ᵣ sp -∗
        (sp - 1) ↦ₐ v -∗ TGT es @ π {{ - }}) -∗
      TGT (WriteMem R SP (fun z => z + -1) :: es) @ π {{ - }} := by
  iintro hstk hr hsp hend
  iapply sim_gen_expr_steps_None
  iintro %σ %ctx %he hs'
  rcases σ with ⟨x,regs,mem,instrs⟩
  cases ctx
  simp only [asm_mod_lang] at he
  subst x
  ieval (simp only [asm_mod_lang,asm_state_interp]) at hs'
  icases hs' with ⟨#hi,hm,ha⟩
  ihave %hr := asm_reg_mapsto_lookup _ _ _ $$ ha hr
  subst v
  ihave %hsp := asm_reg_mapsto_lookup _ _ _ $$ ha hsp
  ihave %hv := asm_mem_exists 1 sp ssz mem (by decide) $$ hm hstk
  obtain ⟨_ | z,hv⟩ := hv
  · iapply sim_gen_bind
    iapply sim_tgt_step_end
    iintro %κ %p %h
    cases h
    imodintro
    iexists AsmState.mk AHalted regs mem instrs
    isplit
    · ipureintro
      exact ⟨none,by simpa only [hsp,← Int.sub_eq_add_neg] using hv,rfl⟩
    iintro !> !>
    simp only [ds_handler_lift]
    iright
    isplit
    · ipureintro; trivial
    iapply sim_tgt_step_end
    iintro %κ %p %h
    cases h
  ihave ⟨%hle,hm,hstk,hl⟩ := asm_mem_stack_alloc 1 sp ssz mem z hv (by decide) $$ hm hstk
  have hl : (seqZ (sp - 1) 1)[0]? = some (sp - 1) := (lookup_seqZ _ _ _ _).mpr (by omega)
  ihave ⟨%w,hw⟩ := bigSepL_lookup hl $$ hl
  iapply sim_gen_step_end
  have ha' : regs !!! SP + -1 = sp - 1 := by rw [hsp,Int.sub_eq_add_neg]
  have hx : mem !! (regs !!! SP + -1) = some (some z) := by rwa [ha']
  iapply ts_step_det Tgt asm_trans _ none
    ⟨ARunning es,regs,<[sp - 1 := some (regs !!! R)]>mem,instrs⟩ _ _
    (SWriteMem (r₁ := R) (r₂ := SP) (f := fun x => x + -1))
    (by
      rintro _ ⟨u,hu,he⟩
      rw [hx] at hu
      cases hu
      rw [ha'] at he
      exact he)
    (by intro κ p hp; cases hp; exact ⟨rfl,some z,hx,by rw [← ha']⟩)
  imodintro
  imod memUR_update asm_mem_own (some (regs !!! R)) mem _ _ $$ hm hw with ⟨hm,hw⟩
  imodintro
  simp only [ds_handler_lift]
  iexists es
  isplitr
  · ipureintro; trivial
  isplitr
  · ipureintro; rfl
  isplitl [hm ha]
  · simp only [asm_mod_lang,asm_state_interp]
    iframe
    iexact hi
  rw [show Int.toNat 1 = 1 from rfl]
  iapply hend $$ %(by omega) hstk hr hsp hw

end stack_store

end HotpotR2A

end DimSum.Examples
