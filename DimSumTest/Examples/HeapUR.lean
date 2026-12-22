module

public import DimSum.Examples.HeapUR
public import DimSumTest.Iris.BiOwn

@[expose] public section

namespace DimSumTest.HeapUR
open DimSum DimSum.Examples Iris Iris.Std Iris.Std.PartialMap Iris.BI Iris.ORA
local stepindex Nat

variable [RecLabelParams]
section Cells
local bi (UPred heapUR)

abbrev own := DimSumTest.BiOwn.baseOwn heapUR

-- Exactly the small sorts needed by the Rec wrapper and the shared-location view.
example : Shrink.{0,0} (HeapView Loc (Agree RecVal) (GMap Loc)) := inferInstance
example : Shrink.{0,0} (HeapView Prov (Agree (GSet Int)) (GMap Prov)) := inferInstance
example : Shrink.{0,0} heapUR := inferInstance

#print axioms heapUR_cells_shrink
#print axioms heapUR_domains_shrink
example : UCMRA (HeapView Prov (Agree Loc) (GMap Prov) × heapUR × heapUR) := UCMRA.ofIsInc
example : ORA.Discrete (HeapView Prov (Agree Loc) (GMap Prov) × heapUR × heapUR) := inferInstance

-- The first free retains an empty, owned block. Removing it then relinquishes provenance.
theorem allocate_free_remove (l : Loc) (n : Int) (hf : heap_is_fresh ∅ l) :
    bi_own own heapUR_init ⊢ |==>
      heapUR_inv own (heap_remove_prov (heap_free (heap_alloc ∅ l n) l) l.1) := by
  iintro h
  ihave hh := heapUR_init_own own $$ h
  imod heapUR_alloc own ∅ l n hf $$ hh with ⟨hh,hb⟩
  imod heapUR_free own l _ _ $$ hh hb with ⟨hh,hb⟩
  iapply heapUR_remove_prov own l.1 _ _ $$ hh hb

theorem free_keeps_provenance (l : Loc) (h : HeapState) (b : GMap Int RecVal) :
    ⊢ heapUR_inv own h -∗ l.1 ↦∗[own] b ==∗
      ⌜l.1 ∈ (heap_free h l).h_provs⌝ ∗ heapUR_inv own (heap_free h l) ∗ l.1 ↦∗[own] ∅ := by
  iintro hh hb
  imod heapUR_free own l _ _ $$ hh hb with ⟨hh,hb⟩
  ihave %hp := heapUR_lookup_block_prov own _ _ _ _ $$ hh hb
  imodintro
  iframe
  ipureintro
  exact hp

example (h : HeapState) (p : Prov) : p ∉ (heap_remove_prov h p).h_provs := by
  simp [heap_remove_prov,mem_diff]

#print axioms DimSum.Examples.heapUR_ptsto_auth_update_big
#print axioms DimSum.Examples.heapUR_uninit_block_eq
#print axioms DimSum.Examples.heapUR_alloc_blocks
#print axioms DimSum.Examples.heapUR_lookup_block_big
#print axioms DimSum.Examples.heapUR_update_in_block
#print axioms DimSum.Examples.heapUR_update_block
#print axioms DimSum.Examples.heapUR_free_heap_free_list
#print axioms DimSum.Examples.heapUR_init_valid
#print axioms DimSum.Examples.heapUR_init_own
#print axioms allocate_free_remove
#print axioms free_keeps_provenance

end Cells

section Exchange
open DimSum.IrisAdapter
universe u
variable {GF : BundledGFunctors.{u,u,u}} [ConstantG GF heapUR]
  {M : Type} [UCMRA M] [SatG GF M] [ORA.Discrete M]
  (γ : SatName M) (g : GName) (O : BiOwn (UPred M) heapUR)
local bi (IProp GF)
local notation "Wsat" => sat (GF := GF) γ
local notation "Orec" => bi_own_own (GF := GF) (A := heapUR) g

-- The update and redemption in iris/rec_to_asm.v, lines 118–119.
theorem update_redeem (l : Loc) (ls : List Loc) (v : RecVal) (b : GMap Int RecVal) :
    ⊢ ⌈{Wsat}⌉ -∗ heapUR_broker weak_embed_id Wsat Orec O (l::ls) -∗
      ⌈l.1 ↦∗[O] b @ᵂ Wsat⌉ ==∗
      heapUR_broker weak_embed_id Wsat Orec O ls ∗ l ↦[Orec] v ∗
      ⌈l.1 ↦∗[O] (<[l.2 := v]>b) @ᵂ Wsat⌉ ∗ ⌈{Wsat}⌉ := by
  iintro ht hb hp
  imod heapUR_broker_update_in_block weak_embed_id Wsat Orec O v b l (l::ls) (.head _)
    $$ [] ht hb hp with ⟨hb,hp,-,ht⟩
  · simp only [weak_embed_id,weak_embed_id_embed]
    itrivial
  ihave ⟨hb,hl,hp⟩ := heapUR_broker_redeem_against_block weak_embed_id Wsat Orec O l _ ls v
    (get?_insert_eq rfl) $$ hb hp
  imodintro
  iframe hb hp ht
  simp only [weak_embed_id,weak_embed_id_embed,id_eq]
  iframe

example (h : HeapState) :
    ⊢ heapUR_trader weak_embed_id Wsat Orec O -∗ ⌈heapUR_inv O h @ᵂ Wsat⌉ ==∗⌈weak_embed_id⌉
      heapUR_trader Wsat weak_embed_id O Orec ∗ heapUR_inv Orec h :=
  heapUR_trader_switch weak_embed_id Wsat Orec O h

end Exchange

#print axioms DimSum.Examples.heapUR_heap_trader_equalize
#print axioms DimSum.Examples.heapUR_trade_block_big
#print axioms DimSum.Examples.heapUR_trader_switch
#print axioms DimSum.Examples.heapUR_broker_update
#print axioms DimSum.Examples.heapUR_broker_NoDup
#print axioms update_redeem

end DimSumTest.HeapUR
