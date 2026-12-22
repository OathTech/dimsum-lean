import DimSum.Examples.HeapUR
import DimSumTest.Iris.BiOwn

namespace DimSumTest.HeapUR
open DimSum DimSum.Examples Iris Iris.Std Iris.Std.PartialMap Iris.BI Iris.ORA
local stepindex Nat

variable [RecLabelParams]
local bi (UPred heapUR)

abbrev own := DimSumTest.BiOwn.baseOwn heapUR

-- Exactly the small sorts needed by the Rec wrapper and the shared-location view.
example : Shrink.{0,0} heapUR := inferInstance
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

end DimSumTest.HeapUR
