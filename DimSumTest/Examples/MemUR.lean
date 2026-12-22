module

public import DimSum.Examples.MemUR
public import DimSumTest.Iris.BiOwn

@[expose] public section

namespace DimSumTest.MemUR
open DimSum DimSum.Examples DimSum.IrisAdapter Iris Iris.Std Iris.Std.PartialMap Iris.BI Iris.ORA
local stepindex Nat

section Cells
local bi (UPred memUR)
abbrev own := DimSumTest.BiOwn.baseOwn memUR

-- The key is present even when the value stored underneath it is none.
theorem uninitialized_lookup (m : GMap Int (Option Int)) (a : Int) (dq : DFrac) :
    ⊢ memUR_inv own m -∗ a ↦[own]ₘ{dq} none -∗ ⌜m !! a = some none⌝ :=
  memUR_lookup own m a dq none

theorem allocate_write_free (a z : Int) :
    bi_own own memUR_init ⊢ |==> memUR_inv own ∅ := by
  iintro hi
  ihave hm := memUR_init_own own $$ hi
  imod memUR_alloc own ∅ a none (get?_empty _) $$ hm with ⟨hm,ha⟩
  imod memUR_update own (some z) _ a none $$ hm ha with ⟨hm,ha⟩
  imod memUR_free own a _ _ $$ hm ha with hm
  rw [LawfulPartialMap.insert_insert_same,LawfulPartialMap.delete_insert_cancel (get?_empty _)]
  imodintro
  iframe

end Cells

section Exchange
universe u
variable {GF : BundledGFunctors.{u,u,u}} [ConstantG GF memUR]
  {M : Type} [UCMRA M] [SatG GF M] [ORA.Discrete M]
  (γ : SatName M) (g : GName) (O : BiOwn (UPred M) memUR)
local bi (IProp GF)
local notation "Wsat" => sat (GF := GF) γ
local notation "Oasm" => bi_own_own (GF := GF) (A := memUR) g

-- The list trade and switch follow iris/rec_to_asm.v lines 294–295.
theorem trade_switch (l : List Int) (mem : GMap Int (Option Int)) :
    ⊢ memUR_trader Wsat weak_embed_id O Oasm -∗ memUR_inv Oasm mem -∗
      ([∗list] a ∈ l, ∃ z, a ↦[Oasm]ₘ (some z)) ==∗⌈Wsat⌉
      memUR_trader weak_embed_id Wsat Oasm O ∗ ⌈memUR_inv O mem @ᵂ Wsat⌉ ∗
        ⌈[∗list] a ∈ l, ∃ z, a ↦[O]ₘ (some z) @ᵂ Wsat⌉ := by
  iintro ht hm hl
  imod r2a_memUR_trade_uninit Wsat weak_embed_id O Oasm mem l $$ ht [hm] [hl] with ⟨ht,hm,hl⟩
  · simp only [weak_embed_id,weak_embed_id_embed,id_eq]
    iexact hm
  · simp only [weak_embed_id,weak_embed_id_embed,id_eq]
    iexact hl
  imod memUR_trader_switch Wsat weak_embed_id O Oasm mem $$ ht hm with ⟨ht,hm⟩
  imodintro
  iframe

end Exchange

#print axioms DimSum.Examples.memUR_auth_update_big
#print axioms DimSum.Examples.memUR_alloc_big
#print axioms DimSum.Examples.memUR_free_big
#print axioms DimSum.Examples.memUR_init_valid
#print axioms DimSum.Examples.memUR_mem_trader_equalize
#print axioms DimSum.Examples.memUR_trade_ptsto_big
#print axioms uninitialized_lookup
#print axioms allocate_write_free
#print axioms trade_switch

end DimSumTest.MemUR
