module

public import DimSum.Examples.RecHeapBij2
public import DimSumTest.Iris.Stock

@[expose] public section

noncomputable section
namespace DimSumTest.RecHeapBij2

open DimSum DimSum.Examples DimSum.IrisAdapter Iris Iris.BI Iris.ORA Iris.Std
local stepindex Nat
attribute [local instance] default_rec_label_params

-- The two heap components have the same type. Check which side receives each.
example (r : heapUR) : bi_own own_heap_s r = UPred.ownM (unit,r,unit) := rfl
example (r : heapUR) : bi_own own_heap_i r = UPred.ownM (unit,unit,r) := by
  fail_if_success have _ : bi_own own_heap_i r = UPred.ownM (unit,r,unit) := rfl
  rfl

abbrev sigBij := DimSumTest.Stock.combined heap_bijUR

theorem open_blocks (bs : GMap Prov (GMap Int RecVal)) :
    ⊢@{IProp sigBij} |==> ∃ γ : SatName heap_bijUR, ⌈{sat γ}⌉ ∗
      ⌈(heap_bij_inv (heap_from_blocks bs) (heap_from_blocks bs) [] ∗ rec_heap_bij_init bs) @ᵂ sat γ⌉ := by
  letI : ∀ x : heap_bijUR, CoreCancelable x :=
    fun x => prod_total_core_cancelable x (h₂ := prod_total_core_cancelable _)
  exact DimSumTest.Stock.reopen _ (heap_bij_inv_init bs)

theorem open_statics (fns : GMap Ident (List (Ident × Int))) :
    let h := heap_from_blocks (fds_init_heap fns)
    satisfiable iprop(([∗map] f ↦ fn ∈ fns, [∗list] l ∈ static_locs f fn, loc_in_bij l l) ∗
      heap_bij_inv h h []) := by
  refine satisfiable_bmono _ _ (heap_bij_inv_init (fds_init_heap fns)) ?_
  iintro ⟨hb,hi⟩
  iapply heap_bij_inv_share_inits _ _ _ $$ hb hi

#print axioms DimSum.Examples.heap_bij_shared_alloc_big
#print axioms DimSum.Examples.eval_binop_bij
#print axioms DimSum.Examples.heap_in_bij_inv_split
#print axioms DimSum.Examples.heap_bij_inv_lookup
#print axioms DimSum.Examples.heap_bij_inv_update
#print axioms DimSum.Examples.heap_bij_inv_alloc_list
#print axioms DimSum.Examples.heap_bij_inv_free_list
#print axioms open_blocks
#print axioms open_statics

#print axioms DimSum.Examples.rec_heap_bij_proof
#print axioms DimSum.Examples.rec_heap_bij_combine
#print axioms DimSum.Examples.rec_heap_bij_sim_refl_static
#print axioms DimSum.Examples.rec_heap_bij_refl
#print axioms DimSum.Examples.rec_heap_bij_rec_closed
#print axioms DimSum.Examples.rec_heap_bij_trefines_implies_ctx_refines
#print axioms DimSum.Examples.rec_heap_bij_example.bij_alloc_opt_refines
#print axioms DimSum.Examples.rec_heap_bij_example.bij_alloc_ctx_refines

end DimSumTest.RecHeapBij2
