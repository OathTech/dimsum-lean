module

public import DimSum.Examples.RecHeapBijVertical2
public import DimSumTest.Examples.RecHeapBij2

@[expose] public section

noncomputable section
namespace DimSumTest.RecHeapBijVertical2
open DimSum DimSum.Examples Iris Iris.BI Iris.Std
local stepindex Nat
attribute [local instance] default_rec_label_params

-- Exercise the repeated wrapper used by the compiler at state level one.
theorem collapse (m : Module.{1,0} rec_event) [VisNoAng m.m_trans]
    (h : GMap Prov (GMap Int RecVal)) (n : Nat) :
    trefines (rec_heap_bij_N (n+1) h m) (rec_heap_bij h m) := by
  induction n with
  | zero => exact trefines.refl _
  | succ n ih =>
    exact trefines.trans (rec_heap_bij_trefines (rec_heap_bij_N (n+1) h m) _ h ih)
      (rec_heap_bij_vertical m h)

-- Check the intermediate block resources in a signature that also supports Hotpot.
theorem pair_blocks (a b : GMap Prov Loc) (γa γb γ : SatName heap_bijUR)
    (i m s : GMap Int RecVal) :
    ⊢@{IProp DimSumTest.RecHeapBij2.sigBij}
      ⌈heap_bij_shared_auth a @ᵂ sat γa⌉ -∗
      ⌈heap_bij_shared_auth b @ᵂ sat γb⌉ -∗
      ⌈[∗map] p ↦ li ∈ rhbv_combine a b, heap_bij_shared p li @ᵂ sat γ⌉ -∗
      ⌈[∗map] _k ↦ x;y ∈ i;m, val_in_bij x y @ᵂ sat γa⌉ -∗
      ⌈[∗map] _k ↦ x;y ∈ m;s, val_in_bij x y @ᵂ sat γb⌉ -∗
      ⌈[∗map] _k ↦ x;y ∈ i;s, val_in_bij x y @ᵂ sat γ⌉ :=
  rhbv_combine_val_map a b γa γb γ i m s

#print axioms DimSum.Examples.rhbv_combine_proj
#print axioms DimSum.Examples.rhbv_recombine_a
#print axioms DimSum.Examples.rhbv_recombine_b
#print axioms DimSum.Examples.rhbv_core_b_proj_fresh
#print axioms DimSum.Examples.rhbv_split_val_map
#print axioms DimSum.Examples.rhbv_alloc_residual
#print axioms DimSum.Examples.big_sepM_rhbv_core_a_b
#print axioms DimSum.Examples.rhbv_shared_from_ab
#print axioms DimSum.Examples.rhbv_shared_to_ab
#print axioms DimSum.Examples.rec_heap_bij_vertical
#print axioms collapse
#print axioms pair_blocks

end DimSumTest.RecHeapBijVertical2
