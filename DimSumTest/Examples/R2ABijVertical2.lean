module

public import DimSum.Examples.R2ABijVertical2
public import DimSumTest.Iris.Stock

@[expose] public section

noncomputable section
namespace DimSumTest.R2ABijVertical2
open DimSum DimSum.Examples DimSum.IrisAdapter Iris Iris.Std Iris.BI
local stepindex Nat
attribute [local instance] default_rec_label_params

-- Both resource types have to coexist and use independent names.
abbrev mixed := toBundled («dimsumΣ».{1} ++
  («satLiftΣ».{0,2} heap_bijUR ++ «satLiftΣ».{0,2} rec_to_asmUR))

example : DimsumPreG mixed := inferInstance
example : SatG mixed heap_bijUR := inferInstance
example : SatG mixed rec_to_asmUR := inferInstance

theorem split_args (a : GMap Prov Int) (b : GMap Prov Loc)
    (γa : SatName rec_to_asmUR) (γb : SatName heap_bijUR) (γ : SatName rec_to_asmUR)
    (regs : List Int) (args : List RecVal) :
    ⊢@{IProp mixed} r2a_f2i_trader (sat γ) (sat γa) -∗
      ⌈[∗map] p ↦ li ∈ a, r2a_shared p li @ᵂ sat γa⌉ -∗
      ⌈[∗map] p ↦ li ∈ b, heap_bij_shared p li @ᵂ sat γb⌉ -∗
      ⌈r2a_shared_auth (r2av_combine a b) @ᵂ sat γ⌉ -∗
      ⌈[∗list] _k ↦ x;y ∈ args;regs, r2a_val_rel x y @ᵂ sat γ⌉ -∗
      ∃ vm : List RecVal, ⌈[∗list] _k ↦ x;y ∈ vm;regs, r2a_val_rel x y @ᵂ sat γa⌉ ∗
        ⌈[∗list] _k ↦ x;y ∈ vm;args, val_in_bij x y @ᵂ sat γb⌉ :=
  r2av_split_val_list a b γa γb γ regs args

theorem after_passes (m m' : Module.{1,0} rec_event) [VisNoAng m.m_trans] [VisNoAng m'.m_trans]
    (mo : GMap Int (Option Int)) (h : GMap Prov (GMap Int RecVal)) (ins : GSet Int)
    (f2i : GMap Ident Int) (n : Nat) (ht : trefines m (rec_heap_bij_N n h m')) :
    trefines (rec_to_asm ins f2i mo h m) (rec_to_asm ins f2i mo h m') :=
  trefines.trans (rec_to_asm_trefines mo m _ ins f2i h ht) (r2a_bij_vertical_N m' mo h ins f2i n)

#print axioms DimSum.Examples.r2av_combine_proj
#print axioms DimSum.Examples.r2av_recombine_a
#print axioms DimSum.Examples.r2av_recombine_b
#print axioms DimSum.Examples.r2av_split_val_map
#print axioms DimSum.Examples.r2av_alloc_residual
#print axioms DimSum.Examples.big_sepM_r2av_core_a_b
#print axioms DimSum.Examples.r2av_shared_from_ab
#print axioms DimSum.Examples.r2av_shared_to_ab
#print axioms DimSum.Examples.r2a_bij_vertical
#print axioms DimSum.Examples.r2a_bij_vertical_N
#print axioms split_args
#print axioms after_passes

end DimSumTest.R2ABijVertical2
