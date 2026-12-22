import DimSum.Iris.Combinators

/-! Additional clients of the mapped and sequential simulation rules. -/

noncomputable section
namespace DimSumTest.Combinators
open DimSum DimSum.IrisAdapter Iris Iris.BI Iris.ORA
local stepindex Nat
universe s e₁ e₂

section
variable {GF : BundledGFunctors.{s+1,s+1,s+1}} [DimsumGS GF]
  {EV₁ : Type e₁} {EV₂ : Type e₂} {m : ModTrans EV₁} {f : ModTrans (SMEvent EV₁ EV₂)}
  [VisNoAng m] [VisNoAng f]
local bi (IProp GF)

theorem filterStopped (σ : m.m_state) (σf : f.m_state) (π : DSHandler GF true Tgt (seq_map_trans m f))
    (stopped : ∀ k P, ¬f.m_step σf k P) :
    ⊢ ((SMFilter,σ),σf) ≈≈> π := by
  iapply sim_gen_seq_map_filter
  iapply sim_tgt_step_end
  iintro %κ %P %h
  exact (stopped κ P h).elim

end

#print axioms DimSum.sim_gen_map
#print axioms DimSum.sim_src_map_ub
#print axioms DimSum.sim_gen_seq_product_left
#print axioms DimSum.sim_gen_seq_product_right
#print axioms DimSum.sim_gen_seq_product_None
#print axioms DimSum.sim_gen_state_transform
#print axioms DimSum.sim_gen_seq_map_filter
#print axioms DimSum.sim_gen_seq_map_filter_recv
#print axioms DimSum.sim_gen_seq_map_prog_run
#print axioms DimSum.sim_gen_seq_map_prog_recv
#print axioms filterStopped

end DimSumTest.Combinators
