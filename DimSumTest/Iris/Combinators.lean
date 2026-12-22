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

section wrapper
variable {GF : BundledGFunctors.{2,2,2}} [DimsumGS GF] [SatG GF Unit]
  {m : ModTrans.{1,0} (io_event Nat)} [VisNoAng m] [Inhabited m.m_state]
local bi (IProp GF)

abbrev identity := prepost_id.{0,0} (EV := Nat)

local instance (x : Unit) : CoreCancelable x := by
  cases x
  exact coreid_core_cancelable unit

theorem sourceIdentity (π : DSHandler GF true Src (prepost_trans identity identity m))
    (γ : PrepostMNames m) (γs : SatName Unit) (n : Nat) :
    ⊢ Γ_prepost_in π () iprop(True) -∗ ⌈{sat (GF := GF) γs}⌉ -∗
      (∀ x', sat_closed γs false x' -∗ |~[(¡n) @ π]~> prepost_waiting π γ () x') -∗
      |~[(¡n) @ prepost_handler π γ γs] := by
  iintro hp ht h
  iapply sim_src_prepost_out n π iprop(True) () $$ hp
  iexists (n,()),(iprop(True) : UPred Unit)
  isplit
  · ipureintro
    exact ⟨rfl,rfl⟩
  imodintro
  isplitl [ht]
  · iexact ht
  isplitr [h]
  · rw [(weak_embed_sep _ _ _).to_eq]
    isplit <;> iapply weak_embed_True <;> ipureintro <;> trivial
  iexact h

end wrapper

#print axioms sourceIdentity
#print axioms DimSum.sim_gen_prepost_alloc_state
#print axioms DimSum.sim_tgt_prepost_Recv1
#print axioms DimSum.sim_tgt_prepost_Inside
#print axioms DimSum.sim_src_prepost_Recv1
#print axioms DimSum.sim_src_prepost_Inside
#print axioms DimSum.prepost_handler
#print axioms DimSum.sim_gen_prepost_handler_run
#print axioms DimSum.sim_gen_prepost_handler_recv
#print axioms DimSum.sim_prepost_init
#print axioms DimSum.prepost_waiting_tgt_intro
#print axioms DimSum.sim_tgt_prepost_out
#print axioms DimSum.sim_prepost_None
#print axioms DimSum.prepost_waiting_src_intro
#print axioms DimSum.sim_src_prepost_out

end DimSumTest.Combinators
