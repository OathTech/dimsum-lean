module

public import DimSum.Iris.Combinators
public import DimSumTest.Link

@[expose] public section

/-! Additional clients of the mapping, wrapper and link simulation rules. -/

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

theorem filterStopped (σ : m.m_state) (σf : f.m_state) (π : DSHandler (GF := GF) true Tgt (seq_map_trans m f))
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

theorem sourceIdentity (π : DSHandler (GF := GF) true Src (prepost_trans identity identity m))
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

section link
open DimSumTest.Link DimSumTest.IOMod
variable {GF : BundledGFunctors.{1,1,1}} [DimsumGS GF]
local bi (IProp GF)

local instance : Inhabited pulse.m_state := ⟨true⟩

local instance : VisNoAng pulse where
  vis_no_all σ _ _ h := by
    obtain ⟨_,rfl⟩ := h
    exact ⟨!σ,fun _ => Iff.rfl⟩

local instance : LinkingFunctional route where
  linkFunctionalF p _ e := match p,e with
    | none,4 => some ((some SPLeft,()),0)
    | some SPLeft,1 => some ((some SPRight,()),0)
    | some SPRight,1 => some ((none,()),9)
    | _,_ => none
  linkFunctionalRel p a e q b e' ok := by
    constructor
    · intro h
      cases h <;> exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,h⟩
      split at h <;> cases h
      · exact route.request
      · exact route.handoff
      · exact route.reply

variable {ts : TgtSrc} (π : DSHandler (GF := GF) true ts (link_trans route pulse pulse))
  (γ : LinkingMNames pulse pulse)

-- Use the route of twoPulses with the same internal and external event numbers.
theorem handoff :
    ⊢ Γ_link_in π () -∗
      |~[(¡1) @ link_left_handler π γ ⤳ link_right_handler π γ]~>
        ¿[0 @ link_right_handler π γ]~> Γ_link_in π () := by
  iintro h
  iapply simple_link_left_to_right π γ _ () 1 () 0 rfl $$ h
  iintro h
  iexact h

theorem reply :
    ⊢ Γ_link_in π () -∗ (|~[(¡9) @ π]~> link_waiting π γ ()) -∗
      |~[(¡1) @ link_right_handler π γ] :=
  simple_link_right_to_env π γ () 1 () 9 rfl

theorem request (π : DSHandler (GF := GF) true Src (link_trans route pulse pulse)) :
    ⊢ (|~[(¿0) @ π]~> |~[- @ π]~> link_recv_switch π γ SPLeft () 0) -∗
      link_waiting π γ () := by
  iintro h
  iapply link_waiting_intro π γ ()
  simp only [ts_all_ex,ts_wand_star]
  iexists 4,SPLeft,(),0,true
  isplit
  · ipureintro
    exact route.request
  imodintro
  iexact h

end link

#print axioms handoff
#print axioms reply
#print axioms request
#print axioms DimSum.sim_gen_link_alloc_state
#print axioms DimSum.sim_gen_link_None
#print axioms DimSum.sim_gen_link_run_left
#print axioms DimSum.sim_gen_link_run_right
#print axioms DimSum.sim_gen_link_recv_left
#print axioms DimSum.sim_gen_link_recv_right
#print axioms DimSum.link_left_handler
#print axioms DimSum.link_right_handler
#print axioms DimSum.sim_gen_link_init_waiting
#print axioms DimSum.link_waiting_intro
#print axioms DimSum.link_left_handler_None
#print axioms DimSum.link_right_handler_None
#print axioms DimSum.simple_link_left_to_right
#print axioms DimSum.simple_link_right_to_left
#print axioms DimSum.simple_link_left_to_env
#print axioms DimSum.simple_link_right_to_env

end DimSumTest.Combinators
