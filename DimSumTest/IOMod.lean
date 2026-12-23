module

public import DimSum.IOMod

@[expose] public section

namespace DimSumTest.IOMod

open DimSum

example (e : Nat) : (IORecv e : IOCase) = (IORecv e : @IOCase Nat) := rfl

@[instance_reducible] def pulse : ModTrans (io_event Nat) :=
  ⟨fun (wait : Bool) k P =>
    k = (if wait then ¿0 else ¡1) ∧ P = (· = !wait)⟩

abbrev alternating : Module (io_event Nat) := ⟨pulse,true⟩

example : RespectfulIO alternating := by
  constructor
  apply tsim_implies_trefines
  intro n
  refine io_proof_recv pulse true (· = true) n rfl ?_ ?_
  · rintro _ _ _ rfl ⟨rfl,rfl⟩
    exact ⟨0,rfl,by rintro _ rfl he; cases he⟩
  · rintro x _ _ hx ⟨rfl,rfl⟩
    cases x
    · exact .inr ⟨1,rfl,by rintro _ rfl; rfl⟩
    · exact False.elim (hx rfl)

example : (IOOutside,true) -{io_trans pulse,none}->ₛ (· = (IORecv 0,true)) := by
  apply steps_spec_tstep_s; dsimp only
  exact ⟨0,rfl,rfl⟩

example : (IORecv 0,true) -{io_trans pulse,¿0}->ₛ (· = (IOInside,false)) := by
  apply steps_spec_tstep_s; dsimp only
  exact ⟨¿0,rfl,rfl,steps_spec_step_end pulse _ _ _ _ ⟨rfl,rfl⟩ (by rintro _ rfl; rfl)⟩

example (P) : ¬(io_trans pulse).m_step (IORecv 1,true) (¿0) P := by
  intro hs
  cases hs with
  | IORecvS _ he => cases he

example (P) : ¬(io_trans pulse).m_step (IOInside,true) (¿0) P := by
  intro hs
  cases hs with
  | IOInsideS _ he => cases he

#print axioms DimSum.IOMod.seq_product_vis_no_all
#print axioms DimSum.io_trans_step_Recv_i
#print axioms DimSum.io_trans_step_Inside_s
#print axioms DimSum.io_proof_multi
#print axioms DimSum.io_proof_recv

end DimSumTest.IOMod
