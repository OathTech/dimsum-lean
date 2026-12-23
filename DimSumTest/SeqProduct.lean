module

import DimSum.SeqProduct
import DimSumTest.TRefines

namespace DimSumTest.SeqProduct

open DimSum DimSumTest.TRefines

-- This step is hidden. The filter is now obliged to receive 7.
example (f : ModTrans.{0} (SMEvent Nat Bool)) (y : f.m_state) :
    ((SMProg,true),y) -{seq_map_trans two f,none}->ₛ
      (· = ((SMFilterRecv 7,true),y)) := by
  apply steps_spec_tstep_s; dsimp only
  refine ⟨some 7,rfl,?_⟩
  apply steps_spec_step_end _ _ _ _ _ emit
  rintro _ rfl
  rfl

example (f : ModTrans.{0} (SMEvent Nat Bool)) (y : f.m_state) :
    ((SMProgRecv 7,true),y) -{seq_map_trans two f}->
      (fun _ κ Q => κ = none ∧ Q ((SMProg,true),y)) := by
  apply steps_impl_tstep_i; dsimp only
  apply steps_impl_step_end
  rintro _ _ ⟨rfl,rfl⟩
  exact fun _ _ _ _ => ⟨true,rfl,fun h => ⟨rfl,h⟩⟩

-- A filter can return an event to the program, or emit an external event.
example (f : ModTrans.{0} (SMEvent Nat Bool)) (y : f.m_state)
    (h : y -{f,some (SMEReturn (some 7))}->ₛ (· = y)) :
    ((SMFilter,false),y) -{seq_map_trans two f,none}->ₛ
      (· = ((SMProgRecv 7,false),y)) := by
  apply steps_spec_tstep_s; dsimp only
  exact ⟨some (SMEReturn (some 7)),rfl,steps_spec_mono _ _ _ _ _ h (by rintro _ rfl; rfl)⟩

example (f : ModTrans.{0} (SMEvent Nat Bool)) (y : f.m_state)
    (h : y -{f,some (SMEEmit true)}->ₛ (· = y)) :
    ((SMFilter,false),y) -{seq_map_trans two f,some true}->ₛ
      (· = ((SMFilter,false),y)) := by
  apply steps_spec_tstep_s; dsimp only
  exact ⟨some (SMEEmit true),rfl,steps_spec_mono _ _ _ _ _ h (by rintro _ rfl; rfl)⟩

example (i t : Module.{1} Nat) (f : Module.{1} (SMEvent Nat Bool))
    [VisNoAng i.m_trans] [VisNoAng f.m_trans] (h : trefines i t) :
    trefines (seq_map_mod i f SMProg) (seq_map_mod t f SMProg) :=
  seq_map_mod_trefines i t f _ h

-- Different state levels, with the external event larger than the program state.
example (f : ModTrans.{1} (SMEvent Nat (Type 1))) (y : f.m_state)
    (h : y -{f,some (SMEEmit Type)}->ₛ (· = y)) :
    ((SMFilter,false),y) -{seq_map_trans two f,some Type}->ₛ (· = ((SMFilter,false),y)) := by
  apply steps_spec_tstep_s; dsimp only
  exact ⟨some (SMEEmit Type),rfl,steps_spec_mono _ _ _ _ _ h (by rintro _ rfl; rfl)⟩

#print axioms DimSum.seq_product_to_mods
#print axioms DimSum.seq_product_mod_trefines
#print axioms DimSum.seq_map_trans_transform_wf
#print axioms DimSum.seq_map_vis_no_all
#print axioms DimSum.seq_map_mod_trefines
#print axioms DimSum.seq_map_trans_step_prog_i
#print axioms DimSum.seq_map_trans_step_filter_s

end DimSumTest.SeqProduct
