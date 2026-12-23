module

import DimSum.Examples.Asm

namespace DimSumTest.Asm

open DimSum DimSum.Examples Iris.Std Iris.Std.PartialMap Iris.Std.LawfulPartialMap

variable (rs : GMap Ident Int) (mem : GMap Int (Option Int)) (i : GMap Int asm_instr)
    (r : Ident) (a : Int)

private abbrev namedWrite (r : Ident) := WriteReg r (fun _ => 5)

example : (⟨ARunning [namedWrite r],rs,mem,i⟩ : AsmState.{1})
    -{asm_trans, none}->ₛ (· = ⟨ARunning [], <[r := 5]>rs,mem,i⟩) := by
  apply steps_spec_tstep_s; dsimp only
  exact ⟨rfl,rfl⟩

-- A read at an absent address puts no restriction on the specification continuation.
example (h : mem !! a = none) :
    ⟨ARunning [ReadMem r r (fun _ => a)],rs,mem,i⟩ -{asm_trans.{1},none}->ₛ (fun _ => False) := by
  apply steps_spec_tstep_s; dsimp only
  refine ⟨rfl,?_⟩
  intro mv hm
  rw [h] at hm
  cases hm

-- A present cell containing none gives a halted successor on both reads and writes.
example (h : mem !! a = some none) :
    ⟨ARunning [ReadMem r r (fun _ => a)],rs,mem,i⟩ -{asm_trans.{1},none}->ₛ
      (· = ⟨AHalted,rs,mem,i⟩) := by
  apply steps_spec_tstep_s; dsimp only
  refine ⟨rfl,?_⟩
  intro mv hm
  rw [h] at hm
  cases hm
  rfl

example (h : mem !! a = some none) :
    ⟨ARunning [WriteMem r r (fun _ => a)],rs,mem,i⟩ -{asm_trans.{1}}->
      (fun _ k P => k = none ∧ P ⟨AHalted,rs,mem,i⟩) := by
  apply steps_impl_tstep_i; dsimp only
  intro _ _ _
  exact ⟨none,h,fun hp => ⟨rfl,hp⟩⟩

example : RespectfulIO (asm_mod.{1} i) := inferInstance

example (x y : asm_instr) :
    asm_syn_link (<[a := x]>∅) (<[a := y]>∅) !! a = some x := by
  unfold asm_syn_link
  erw [get?_union (m₁ := (<[a := x]>∅ : GMap Int asm_instr)) (m₂ := <[a := y]>∅),get?_insert_eq rfl]
  rfl

example (x : Int) :
    deep_to_asm_instrs (-3) [Amov r x,Abranch_link false r,Aret] !! (-2) =
      some (deep_to_asm_instr (Abranch_link false r)) := by
  rw [deep_to_asm_instrs_lookup_nat 1 _ _ _ (by decide)]
  rfl

example : asm_ctx_refines.{1} i i :=
  asm_trefines_implies_ctx_refines _ _ rfl (trefines.refl _)

#print axioms DimSum.Examples.asm_vis_no_all
#print axioms DimSum.Examples.asm_step_ReadMem_s
#print axioms DimSum.Examples.asm_step_WriteMem_i
#print axioms DimSum.Examples.asm_linking_det
#print axioms DimSum.Examples.asm_link_trefines
#print axioms DimSum.Examples.asm_syn_link_refines_link
#print axioms DimSum.Examples.asm_link_refines_syn_link
#print axioms DimSum.Examples.asm_trefines_implies_ctx_refines
#print axioms DimSum.Examples.asm_link_comm
#print axioms DimSum.Examples.asm_link_assoc1
#print axioms DimSum.Examples.asm_mod_respectfulIO
#print axioms DimSum.Examples.deep_to_asm_instrs_app
#print axioms DimSum.Examples.deep_to_asm_instrs_subseteq_range
#print axioms DimSum.Examples.deep_to_asm_instrs_cons_inv
#print axioms DimSum.Examples.deep_to_asm_instrs_lookup_nat

end DimSumTest.Asm
