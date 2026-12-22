module

public import DimSum.Examples.Iris.Echo.EchoProgs

@[expose] public section

namespace DimSumTest.Iris.Echo.EchoProgs
open DimSum DimSum.Examples Iris.Std Iris.Std.PartialMap

-- Inspect the concrete bodies, including the base addresses and the
-- offset of each system call between prologue and epilogue.
theorem syscall_sites :
    getc_body_asm !! 1006 = some (deep_to_asm_instr Asyscall) ∧
    putc_body_asm !! 1107 = some (deep_to_asm_instr Asyscall) := by
  unfold getc_body_asm putc_body_asm
  rw [deep_to_asm_instrs_lookup_nat 4 getc_body_addr 1006 _ rfl,
    deep_to_asm_instrs_lookup_nat 5 putc_body_addr 1107 _ rfl]
  exact ⟨rfl,rfl⟩

theorem distinct_calls (args : List Int) (hr : read_args args) : ¬ write_args args := by
  intro hw
  have he := Option.some.inj (hr.2.2.symm.trans hw.2.2)
  exact (by decide : NR_READ ≠ NR_WRITE) he

section nested
open _root_.Iris DimSum.IrisAdapter
local stepindex Nat
attribute [local instance] default_rec_label_params

-- Changing the enclosing section's parameter leaves the rule type unchanged.
example {GF : BundledGFunctors.{2,2,2}} (outer₁ outer₂ inner : DimsumGS GF)
    {S : Type} (heapI : InState HeapState S) [h : ConstantG GF heapUR]
    [rc : PseudoRecGS GF heapI] :
    @sim_putc_pseudo GF outer₁ inner S heapI h rc = @sim_putc_pseudo GF outer₂ inner S heapI h rc :=
  rfl

end nested

#print axioms syscall_sites
#print axioms distinct_calls
#print axioms sim_echo
#print axioms sim_getc
#print axioms sim_putc
#print axioms sim_getc_asm
#print axioms sim_putc_asm
#print axioms sim_read_asm
#print axioms sim_putc_spec_prog
#print axioms sim_putc_buf_spec_prog
#print axioms sim_echo_rw_spec_prog
#print axioms sim_echo_rw_buf_spec_prog
#print axioms sim_echo_syscall_spec_prog
#print axioms sim_echo_rw_pseudo
#print axioms sim_putc_buf_pseudo
#print axioms sim_putc_pseudo

end DimSumTest.Iris.Echo.EchoProgs
