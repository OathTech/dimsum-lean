module

import DimSum.Examples.Coroutine

namespace DimSumTest.Coroutine
open DimSum DimSum.Examples

local prefix:max "ι" => Ident.ofString

example : yield_asm_dom =
    locked (Iris.Std.FiniteMap.dom_set : GMap Int asm_instr → GSet Int) yield_asm := rfl

example : yield_code.length = 41 := by
  unfold yield_code yield_swaps
  rw [← lock]
  rfl

section
variable [RecLabelParams] (left right : GSet Ident)
    (f : Ident) (v : RecVal) (h : HeapState) (s : label_state)

-- The first yield starts the other coroutine. Later yields resume its call.
example : coro_link_filter left right (some SPLeft) (CPFLeft,some f)
    (ERCall ι"yield" [v] h s) (some SPRight) (CPFRight,none) (ERCall f [v] h s) true :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

example : coro_link_filter left right (some SPLeft) (CPFLeft,none)
    (ERCall ι"yield" [v] h s) (some SPRight) (CPFRight,none) (ERReturn v h s) true :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

example : coro_link_filter left right (some SPRight) (CPFRight,none)
    (ERReturn v h s) (some SPRight) (CPFRight,none) (ERReturn v h s) false :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

end

#print axioms coro_saved_regs_length
#print axioms coro_saved_regs_lookup_saved
#print axioms coro_saved_regs_take_PC
#print axioms coro_saved_regs_take_saved
#print axioms coro_regs_regs_args_preserved
#print axioms coro_regs_regs_touched_scramble
#print axioms coro_regs_regs_saved_preserved
#print axioms coro_regs_mem_dom
#print axioms coro_regs_regs_lookup_in
#print axioms coro_regs_regs_lookup_not_in
#print axioms coro_saved_regs_def
#print axioms coro_regs_regs_lookup_Some
#print axioms coro_regs_regs_n_lookup_Some
#print axioms coro_regs_regs_lookup_None
#print axioms coro_regs_regs_n_lookup_None
#print axioms coro_get_regs_lookup_Some
#print axioms coro_regs_mem_n_lookup_Some
#print axioms coro_regs_mem_lookup_Some
#print axioms coro_regs_mem_n_lookup_None
#print axioms coro_regs_mem_n_insert
#print axioms coro_regs_mem_n_rs_eq
#print axioms coro_regs_mem_n_0
#print axioms coro_regs_regs_n_0
#print axioms yield_asm_refines_spec
#print axioms coro_link_trefines
#print axioms coro_spec

end DimSumTest.Coroutine
