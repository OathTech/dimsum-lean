module

public import DimSum.ITree.Asm
public import DimSum.Examples.Print

@[expose] public section

namespace DimSumTest.ITree.Asm

open DimSum DimSum.ITree DimSum.Examples Iris.Std

theorem asm_spec (ins : GMap Int asm_instr) (S : Module.{1} asm_event) :
    trefines (itree_mod asm_itree (asm_init ins)) S ↔ trefines (asm_mod ins) S :=
  ⟨fun h => (asm_refines_asm_itree ins).trans h,fun h => (asm_itree_refines_asm ins).trans h⟩

theorem print_correct :
    trefines (itree_mod asm_itree (asm_init print_asm)) (spec_mod print_spec ()) :=
  (asm_spec print_asm _).mpr print_asm_refines_spec

#print axioms asm_itree_refines_asm
#print axioms asm_refines_asm_itree
#print axioms print_correct

end DimSumTest.ITree.Asm
