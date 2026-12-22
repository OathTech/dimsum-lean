module

import DimSum.Examples.Iris.Buffer

namespace DimSumTest.Iris.Buffer
open DimSum DimSum.Examples DimSum.Examples.Buffer

attribute [local instance] default_rec_label_params

local prefix:max "ι" => Ident.ofString

-- Complete results of Eval vm_compute on the two compiler calls in buffer.v.
example : compile main_hash_f2i main_base_addr main_rec = CSuccess
    [Aload ι"R17" ι"SP" (-1), Astore ι"R30" ι"SP" (-1), Aload ι"R17" ι"SP" (-2),
     Astore ι"R19" ι"SP" (-2), Aadd ι"SP" ι"SP" (ImmediateOp (-2)), Amov ι"R9" (ImmediateOp 1000),
     Amov ι"R0" (ImmediateOp 3000), Abranch_link true (RegisterOp ι"R9"),
     Amov ι"R19" (RegisterOp ι"R0"), Amov ι"R0" (RegisterOp ι"R19"),
     Aadd ι"SP" ι"SP" (ImmediateOp 2), Aload ι"R19" ι"SP" (-2), Aload ι"R30" ι"SP" (-1), Aret] := by cbv

example : compile main_hash_f2i hash_base_addr hash_rec = CSuccess
    [Aload ι"R17" ι"SP" (-1), Astore ι"R30" ι"SP" (-1), Aload ι"R17" ι"SP" (-2),
     Astore ι"R19" ι"SP" (-2), Aload ι"R17" ι"SP" (-3), Astore ι"R20" ι"SP" (-3),
     Aload ι"R17" ι"SP" (-4), Astore ι"R21" ι"SP" (-4), Aload ι"R17" ι"SP" (-5),
     Astore ι"R22" ι"SP" (-5), Aload ι"R17" ι"SP" (-6), Astore ι"R23" ι"SP" (-6),
     Aload ι"R17" ι"SP" (-7), Astore ι"R24" ι"SP" (-7), Aload ι"R17" ι"SP" (-8),
     Astore ι"R25" ι"SP" (-8), Aload ι"R17" ι"SP" (-9), Astore ι"R26" ι"SP" (-9),
     Amov ι"R19" (RegisterOp ι"R0"), Aadd ι"SP" ι"SP" (ImmediateOp (-9)),
     Amov ι"R1" (RegisterOp ι"R19"), Aload ι"R0" ι"R1" 0, Amov ι"R20" (RegisterOp ι"R0"),
     Amov ι"R0" (RegisterOp ι"R20"), Amov ι"R21" (RegisterOp ι"R0"),
     Amov ι"R1" (RegisterOp ι"R21"), Amov ι"R2" (ImmediateOp 0),
     Aseq ι"R0" ι"R1" (RegisterOp ι"R2"), Amov ι"R22" (RegisterOp ι"R0"),
     Amov ι"R0" (RegisterOp ι"R22"), Abranch_eq false (ImmediateOp 5) ι"R0" (ImmediateOp 0),
     Amov ι"R0" (RegisterOp ι"R21"), Amov ι"R26" (RegisterOp ι"R0"),
     Amov ι"R0" (RegisterOp ι"R26"), Abranch false (ImmediateOp 16),
     Amov ι"R1" (RegisterOp ι"R19"), Amov ι"R2" (ImmediateOp (-1)),
     Aadd ι"R0" ι"R1" (RegisterOp ι"R2"), Amov ι"R23" (RegisterOp ι"R0"),
     Amov ι"R9" (ImmediateOp 3000), Amov ι"R0" (RegisterOp ι"R23"),
     Abranch_link true (RegisterOp ι"R9"), Amov ι"R24" (RegisterOp ι"R0"),
     Amov ι"R1" (RegisterOp ι"R21"), Amov ι"R2" (RegisterOp ι"R24"),
     Aadd ι"R0" ι"R1" (RegisterOp ι"R2"), Amov ι"R25" (RegisterOp ι"R0"),
     Amov ι"R0" (RegisterOp ι"R25"), Amov ι"R26" (RegisterOp ι"R0"),
     Amov ι"R0" (RegisterOp ι"R26"), Aadd ι"SP" ι"SP" (ImmediateOp 9), Aload ι"R26" ι"SP" (-9),
     Aload ι"R25" ι"SP" (-8), Aload ι"R24" ι"SP" (-7), Aload ι"R23" ι"SP" (-6),
     Aload ι"R22" ι"SP" (-5), Aload ι"R21" ι"SP" (-4), Aload ι"R20" ι"SP" (-3),
     Aload ι"R19" ι"SP" (-2), Aload ι"R30" ι"SP" (-1), Aret] := by cbv

#print axioms dom_buffer_asm_disjoint
#print axioms dom_buffer_asm_def
#print axioms sim_buffer_main_asm_pseudo
#print axioms sim_hash_buffer
#print axioms sim_main
#print axioms reverse_seqZ
#print axioms sim_buffer_asm
#print axioms buffer_example_refines_spec
#print axioms buffer_example_refines_spec'
#print axioms buffer_example_trefines_spec
#print axioms buffer_example_trefines_spec'
#print axioms main_compiled_correct
#print axioms hash_compiled_correct
#print axioms main_hash_compiled_asm_refines_rec
#print axioms buffer_example_compiled_trefines_spec

end DimSumTest.Iris.Buffer
